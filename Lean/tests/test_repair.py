"""Exercise the CLI with real, disposable Git worktrees and an offline PR API."""
from contextlib import redirect_stdout
import importlib.util
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("harder_queue", Path(__file__).parents[1]/"queue.py")
queue = importlib.util.module_from_spec(spec)
spec.loader.exec_module(queue)


class Repair(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve() / "clone"
        self.root.mkdir()
        self.remote = self.root.with_name("remote.git")
        self.work = self.root.with_name("harder-proof-W01")
        self.me = {"login": queue.OWNERS["W"], "id": 42}
        self.row = queue.catalog()["W01"]
        for path in queue.META + [queue.GRANTS]:
            (self.root/path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(queue.ROOT/path, self.root/path)
        for path in self.row["paths"]:
            (self.root/path).parent.mkdir(parents=True, exist_ok=True)
            (self.root/path).write_text("-- accepted\n")
        self.patch(queue, "ROOT", self.root)
        self.patch(queue, "URL", str(self.remote)[:-4])
        self.patch(queue, "api", self.api)
        self.git("init", "--bare", str(self.remote))
        self.git("init", "-b", "main")
        self.git("config", "user.name", "Queue tests")
        self.git("config", "user.email", "test@example.org")
        self.git("config", "commit.gpgsign", "false")
        self.git("add", ".")
        self.git("commit", "-m", "W01")
        self.git("remote", "add", "origin", str(self.remote))
        self.git("push", "origin", "HEAD:refs/heads/lean/W01")
        self.git("commit", "--allow-empty", "-m", "later main")
        self.git("push", "origin", "main")
        self.prs = [dict(self.pr(), state="closed", merged_at="earlier")]

    def patch(self, obj, name, value):
        p = patch.object(obj, name, value)
        p.start()
        self.addCleanup(p.stop)

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True,
                                       stderr=subprocess.PIPE).strip()

    def remote_tip(self):
        return self.git("-C", str(self.remote), "rev-parse", "refs/heads/lean/W01")

    def pr(self):
        return {"user": self.me.copy(), "state": "open", "draft": True, "number": 2,
                "html_url": "test-pr", "base": {"ref": "main"},
                "head": {"repo": {"full_name": queue.REPO}, "ref": "lean/W01",
                         "sha": self.remote_tip()}}

    def api(self, endpoint, payload=None, pages=False):
        if endpoint == "user":
            return self.me
        if endpoint == queue.API:
            return {"permissions": {"push": True}}
        if endpoint.startswith(queue.API+"/branches?"):
            heads = self.git("-C", str(self.remote), "for-each-ref",
                             "--format=%(refname:short) %(objectname)", "refs/heads")
            return [{"name": s.split()[0], "commit": {"sha": s.split()[1]}}
                    for s in heads.splitlines()]
        if endpoint == queue.API+"/git/ref/heads/lean/W01":
            return {"object": {"sha": self.remote_tip()}}
        if endpoint == queue.API+"/git/refs":
            self.assertEqual(payload["ref"], "refs/heads/lean/W01")
            self.git("-C", str(self.remote), "update-ref", payload["ref"], payload["sha"], "")
            return {}
        if endpoint.startswith(queue.API+"/pulls?"):
            return self.prs
        if endpoint == queue.API+"/pulls":
            self.assertEqual(payload["head"], "lean/W01")
            self.assertTrue(payload["draft"])
            self.prs.append(self.pr())
            return self.prs[-1]
        if endpoint == queue.API+"/pulls/2":
            self.prs[-1]["head"]["sha"] = self.remote_tip()
            return self.prs[-1]
        self.fail(endpoint)

    def cli(self, *args):
        with patch.object(sys, "argv", ["queue.py", *args]), redirect_stdout(io.StringIO()) as out:
            queue.main()
        return out.getvalue()

    def submit(self, *args):
        return self.cli("submit", "W01", "--worktree", str(self.work), "--note", "test", *args)

    def test_repair_cycle(self):
        self.assertIn("W01 DONE", self.cli("status", "W01"))
        with self.assertRaises(ValueError):
            self.cli("claim", "W01")
        with self.assertRaises(ValueError):
            self.cli("repair", "W04")
        self.cli("repair", "W01")
        self.assertEqual(self.git("rev-parse", "main"), self.git("rev-parse", "lean/W01^"))
        self.assertIn("W01 REPAIRING", self.cli("status"))
        with self.assertRaises(ValueError):
            self.cli("repair", "W01")
        with self.assertRaisesRegex(ValueError, "No work"):
            self.submit()
        entry = self.work/self.row["paths"][0]
        entry.write_text("-- correction\n")
        self.cli("resume", "W01")
        self.assertEqual(entry.read_text(), "-- correction\n")
        self.submit()
        self.assertIn("W01 REPAIR_DRAFT", self.cli("status"))
        self.assertIn("W04 READY", self.cli("status"))
        entry.write_text("-- second correction\n")
        self.submit()
        self.assertEqual(len(self.prs), 2)
        self.prs[-1]["draft"] = False
        self.assertIn("W01 REPAIR_REVIEW", self.cli("status"))
        with self.assertRaisesRegex(ValueError, "draft"):
            self.submit("--partial")
        self.git("merge", "--no-ff", "lean/W01", "-m", "merge repair")
        self.git("push", "origin", "main")
        self.prs[-1].update(state="closed", merged_at="now")
        self.assertIn("W01 DONE", self.cli("status"))
        self.cli("repair", "W01")
        self.assertEqual(self.remote_tip(), self.git("-C", str(self.work), "rev-parse", "HEAD"))

    def test_deleted_branch_and_helper_only(self):
        self.git("push", "origin", "--delete", "lean/W01")
        self.cli("repair", "W01")
        helper = (self.work/self.row["paths"][0]).with_suffix("")/"Helper.lean"
        helper.parent.mkdir()
        helper.write_text("-- helper\n")
        self.submit()
        self.assertIn("W01 REPAIR_DRAFT", self.cli("status"))

    def test_dirty_worktree_and_unmerged_tip(self):
        old = self.remote_tip()
        self.git("worktree", "add", "-b", "lean/W01", str(self.work), old)
        (self.work/self.row["paths"][0]).write_text("-- local\n")
        with self.assertRaisesRegex(ValueError, "Preserve"):
            self.cli("repair", "W01")
        self.assertEqual(self.remote_tip(), old)
        self.git("-C", str(self.work), "commit", "-am", "local edits")
        with self.assertRaises(ValueError):
            self.cli("repair", "W01")
        self.assertEqual(self.remote_tip(), old)
        self.git("push", "origin", "lean/W01")
        self.assertIn("W01 CHECK", self.cli("status"))
        with self.assertRaises(ValueError):
            self.cli("repair", "W01")

    def test_scope_and_operator(self):
        self.cli("repair", "W01")
        old = self.remote_tip()
        (self.work/queue.GRANTS).write_text("out of scope\n")
        with self.assertRaisesRegex(ValueError, "Out of scope"):
            self.submit()
        self.assertEqual(self.remote_tip(), old)
        self.prs.append(self.pr())
        self.prs[-1]["user"]["login"] = "other"
        self.assertIn("W01 CHECK", self.cli("status"))
        with self.assertRaises(ValueError):
            self.cli("resume", "W01")

    def test_remote_moved_after_snapshot(self):
        self.cli("repair", "W01")
        old = self.remote_tip()
        self.git("-C", str(self.work), "commit", "--allow-empty", "-m", "other session")
        self.git("push", "origin", "lean/W01")
        with self.assertRaisesRegex(ValueError, "Remote changed"):
            queue.push_branch("lean/W01", old, old)
        self.assertNotEqual(old, self.remote_tip())

    def test_delegated_repair_keeps_operator(self):
        delegate = queue.OWNERS["Z"]
        (self.root/queue.GRANTS).write_text("id\tdelegate\nW01\t"+delegate+"\n")
        self.git("commit", "-am", "grant W01")
        self.git("push", "origin", "main")
        with self.assertRaisesRegex(ValueError, "delegated"):
            self.cli("repair", "W01")
        self.me = {"login": delegate, "id": 43}
        with self.assertRaisesRegex(ValueError, "on-behalf-of"):
            self.cli("repair", "W01")
        behalf = ("--on-behalf-of", queue.OWNERS["W"])
        self.cli("repair", "W01", *behalf)
        self.assertIn("active="+delegate, self.cli("status", "W01"))
        self.cli("resume", "W01", *behalf)
        (self.work/self.row["paths"][1]).write_text("-- corrected\n")
        self.submit(*behalf)
        self.assertIn("W01 REPAIR_DRAFT", self.cli("status"))

    def test_worktree_predating_z_owner_change(self):
        self.cli("repair", "W01")
        path = "Lean/tasks/Z.tsv"
        current = self.root/path
        prior = (self.work/path).read_text(encoding="utf-8")
        old_login = queue.OWNERS["Z"]
        with patch.dict(queue.OWNERS, Z="new-z-login"):
            current.write_text(prior.replace("\t"+old_login+"\t", "\tnew-z-login\t"),
                               encoding="utf-8")
            self.git("commit", "-am", "change Z owner")
            self.git("push", "origin", "main")
            (self.work/self.row["paths"][0]).write_text("-- corrected\n")
            (self.work/path).write_text(prior.replace("Z01\t", "Z99\t"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "metadata"):
                self.submit()
            (self.work/path).write_text(prior, encoding="utf-8")
            self.assertIn("test-pr", self.submit())

    def test_first_submission_still_needs_both_entries(self):
        self.prs.clear()
        self.git("worktree", "add", "-b", "lean/W01", str(self.work), "main")
        (self.work/self.row["paths"][0]).write_text("-- one file\n")
        with self.assertRaisesRegex(ValueError, "Missing entry files"):
            queue.submit(self.row, self.me, self.git("rev-parse", "main"), self.remote_tip(),
                         [], "test", False, self.work)
