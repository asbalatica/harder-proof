"""Offline checks for queue delegation. No GitHub, Git or Lean commands."""
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("harder_queue", Path(__file__).parents[1]/"queue.py")
queue = importlib.util.module_from_spec(spec)
spec.loader.exec_module(queue)
W, Z = queue.OWNERS["W"], queue.OWNERS["Z"]
ROWS = {"W01": {"id": "W01", "owner": W}, "Z01": {"id": "Z01", "owner": Z}}


class Delegation(unittest.TestCase):
    def test_explicit_proxy(self):
        task = ROWS["Z01"]
        queue.authorize(task, Z, None, None, None)
        queue.authorize(task, W, Z, None, None)
        for actor, behalf, grant, holder in [
            (W, None, None, None), (W, W, None, None), (W, Z, None, Z),
            (Z, None, None, W), ("other", Z, None, None), (W, Z, "other", None),
        ]:
            with self.subTest(actor=actor, behalf=behalf, grant=grant, holder=holder):
                with self.assertRaises(ValueError):
                    queue.authorize(task, actor, behalf, grant, holder)

    def test_grant_and_withdrawal(self):
        grants = queue.parse_delegations(ROWS, f"id\tdelegate\nW01\t{Z}\n")
        row = ROWS["W01"]
        queue.authorize(row, Z, W, grants["W01"], None)
        with self.assertRaises(ValueError):
            queue.authorize(row, W, None, grants["W01"], None)
        with self.assertRaises(ValueError):
            queue.authorize(row, Z, W, None, Z)
        for body in ["W01\t*", f"W01\t{W}", f"W02\t{Z}", f"W01\t{Z}\nW01\t{Z}"]:
            with self.assertRaises(ValueError):
                queue.parse_delegations(ROWS, "id\tdelegate\n"+body)

    def test_actor_persists_before_and_after_pr(self):
        row = ROWS["Z01"]
        branch = "lean/Z01"
        with patch.object(queue, "git", return_value="tree"), patch.object(queue, "api") as api:
            self.assertEqual(queue.reservation(row, {"login": Z}, "base"), "base")
            api.assert_not_called()
            api.return_value = {"sha": "tip", "tree": {"sha": "tree"}, "parents": [{"sha": "base"}]}
            tip = queue.reservation(row, {"login": W, "id": 42}, "base")
            payload = api.call_args.args[1]
            self.assertEqual(payload["author"]["name"], W)
            self.assertEqual(payload["parents"], ["base"])
            self.assertEqual(payload["tree"], "tree")
        states = {"Z01": ("CLAIMED", [])}
        with patch.object(queue, "git", side_effect=["", payload["message"]]):
            held = queue.active_holders(ROWS, states, "base", {branch: tip}, {}, ["Z01"])
            self.assertEqual(held, {"Z01": W})
        states["Z01"] = ("DRAFT", [])
        prs = {branch: [{"state": "open", "user": {"login": W}}]}
        with patch.object(queue, "git") as git:
            held = queue.active_holders(ROWS, states, "base", {branch: tip}, prs, ["Z01"])
            self.assertEqual(held, {"Z01": W})
            git.assert_not_called()


if __name__ == "__main__":
    unittest.main()
