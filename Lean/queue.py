"""Manage the two Harder Lean work queues. Python 3.10+, Git, GitHub CLI.

Run in a fresh repository clone. check and graph work offline.
status [ID] reads GitHub. claim [ID] reserves a branch and makes a worktree.
resume ID locates a previous checkout. submit ID --note TEXT publishes a draft.
No command merges, force-pushes, edits main or accepts an invitation.
"""
import argparse
import csv
from graphlib import TopologicalSorter, CycleError
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REPO = "asbalatica/harder-proof"
API = "repos/" + REPO
URL = "https://github.com/" + REPO
OWNERS = {"W": "asbalatica", "Z": "zhanghaozha"}
BASE = "main"
BR = "lean/"
META = ["Lean/queue.py", "Lean/setup.py", "Lean/lean-toolchain",
        "Lean/lakefile.toml", "Lean/lake-manifest.json"] + [f"Lean/tasks/{s}.tsv" for s in OWNERS]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*args, data=None):
    p = subprocess.run(args, cwd=ROOT, input=data, encoding="utf-8",
                       errors="replace", capture_output=True, check=False)
    if p.returncode:
        raise ValueError(p.stderr.strip() or f"{args[0]} failed ({p.returncode})")
    return p.stdout.rstrip("\r\n")


def git(*args):
    return run("git", *args)


def api(endpoint, payload=None, pages=False):
    cmd = ["gh", "api", "--hostname", "github.com", endpoint]
    if pages:
        cmd += ["--paginate", "--slurp"]
    if payload is not None:
        cmd += ["--method", "POST", "--input", "-"]
    data = json.loads(run(*cmd, data=json.dumps(payload) if payload is not None else None))
    return [v for page in data for v in page] if pages else data


def catalog():
    rows, used, parts = {}, set(), set()
    for side, actor in OWNERS.items():
        with (ROOT / f"Lean/tasks/{side}.tsv").open(encoding="utf-8-sig") as f:
            for row in csv.DictReader(f, delimiter="\t"):
                i = row["id"]
                require(i not in rows and re.fullmatch(side+r"[0-9]{2,}", i)
                        and row["owner"] == actor, f"Invalid ID/owner {i}")
                for part in row["parts"].split(","):
                    require(part and part not in parts, f"Repeated part {part}")
                    parts.add(part)
                row["deps"] = [] if row["requires"] == "-" else row["requires"].split(",")
                row["paths"] = ["Lean/" + p for p in row["files_in_Lean"].split(",")]
                for p in row["paths"]:
                    require(re.fullmatch(r"Lean/Harder(?:/[A-Za-z][A-Za-z0-9_]*)*\.lean", p),
                            f"Unexpected path {p}")
                    x = p.casefold()
                    require(x not in used and not any(
                        a.startswith(b[:-5] + "/") for a, b in
                        [(x, y) for y in used] + [(y, x) for y in used]
                        if b.endswith(".lean") and b != "lean/harder.lean"), f"Overlap {p}")
                    used.add(x)
                rows[i] = row
    edges = {i: r["deps"] for i, r in rows.items()}
    for i, deps in edges.items():
        require(len(set(deps)) == len(deps) and set(deps) <= rows.keys(), f"Bad dependencies {i}")
    for i in TopologicalSorter(edges).static_order():
        rows[i]["level"] = 1 + max((rows[k]["level"] for k in edges[i]), default=0)
    return rows


def allowed(row, path):
    if path in row["paths"]:
        return True
    return bool(re.fullmatch(r"Lean/Harder(?:/[A-Za-z][A-Za-z0-9_]*)+\.lean", path)) and any(
        path.startswith(p[:-5]+"/") for p in row["paths"] if p.startswith("Lean/Harder/"))


def snapshot():
    accepted = {URL, URL+".git", "git@github.com:"+REPO+".git"}
    for flag in ([], ["--push"]):
        require(git("remote", "get-url", *flag, "--all", "origin") in accepted, "Wrong origin")
    me = api("user")
    git("fetch", "--no-tags", "--no-recurse-submodules", "origin", "refs/heads/"+BASE)
    main = git("rev-parse", "FETCH_HEAD")
    for p in META:
        require(git("show", main+":"+p) == (ROOT / p).read_text(encoding="utf-8").rstrip("\r\n"),
                "Queue changed. Use a fresh clone of main, preserving local work.")
    paths = set(git("ls-tree", "-r", "--name-only", main, "--", "Lean").splitlines())
    branches = {b["name"]: b["commit"]["sha"]
                for b in api(API+"/branches?per_page=100", pages=True)}
    require(branches.get(BASE) == main, "main changed. Refresh status.")
    prs = {}
    for pr in api(API+"/pulls?state=all&base=main&per_page=100", pages=True):
        h = pr["head"]
        if (h.get("repo") or {}).get("full_name") == REPO and h["ref"].startswith(BR):
            prs.setdefault(h["ref"], []).append(pr)
    return me, main, paths, branches, prs


def classify(rows, paths, branches, prs):
    states = {}
    for i in sorted(rows, key=lambda k: rows[k]["level"]):
        r = rows[i]
        branch = BR+i
        history = prs.get(branch, [])
        opened = [p for p in history if p["state"] == "open"]
        waiting = [k for k in r["deps"] if states[k][0] != "DONE"]
        merged = any(p.get("merged_at") for p in history)
        complete = set(r["paths"]) <= paths
        present = any(allowed(r, p) for p in paths)
        if merged and complete and not waiting and not opened:
            state = "DONE"
        elif merged or present or len(opened) > 1:
            state = "CHECK"
        elif opened:
            state = ("DRAFT" if opened[0].get("draft") else "REVIEW") if branch in branches else "CHECK"
        elif history:
            state = "CLOSED"
        elif branch in branches:
            state = "CLAIMED"
        else:
            state = "WAIT" if waiting else "READY"
        states[i] = (state, waiting)
    return states


def worktree(i, sha):
    branch = BR+i
    trees = git("worktree", "list", "--porcelain", "-z").split("\0")
    here = ""
    for line in trees:
        if line.startswith("worktree "):
            here = line[9:]
        if line == "branch refs/heads/"+branch:
            print("Existing checkout (preserved):", here)
            return
    dest = ROOT.parent / ("harder-proof-"+i)
    require(not dest.exists(), f"Preserve existing path {dest}. Resume in a fresh clone.")
    git("worktree", "add", "-b", branch, str(dest), sha)
    print("Worktree:", dest)


def submit(row, me, main, remote, history, note, partial):
    i = row["id"]
    branch = BR+i
    require(git("branch", "--show-current") == branch, "Run submit inside the task worktree")
    require(remote and git("merge-base", "--is-ancestor", remote, "HEAD") == "",
            "Remote advanced. Do not overwrite it.")
    require(note and 1 <= len(note.strip()) <= 1200, "Supply a concise public --note")
    opened = next((p for p in history if p["state"] == "open"), None)
    if opened:
        require(opened["user"]["login"] == me["login"] and opened["head"]["sha"] == remote,
                "Verify PR owner and head before continuing")
    base = git("merge-base", main, "HEAD")
    require(not git("rev-list", "--merges", base+"..HEAD"), "Unexpected merge in task")
    # Check all prior commits too. A deleted file in history would still be published.
    touched = set(git("log", "--format=", "--name-only", base+"..HEAD").splitlines()) - {""}
    tracked = set(git("diff", "--name-only", "HEAD", "--").splitlines())
    staged = set(git("diff", "--cached", "--name-only", "--").splitlines())
    fresh = {p for p in git("ls-files", "--others", "--exclude-standard").splitlines()
             if allowed(row, p)}
    files = tracked | staged | fresh
    require(files or touched, "No work to upload")
    for p in files | touched:
        require(allowed(row, p), "Out of scope: "+p)
        path = ROOT / p
        require(path.is_file() and not path.is_symlink() and path.resolve() == path,
                "Only regular files allowed: "+p)
        require(path.read_text(encoding="utf-8").strip(), "Empty file: "+p)
    if not partial:
        require(set(row["paths"]) <= files | touched, "Missing entry files. Use --partial for a draft.")
    if files:
        git("add", "--", *sorted(files))
        git("diff", "--cached", "--check")
        if git("diff", "--cached", "--name-only"):
            login = me["login"]
            email = f"{me['id']}+{login}@users.noreply.github.com"
            git("-c", "user.name="+login, "-c", "user.email="+email,
                "commit", "-m", f"[{i}] {row['goal']}", "--", *sorted(files))
    sha = git("rev-parse", "HEAD")
    changed = set(git("diff", "--name-only", base, sha).splitlines())
    require(changed and all(allowed(row, p) for p in changed), "Check committed paths")
    if not partial:
        require(set(row["paths"]) <= changed, "Entry missing from commit")
    ref = API+"/git/ref/heads/"+branch
    require(api(ref)["object"]["sha"] == remote, "Remote changed. Refresh status.")
    if sha != remote:
        git("-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential",
            "push", URL+".git", sha+":refs/heads/"+branch)
    require(api(ref)["object"]["sha"] == sha, "Unconfirmed branch head. Check before retrying.")
    print("Uploaded:", URL+"/commit/"+sha)
    if not opened:
        body = ("Task "+i+" · "+row["parts"]+"\n\nPrerequisites: "+row["requires"]+
                "\n\n"+("Partial work. " if partial else "")+note.strip()+
                "\n\nDraft. Review the current head and proof dependencies before merging.")
        opened = api(API+"/pulls", {"title": f"[{i}] {row['goal']}", "body": body,
                                    "head": branch, "base": BASE, "draft": True})
    pr = api(API+"/pulls/"+str(opened["number"]))
    print("PR:", pr["html_url"])
    require(pr["state"] == "open" and pr["base"]["ref"] == BASE
            and pr["head"]["ref"] == branch and pr["head"]["sha"] == sha,
            "Check the PR head before retrying. Do not open a second PR.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["check", "graph", "status", "claim", "resume", "submit"])
    parser.add_argument("id", nargs="?", type=str.upper)
    parser.add_argument("--note")
    parser.add_argument("--partial", action="store_true")
    a = parser.parse_args()
    rows = catalog()
    i = a.id
    require(not i or i in rows, "Unknown task ID")
    if a.action == "check":
        print(len(rows), "tasks,", sum(len(r["deps"]) for r in rows.values()),
              "edges,", max(r["level"] for r in rows.values()), "levels")
        return
    if a.action == "graph":
        print("flowchart LR")
        for k, r in rows.items():
            if not i or k == i or k in rows[i]["deps"] or i in r["deps"]:
                print(f'  {k}["{k} {r["goal"]}"]')
            for d in r["deps"]:
                if not i or i in (k, d):
                    print(" ", d, "-->", k)
        return
    me, sha, paths, branches, prs = snapshot()
    user = me["login"]
    print("GitHub:", user, "main:", sha)
    states = classify(rows, paths, branches, prs)
    ready = [k for k, r in rows.items() if r["owner"] == user and states[k][0] == "READY"]
    if a.action == "status":
        for k in [i] if i else rows:
            state, wait = states[k]
            print(k, state, "needs="+(",".join(wait) or "-"), rows[k]["goal"],
                  *[p["html_url"] for p in prs.get(BR+k, [])])
            if i:
                print("Files:", *rows[k]["paths"], "\nUnlocks:",
                      *[j for j, r in rows.items() if k in r["deps"]])
        print("Ready for", user+":", *ready)
        return
    require(user in OWNERS.values() and api(API)["permissions"]["push"],
            "Check the signed-in author's write access and repository invitation")
    if not i and a.action == "claim":
        require(ready, "No ready task. Check status for previous claims, PRs and dependencies.")
        i = ready[0]
    require(i and rows[i]["owner"] == user, "Use a task from the signed-in author's queue")
    state, wait = states[i]
    branch = BR+i
    print(i, state, rows[i]["goal"], "Files:", *rows[i]["paths"])
    require(not wait, "Unmerged: "+",".join(wait))
    if a.action == "claim":
        require(state == "READY", "Already reserved or complete. Do not start another copy.")
        require(not (ROOT.parent / ("harder-proof-"+i)).exists(), "Local checkout exists. Inspect it first.")
        # Create only. Never update an existing ref as part of claiming a task.
        result = api(API+"/git/refs", {"ref": "refs/heads/"+branch, "sha": sha})
        require(result["ref"] == "refs/heads/"+branch and result["object"]["sha"] == sha,
                "Uncertain claim. Refresh status before doing any work.")
        print("Reserved:", URL+"/tree/"+branch)
        worktree(i, sha)
    else:
        require(state in {"CLAIMED", "DRAFT", "REVIEW"}, "Check task status before continuing")
        if a.action == "resume":
            git("fetch", "--no-tags", "origin", "refs/heads/"+branch)
            require(git("rev-parse", "FETCH_HEAD") == branches[branch], "Refresh before resuming")
            worktree(i, branches[branch])
        else:
            require(not a.partial or state != "REVIEW", "Return the existing PR to draft first")
            submit(rows[i], me, sha, branches[branch], prs.get(branch, []), a.note, a.partial)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except (CycleError, ValueError, OSError, KeyError) as exc:
        sys.exit("Stopped. Recheck status before retrying. "+str(exc))

