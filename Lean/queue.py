"""Manage the two Harder Lean work queues. Python 3.10+, Git, GitHub CLI.

Run in a fresh repository clone. check and graph work offline.
status [ID] reads GitHub. claim [ID] reserves a branch and makes a worktree.
repair ID reserves a completed task again on its original lean/ID branch.
resume ID locates a previous checkout. submit ID --note TEXT publishes a draft.
Use --on-behalf-of LOGIN with a specific task only after owner approval.
After submit, agents have standing authorization to merge completed task PRs
under Lean/QUEUE.txt. The CLI itself leaves merging to the agent.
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
REPO_OWNER = REPO.split("/")[0]
GRANTS = "Lean/tasks/delegations.tsv"
API = "repos/" + REPO
URL = "https://github.com/" + REPO
OWNERS = {"W": "asbalatica", "Z": "zhangkanuo"}
BASE = "main"
BR = "lean/"
REPAIRS = {"REPAIRING", "REPAIR_DRAFT", "REPAIR_REVIEW"}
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


def parse_delegations(rows, content):
    table = csv.DictReader(content.splitlines(), delimiter="\t")
    require(table.fieldnames == ["id", "delegate"], "Bad delegation table header")
    grants = {}
    for row in table:
        i, actor = row["id"], row["delegate"]
        require(i in rows and i not in grants and None not in row
                and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}", actor or "")
                and actor.casefold() != rows[i]["owner"].casefold(),
                f"Invalid delegation for {i}")
        grants[i] = actor
    return grants


def authorize(row, actor, behalf, grant, holder):
    owner, i = row["owner"], row["id"]
    if actor == owner:
        require(not behalf, "Omit --on-behalf-of for your own task")
        require(not grant, f"{i} is delegated to {grant} on main")
    else:
        require(behalf == owner, f"{i} belongs to {owner}'s queue. "
                f"With repository owner approval, specify --on-behalf-of {owner}.")
        require(actor == (grant or REPO_OWNER),
                f"No repository owner approval for {actor} on {i}. See {GRANTS} on main.")
    require(not holder or holder == actor, f"{i} already has an active assignee: {holder}")


def identity(me):
    return {"name": me["login"], "email": f"{me['id']}+{me['login']}@users.noreply.github.com"}


def claim_message(row, actor):
    return f"Queue: {row['id']} claimed by {actor} for {row['owner']}"


def repair_message(row, actor):
    return f"Queue: {row['id']} repair by {actor} for {row['owner']}"


def repair_holders(rows, main, branches, prs):
    """Only an unmerged repair reservation can reactivate a completed branch."""
    merged = [i for i in rows if BR+i in branches
              and any(p.get("merged_at") for p in prs.get(BR+i, []))]
    if not merged:
        return {}
    landed = set(git("rev-list", main).splitlines())
    pending = [i for i in merged if branches[BR+i] not in landed]
    if not pending:
        return {}
    git("fetch", "--no-tags", "--no-recurse-submodules", "origin",
        *["refs/heads/"+BR+i for i in pending])
    holders = {}
    for i in pending:
        tip = branches[BR+i]
        first = git("log", "--first-parent", "--reverse", "--format=%H %s",
                    main+".."+tip).splitlines()
        # An unrelated unmerged tip is never a free reservation.
        holders[i] = None
        if first:
            sha, _, subject = first[0].partition(" ")
            match = re.fullmatch(rf"Queue: {i} repair by (\S+) for {rows[i]['owner']}", subject)
            if (match and git("show", "-s", "--format=%P", sha) in landed
                    and not git("diff", "--name-only", sha+"^", sha)):
                holders[i] = match[1]
    return holders


def reservation(row, me, main):
    actor = me["login"]
    if actor == row["owner"]:
        return main
    # Reserve the SAME branch atomically. A file-free commit identifies the
    # operator across machines even before the first PR. It grants no rights.
    tree = git("rev-parse", main+"^{tree}")
    result = api(API+"/git/commits", {
        "message": claim_message(row, actor),
        "tree": tree, "parents": [main], "author": identity(me)})
    require(result["tree"]["sha"] == tree and [p["sha"] for p in result["parents"]] == [main],
            "Unexpected reservation commit")
    return result["sha"]


def active_holders(rows, states, main, branches, prs, ids):
    holders, pending = {}, []
    for i in ids:
        state = states[i][0]
        if state in {"DRAFT", "REVIEW"}:
            pr = next(p for p in prs[BR+i] if p["state"] == "open")
            holders[i] = pr["user"]["login"]
        elif state == "CLAIMED":
            pending.append(i)
    if pending:
        git("fetch", "--no-tags", "--no-recurse-submodules", "origin",
            *["refs/heads/"+BR+i for i in pending])
    for i in pending:
        tip = branches[BR+i]
        first = git("log", "--first-parent", "--reverse", "--format=%s",
                    main+".."+tip).splitlines()
        if first:
            marker = re.fullmatch(rf"Queue: {i} claimed by (\S+) for {rows[i]['owner']}", first[0])
            holders[i] = marker[1] if marker else rows[i]["owner"]
    return holders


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


def classify(rows, paths, branches, prs, repairs=None):
    repairs = repairs or {}
    states = {}
    for i in sorted(rows, key=lambda k: rows[k]["level"]):
        r = rows[i]
        branch = BR+i
        history = prs.get(branch, [])
        opened = [p for p in history if p["state"] == "open"]
        # The previous accepted version stays on main during a repair.
        waiting = [k for k in r["deps"] if states[k][0] not in REPAIRS | {"DONE"}]
        merged = any(p.get("merged_at") for p in history)
        complete = set(r["paths"]) <= paths
        present = any(allowed(r, p) for p in paths)
        if merged and complete and not waiting and len(opened) <= 1:
            if i not in repairs:
                state = "CHECK" if opened else "DONE"
            elif not repairs[i]:
                state = "CHECK"
            elif not opened:
                state = "REPAIRING"
            elif (opened[0]["user"]["login"] != repairs[i]
                  or opened[0]["head"]["sha"] != branches.get(branch)):
                state = "CHECK"
            else:
                state = "REPAIR_DRAFT" if opened[0].get("draft") else "REPAIR_REVIEW"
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


def existing_worktree(branch):
    trees = git("worktree", "list", "--porcelain", "-z").split("\0")
    here = ""
    for line in trees:
        if line.startswith("worktree "):
            here = line[9:]
        if line == "branch refs/heads/"+branch:
            return Path(here).resolve()
    return None


def check_repair_checkout(i, main):
    """Refuse local changes or unmerged commits before reserving remotely."""
    branch = BR+i
    here = existing_worktree(branch)
    if here:
        require(not git("-C", str(here), "status", "--porcelain", "--untracked-files=all"),
                f"Preserve local changes in {here}. Use a clean checkout.")
    else:
        dest = ROOT.parent / ("harder-proof-"+i)
        require(not dest.exists(), f"Preserve existing path {dest}. Use a fresh clone.")
    local = git("branch", "--list", "--format=%(objectname)", branch)
    if local:
        git("merge-base", "--is-ancestor", local, main)


def worktree(i, sha, repair=False):
    branch = BR+i
    here = existing_worktree(branch)
    if here and not repair:
        print("Existing checkout (preserved):", here)
        return
    dest = here or ROOT.parent / ("harder-proof-"+i)
    if not here:
        require(not dest.exists(), f"Preserve existing path {dest}. Resume in a fresh clone.")
        if repair and git("branch", "--list", branch):
            git("worktree", "add", str(dest), branch)
        else:
            git("worktree", "add", "-b", branch, str(dest), sha)
    if repair:
        # Resume may already have unpublished commits or edits. Never reset them.
        if git("-C", str(dest), "merge-base", "HEAD", sha) != sha:
            require(not git("-C", str(dest), "status", "--porcelain", "--untracked-files=all"),
                    f"Preserve local changes in {dest}. Inspect before resuming.")
            git("-C", str(dest), "merge", "--ff-only", sha)
    print("Worktree:", dest)


def push_branch(branch, sha, remote):
    ref = API+"/git/ref/heads/"+branch
    git("merge-base", "--is-ancestor", remote, sha)
    require(api(ref)["object"]["sha"] == remote, "Remote changed. Refresh status.")
    if sha != remote:
        git("-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential",
            "push", URL+".git", sha+":refs/heads/"+branch)
    require(api(ref)["object"]["sha"] == sha, "Unconfirmed branch head. Check before retrying.")


def start_repair(row, me, main, remote):
    i = row["id"]
    check_repair_checkout(i, main)
    author = identity(me)
    # An empty child of main makes even an owner's reservation exclusive.
    tip = git("-c", "user.name="+author["name"], "-c", "user.email="+author["email"],
              "commit-tree", main+"^{tree}", "-p", main, "-m", repair_message(row, me["login"]))
    if not remote:
        # The API can only create refs at objects already present on GitHub.
        # Create-only at main, then publish the local marker by normal push.
        api(API+"/git/refs", {"ref": "refs/heads/"+BR+i, "sha": main})
        remote = main
    push_branch(BR+i, tip, remote)
    print("Repair reserved:", URL+"/tree/"+BR+i)
    worktree(i, tip, repair=True)


def submit(row, me, main, remote, history, note, partial, workdir=None, repair=False):
    i = row["id"]
    branch = BR+i
    root = workdir.resolve() if workdir else ROOT
    if workdir:
        require(root == existing_worktree(branch), "Use the registered worktree for "+branch)
        for p in META:
            if p == "Lean/queue.py":
                continue
            local = (root/p).read_text(encoding="utf-8")
            current = (ROOT/p).read_text(encoding="utf-8")
            if p == "Lean/tasks/Z.tsv" and local != current:
                # An older checkout can retain its committed Z owner column.
                # Authorization always uses the current main catalog.
                require(local.rstrip("\r\n") == git("show", branch+":"+p),
                        "Task metadata or pins changed: "+p)
                local = re.sub(r"^(Z[0-9]+\t)[^\t\r\n]+\t", rf"\g<1>{OWNERS['Z']}\t",
                               local, flags=re.MULTILINE)
            require(local == current, "Task metadata or pins changed: "+p)

    def task_git(*args):
        return git("-C", str(root), *args) if workdir else git(*args)

    require(task_git("branch", "--show-current") == branch, "Run submit inside the task worktree")
    require(remote and task_git("merge-base", "--is-ancestor", remote, "HEAD") == "",
            "Remote advanced. Do not overwrite it.")
    require(note and 1 <= len(note.strip()) <= 1200, "Supply a concise public --note")
    opened = next((p for p in history if p["state"] == "open"), None)
    if opened:
        require(opened["user"]["login"] == me["login"] and opened["head"]["sha"] == remote,
                "Verify PR owner and head before continuing")
    base = task_git("merge-base", main, "HEAD")
    require(not task_git("rev-list", "--merges", base+"..HEAD"), "Unexpected merge in task")
    # Check all prior commits too. A deleted file in history would still be published.
    touched = set(task_git("log", "--format=", "--name-only", "--no-renames", base+"..HEAD").splitlines()) - {""}
    tracked = set(task_git("diff", "--no-renames", "--name-only", "HEAD", "--").splitlines())
    staged = set(task_git("diff", "--no-renames", "--cached", "--name-only", "--").splitlines())
    fresh = {p for p in task_git("ls-files", "--others", "--exclude-standard").splitlines()
             if allowed(row, p)}
    files = tracked | staged | fresh
    require(files or touched, "No work to upload")
    for p in files | touched:
        require(allowed(row, p), "Out of scope: "+p)
        path = root / p
        require(path.is_file() and not path.is_symlink() and path.resolve() == path,
                "Only regular files allowed: "+p)
        require(path.read_text(encoding="utf-8").strip(), "Empty file: "+p)
    if not partial and not repair:
        require(set(row["paths"]) <= files | touched, "Missing entry files. Use --partial for a draft.")
    title = f"[{i}] " + ("Repair: " if repair else "") + row["goal"]
    if files:
        task_git("add", "--", *sorted(files))
        task_git("diff", "--cached", "--check")
        if task_git("diff", "--cached", "--name-only"):
            author = identity(me)
            message = title
            # Older reservations may still point at main with no claim marker.
            if me["login"] != row["owner"] and base == task_git("rev-parse", "HEAD"):
                message = claim_message(row, me["login"])+"\n\n"+message
            task_git("-c", "user.name="+author["name"], "-c", "user.email="+author["email"],
                "commit", "-m", message, "--", *sorted(files))
    sha = task_git("rev-parse", "HEAD")
    changed = set(task_git("diff", "--no-renames", "--name-only", base, sha).splitlines())
    require(changed and all(allowed(row, p) for p in changed), "Check committed paths")
    if repair:
        for path in row["paths"]:
            require(task_git("show", sha+":"+path).strip(), "Missing entry: "+path)
    elif not partial:
        require(set(row["paths"]) <= changed, "Entry missing from commit")
    push_branch(branch, sha, remote)
    print("Uploaded:", URL+"/commit/"+sha)
    if not opened:
        attribution = (f"\n\nSubmitted by {me['login']} on behalf of {row['owner']}."
                       if me["login"] != row["owner"] else "")
        body = ("Task "+i+" · "+row["parts"]+"\n\nPrerequisites: "+row["requires"]+
                attribution+"\n\n"+("Partial work. " if partial else "")+note.strip()+
                "\n\nDraft. Review the current head and proof dependencies before merging.")
        opened = api(API+"/pulls", {"title": title, "body": body,
                                    "head": branch, "base": BASE, "draft": True})
    pr = api(API+"/pulls/"+str(opened["number"]))
    print("PR:", pr["html_url"])
    require(pr["state"] == "open" and pr["base"]["ref"] == BASE
            and pr["head"]["ref"] == branch and pr["head"]["sha"] == sha,
            "Check the PR head before retrying. Do not open a second PR.")
    if partial:
        print("Partial work: keep this PR in draft.")
    else:
        print("Agent: once this task and its checks are complete, mark the PR ready and merge "
              "without asking again. Follow Lean/QUEUE.txt and verify the merge and DONE status.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("action", choices=["check", "graph", "status", "claim", "repair", "resume", "submit"])
    parser.add_argument("id", nargs="?", type=str.upper)
    parser.add_argument("--note")
    parser.add_argument("--partial", action="store_true")
    parser.add_argument("--on-behalf-of", metavar="LOGIN",
                        help="original task owner, only with repository owner approval and a task ID")
    parser.add_argument("--worktree", type=Path, metavar="PATH",
                        help="submit from a registered task checkout using the updated main script")
    a = parser.parse_args()
    rows = catalog()
    i = a.id
    require(not i or i in rows, "Unknown task ID")
    if a.on_behalf_of is not None:
        require(i and a.action in {"claim", "repair", "resume", "submit"} and a.on_behalf_of,
                "--on-behalf-of needs an explicit task ID and claim, repair, resume or submit")
    require(a.action != "repair" or i, "Specify the completed task ID to repair")
    require(not a.worktree or a.action == "submit", "--worktree is only for submit")
    if a.action == "check":
        if (ROOT/GRANTS).is_file():
            parse_delegations(rows, (ROOT/GRANTS).read_text(encoding="utf-8"))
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
    repairs = repair_holders(rows, sha, branches, prs)
    states = classify(rows, paths, branches, prs, repairs)
    # Only the fetched main branch is authoritative, never a local edit.
    grants = parse_delegations(rows, git("show", sha+":"+GRANTS)) if GRANTS in paths else {}
    ready = [k for k, r in rows.items() if r["owner"] == user and k not in grants
             and states[k][0] == "READY"]
    ids = [i] if i else (rows if a.action == "status" else [])
    holders = active_holders(rows, states, sha, branches, prs, ids)
    holders.update({k: v for k, v in repairs.items() if v})
    if a.action == "status":
        for k in ids:
            state, wait = states[k]
            print(k, state, "needs="+(",".join(wait) or "-"), "owner="+rows[k]["owner"],
                  *(["delegate="+grants[k]] if k in grants else []),
                  *(["active="+holders[k]] if k in holders else []), rows[k]["goal"],
                  *[p["html_url"] for p in prs.get(BR+k, [])])
            if i:
                print("Files:", *rows[k]["paths"], "\nUnlocks:",
                      *[j for j, r in rows.items() if k in r["deps"]])
        print("Ready for", user+":", *ready)
        proxy = [k for k, r in rows.items() if r["owner"] != user and states[k][0] == "READY"
                 and grants.get(k, REPO_OWNER) == user]
        if proxy:
            print("Only with explicit approval (--on-behalf-of LOGIN):", *proxy)
        return
    require(api(API)["permissions"]["push"],
            "Check the signed-in account's write access and repository invitation")
    if not i and a.action == "claim":
        require(ready, "No ready task. Check status for previous claims, PRs and dependencies.")
        i = ready[0]
    require(i, "Specify the task ID")
    authorize(rows[i], user, a.on_behalf_of, grants.get(i), holders.get(i))
    if a.on_behalf_of:
        print(f"Delegation: {user} acting for {a.on_behalf_of} on {i}")
    state, wait = states[i]
    branch = BR+i
    print(i, state, rows[i]["goal"], "Files:", *rows[i]["paths"])
    require(not wait, "Unmerged: "+",".join(wait))
    if a.action == "repair":
        require(state == "DONE", "Repair needs a DONE task. Resume an active repair instead.")
        start_repair(rows[i], me, sha, branches.get(branch))
    elif a.action == "claim":
        require(state == "READY", "Already reserved or complete. Do not start another copy.")
        require(not (ROOT.parent / ("harder-proof-"+i)).exists(), "Local checkout exists. Inspect it first.")
        tip = reservation(rows[i], me, sha)
        # Create only. Never update an existing ref as part of claiming a task.
        result = api(API+"/git/refs", {"ref": "refs/heads/"+branch, "sha": tip})
        require(result["ref"] == "refs/heads/"+branch and result["object"]["sha"] == tip,
                "Uncertain claim. Refresh status before doing any work.")
        print("Reserved:", URL+"/tree/"+branch)
        if tip != sha:
            git("fetch", "--no-tags", "origin", "refs/heads/"+branch)
            require(git("rev-parse", "FETCH_HEAD") == tip, "Refresh before resuming")
        worktree(i, tip)
    else:
        require(state in {"CLAIMED", "DRAFT", "REVIEW"} | REPAIRS,
                "Check task status. For a DONE task, first run repair "+i)
        if a.action == "resume":
            git("fetch", "--no-tags", "origin", "refs/heads/"+branch)
            require(git("rev-parse", "FETCH_HEAD") == branches[branch], "Refresh before resuming")
            worktree(i, branches[branch], repair=state in REPAIRS)
        else:
            require(not a.partial or state not in {"REVIEW", "REPAIR_REVIEW"},
                    "Return the existing PR to draft first")
            submit(rows[i], me, sha, branches[branch], prs.get(branch, []), a.note, a.partial,
                   a.worktree, repair=state in REPAIRS)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except (CycleError, ValueError, OSError, KeyError) as exc:
        sys.exit("Stopped. Recheck status before retrying. "+str(exc))
