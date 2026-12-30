"""Local entry points for the change-aware CI checks. Run from the project root."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess


PIN_LABEL = "pin-update"
WORKFLOW = ".github/workflows/ci.yml"
CORE_REV = r"(?m)^\s*CORE_REVISION:\s*['\"]?([0-9a-f]{40})['\"]?[ \t]*$"
HASH160_REV = r'\brequire\s+lean_hash160\s+from\s+git\s+"[^"]+"\s*@\s*"([^"]+)"'
README_REV = r"https://raw\.githubusercontent\.com/bitcoin/bitcoin/([^/\s]+)/src/test/data/script_tests\.json"
# The regex checks a lowercase verb slot. Reviewing its meaning requires a reader.
SUBJECT = re.compile(r"(feat|fix|refactor|docs|test|chore|perf|style)\([\w./-]+\): [a-z]+ \S.*")


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def event():
    return json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())


def revision_range():
    name = os.environ["GITHUB_EVENT_NAME"]
    data = event()
    head = git("rev-parse", "HEAD").strip()
    if name == "pull_request":
        pr = data["pull_request"]
        head = pr["head"]["sha"]
        base = git("merge-base", pr["base"]["sha"], head).strip()
    elif name == "push" and data["before"] != "0" * 40:
        base = data["before"]
    else:
        parents = git("rev-list", "--parents", "-1", head).split()[1:]
        if name == "workflow_dispatch" and parents:
            base = parents[0]
        else:
            base = subprocess.check_output(
                ["git", "hash-object", "-w", "-t", "tree", "--stdin"], input=b""
            ).decode().strip()
    print(f"base={base}\nhead={head}")


def declarations(base, head):
    paths = git("diff", "--name-only", "-z", "--diff-filter=ACMRT", base, head,
                "--", "LeanMiniscript.lean", "LeanMiniscript/*.lean").split("\0")
    modules = [path[:-5].replace("/", ".") for path in paths if path]
    # Import executable modules separately: each declares its own main.
    modules = modules or ["LeanMiniscript.Policy.Cli"]
    subprocess.run(["lake", "build", *["+" + mod for mod in modules]], check=True)
    # Release each imported Lean environment before loading the next one.
    # Several proof modules together can exceed the runner's memory.
    audit = ["lake", "env", "lean", "--run", "scripts/new_declaration_axioms.lean"]
    count = sum(int(subprocess.check_output([*audit, mod], text=True)) for mod in modules)
    print(count)
    if count != 0:
        raise SystemExit(1)


def matched_revision(pattern, source, path):
    values = re.findall(pattern, source)
    if len(set(values)) != 1:
        raise SystemExit(f"expected a single revision in {path}, found {values}")
    return values[0]


def core_revision():
    readme = matched_revision(README_REV, Path("README.md").read_text(), "README.md")
    workflow = matched_revision(CORE_REV, Path(WORKFLOW).read_text(), WORKFLOW)
    if readme != workflow:
        raise SystemExit(f"README.md uses {readme}; CI uses {workflow}")
    print(workflow)


def subjects(base, head):
    titles = git("log", "--no-merges", "--format=%s", f"{base}..{head}").splitlines()
    invalid = [title for title in titles if not SUBJECT.fullmatch(title)]
    if invalid:
        raise SystemExit("invalid commit subjects:\n" + "\n".join(invalid))
    print(f"checked {len(titles)} commit subjects")


def pins(base, head):
    if any(label["name"] == PIN_LABEL for label in event()["pull_request"]["labels"]):
        print(f"authorized by {PIN_LABEL}")
        return
    protected = git("diff", "--name-only", base, head, "--",
                    "lean-toolchain", "lake-manifest.json").splitlines()
    for path, pattern in [("lakefile.lean", HASH160_REV), (WORKFLOW, CORE_REV)]:
        before, after = [matched_revision(pattern, git("show", f"{rev}:{path}"), path)
                         for rev in (base, head)]
        if before != after:
            protected.append(path)
    if protected:
        raise SystemExit(f"PR needs {PIN_LABEL} for " + ", ".join(protected))
    print("pins unchanged")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("range", "core-revision"):
        commands.add_parser(name)
    for name in ("declarations", "subjects", "pins"):
        sub = commands.add_parser(name)
        sub.add_argument("base")
        sub.add_argument("head", nargs="?", default="HEAD")
    args = parser.parse_args()
    if args.command == "range":
        revision_range()
    elif args.command == "core-revision":
        core_revision()
    else:
        {"declarations": declarations, "subjects": subjects, "pins": pins}[args.command](
            args.base, args.head
        )
