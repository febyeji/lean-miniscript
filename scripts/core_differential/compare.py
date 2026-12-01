#!/usr/bin/env python3
"""Compare exact VerifyScript error tags. Run from the repository root."""

import argparse
import itertools
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True


def outputs(executable, batch):
    data = "".join(line + "\n" for _, line, _ in batch)
    proc = subprocess.run([executable], input=data, text=True, stdout=subprocess.PIPE, check=True)
    tags = proc.stdout.splitlines()
    if len(tags) != len(batch):
        raise SystemExit(f"{executable} returned {len(tags)} verdicts for {len(batch)} cases")
    return tags


def rows(args):
    from cases import cases, flag_sweep, structured

    if args.replay:
        with args.replay.open() as source:
            for line in source:
                if line.strip():
                    yield "replay", line.strip(), None
        return
    for case in structured():
        yield case.path, case.line(), case.expected
    for seed in args.seed or [341, 379]:
        for case in cases(seed, args.count):
            yield case.path, case.line(), case.expected
    if args.all_flags:
        for case in flag_sweep(args.all_flags):
            yield case.path, case.line(), case.expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference-dir", type=Path, default=Path(".lake/core-differential"))
    parser.add_argument("--lean", type=Path, default=Path(".lake/build/bin/core_differential"))
    parser.add_argument("--seed", action="append", type=int, help="repeat to run multiple streams")
    parser.add_argument("--count", type=int, default=256, help="generated cases per seed")
    parser.add_argument("--all-flags", nargs="?", const="all",
                        choices=("all", "legacy", "p2sh", "p2wsh", "p2sh-p2wsh", "p2wpkh",
                                 "p2sh-p2wpkh", "keypath", "scriptpath"),
                        help="check every admissible mask on all eight paths or one selected path")
    parser.add_argument("--replay", type=Path, help="read exact fixture lines instead of generating")
    args = parser.parse_args()
    if args.count < 0:
        parser.error("--count must be nonnegative")
    sys.path.insert(0, str(args.reference_dir.resolve()))
    reference = args.reference_dir / "core_reference"
    totals, accepts = Counter(), Counter()
    fixtures = rows(args)
    while batch := list(itertools.islice(fixtures, 2048)):
        core = outputs(reference, batch)
        lean = outputs(args.lean, batch)
        for (path, line, expected), cpp, model in zip(batch, core, lean, strict=True):
            totals[path] += 1
            if cpp != model or (expected is not None and cpp != expected):
                print(f"case {sum(totals.values())} ({path}): Core={cpp} Lean={model} expected={expected}",
                      file=sys.stderr)
                print(line, file=sys.stderr)
                return 1
            accepts[path] += cpp == "OK"
    if not totals:
        parser.error("no cases")
    print(f"matched={sum(totals.values())} mismatched=0")
    for path in sorted(totals):
        print(f"{path}: {totals[path]} matched, {accepts[path]} accepted")
    return 0


if __name__ == "__main__":
    sys.exit(main())
