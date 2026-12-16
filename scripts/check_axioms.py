#!/usr/bin/env python3
"""Axiom audit for the PowerfreeAliquot development.

Re-elaborates PowerfreeAliquot/Audit.lean and checks that every `#print axioms` report lists only
the three standard axioms of Lean 4 and Mathlib.  Exits with status 1 otherwise.

Run it from the repository root, after `lake build`:

    python3 scripts/check_axioms.py
"""
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_FILE = "PowerfreeAliquot/Audit.lean"


def check(output: str, expected_reports: int) -> list:
    """Return the list of problems found in the output of `lean` on the audit file."""
    problems = []
    with_axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    without_axioms = re.findall(r"'([^']+)' does not depend on any axioms", output)
    for name, axioms in with_axioms:
        used = {a.strip() for a in axioms.replace("\n", " ").split(",") if a.strip()}
        extra = sorted(used - ALLOWED)
        if extra:
            problems.append(f"{name} depends on {', '.join(extra)}")
    found = len(with_axioms) + len(without_axioms)
    if found != expected_reports:
        problems.append(f"expected {expected_reports} axiom reports, found {found}")
    if re.search(r"\berror\b", output):
        problems.append("the output of lean contains an error")
    return problems


def main() -> int:
    with open(AUDIT_FILE, encoding="utf-8") as f:
        expected = sum(1 for line in f if line.startswith("#print axioms"))
    proc = subprocess.run(["lake", "env", "lean", AUDIT_FILE], capture_output=True, text=True)
    output = proc.stdout + proc.stderr
    print(output)
    problems = check(output, expected)
    if proc.returncode != 0:
        problems.append(f"lean exited with status {proc.returncode}")
    if problems:
        for p in problems:
            print("FAIL:", p)
        return 1
    print(f"OK: {expected} theorems audited; no axioms other than {', '.join(sorted(ALLOWED))}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
