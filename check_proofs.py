"""Check the main theorems against written-out statements and audit what they depend on."""

import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE / "20261215-q23-integration"
GENERAL = HERE / "20261215-ramakrishnan-degree3-lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--types-only", action="store_true",
                        help="check the paper types and axiom lists without closure/replay")
    parser.add_argument("--audit-only", action="store_true",
                        help="run closure audit without full empty-environment replay")
    parser.add_argument("--work", type=Path, required=True,
                        help="workspace used for the Lean builds in the README")
    args = parser.parse_args()
    work = args.work.resolve()
    q23 = work / "clean-q23-1"
    app = work / "degree-three"
    borel = work / "borel"
    checks = runpy.run_path(str(GENERAL / "verify.py"))
    checks["check_example"](q23 / "verified.json")
    record = (app / "verified.json").read_bytes()
    checks["check"](json.loads(record))
    checks["require"](record == (GENERAL / "verified.json").read_bytes(),
                      "build record differs from the publication record")
    base = runpy.run_path(str(BASE / "replay.py"))
    lean, env, version = base["environment"](work, work / "source/lean")
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    math = env["LEAN_PATH"].split(os.pathsep)[1:]
    env["LEAN_PATH"] = os.pathsep.join([
        str(borel / "objects"), str(borel / "oai-objects"),
        str(app / "objects"), str(q23 / "objects"), *math,
    ])
    print(version, flush=True)
    cmd = [lean, "-j1", "-DwarningAsError=true", "-DautoImplicit=false"]
    names = [
        "ramakrishnan_degree3_unconditional",
        "real_rogers_transcendence",
        "numberFieldVolumeDetection",
        "ramakrishnan_degree3",
    ]
    report = checks["run"]([*cmd, "PaperTypes.lean"], HERE, env)
    checks["check_axioms"](report, ["Ramakrishnan." + n for n in names])
    print(report, end="", flush=True)
    report = checks["run"]([*cmd, "CheckOriginal.lean"], HERE, env)
    checks["check_axioms"](report, ["Ramakrishnan.Short.exact_original_" + n for n in ["main", "relations"]])
    print(report, end="", flush=True)
    if not args.types_only:
        replay_args = [*cmd, "--run", "Replay.lean"]
        if args.audit_only:
            replay_args.append("--audit-only")
        subprocess.run(replay_args, cwd=HERE, env=env, check=True)
        subprocess.run([*cmd, "--run", "ReplayShort.lean", "--audit-only"], cwd=HERE, env=env, check=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        sys.exit(f"Lean replay failed with exit status {e.returncode}.")
