"""Check the Q23 receipt offline or compile and replay into an unused directory."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "20261215-q23-integration"
OAI = "d8a83e95f2784780115951f4e26343f0de305676"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = ["Q23" + s for s in (
    "Statement Imports Transport Paths Rows Rogers Blocks Pullback Obstruction "
    "Real Field Root Ray Bounds Volume Theorem Main"
).split()]
AXIOM_LISTS = {
    "Q23Obstruction": ["Q23.not_rational"],
    "Q23Root": ["Q23Field.reduce"],
    "Q23Theorem": ["Q23.irrational_level"],
    "Q23Main": ["Q23.isolated", "Q23.irrational_level", "Q23.exists_irrational", "Q23.main"],
}
ADDITIONAL_MATH = ["Mathlib.Algebra.Polynomial.Eval.Irreducible",
                   "Mathlib.FieldTheory.Finite.Extension"]


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sources():
    files = sorted(HERE.glob("Q23*.lean"))
    require({f.stem for f in files} == set(NAMES), "unexpected source list")
    return {f.name: sha256(f.read_bytes()).hexdigest() for f in files}


def check_output(name, log):
    require(not any(t in log for t in ("error:", "error(", "warning:", "sorry", "?m.")),
            "diagnostic in " + name)
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    require([key for key, _ in entries] == AXIOM_LISTS.get(name, []), name + " axiom roots")
    for decl, axioms in entries:
        require({a.strip() for a in axioms.split(",")} == EXPECTED, decl + " axioms")


def check(receipt):
    require(receipt["project"] == OAI and receipt["mathlib"] == MATHLIB, "version pins")
    require("4.34.1" in receipt["lean"] and LEAN in receipt["lean"], "compiler")
    require(receipt["sources"] == sources(), "source hash mismatch")
    require(len(receipt["additional_oai"]) == 31, "extension size")
    require(receipt["prior"] == 4594 and len(receipt["prior_adaptations"]) == 4, "base")
    require(set(receipt["outputs"]) == set(NAMES), "compilation coverage")
    for name in NAMES:
        check_output(name, receipt["outputs"][name])
    replay = sorted(receipt["leanchecker"].splitlines())
    require(replay == sorted("replaying " + m for m in NAMES), "kernel replay coverage")
    require("def Q23Statement : Prop" in receipt["outputs"]["Q23Main"], "missing statement")
    print("Validated the source hashes, recorded axiom reports and replay list for 17 modules.")


def run(cmd, cwd, env):
    r = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if r.returncode:
        print(r.stdout, file=sys.stderr)
        r.check_returncode()
    return r.stdout


def build(w, dest, audit, jobs):
    # The earlier replay module checks the underlying git pins, local adaptations,
    # Lean compiler, Mathlib and its packages. Only use a trusted audit directory.
    sys.path.insert(0, str(audit))
    import replay as p

    require(p.PROJECT == OAI and p.MATHLIB == MATHLIB and p.LEAN == LEAN, "prior pins")
    require(jobs > 0, "positive job count")
    dest.mkdir(parents=True, exist_ok=False)
    base = json.loads((w / "receipt.json").read_text())
    p.validate(base)
    src, math = w / "source/lean", w / "mathlib"
    g, _ = p.dependencies(src)
    p.select_declarations(src, w, False)
    lean, env, version = p.environment(w, src)
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    env["LEAN_NUM_THREADS"] = "1"
    for name in g:
        require(p.module(w / "selected", name, ".olean").is_file(), "base " + name)
    obj = dest / "objects"
    # Preserve the single OAI search root. No compiled Q23 files are reused.
    subprocess.run(["cp", "-al", w / "selected", obj], check=True)
    env["LEAN_PATH"] = os.pathsep.join([str(obj)] + env["LEAN_PATH"].split(os.pathsep)[1:])
    for name in ADDITIONAL_MATH:
        file = p.module(math, name, ".lean")
        require(file.read_text() == subprocess.check_output(
            ["git", "show", "HEAD:" + str(file.relative_to(math))], cwd=math, text=True), name)
        out = p.module(math / ".lake/build/lib/lean", name, ".olean")
        if not out.exists():
            out.parent.mkdir(parents=True, exist_ok=True)
            run([lean, "-j2", "-o", out, file.relative_to(math)], math, env)
    ext = {}
    pending = list(p.IMPORT.findall((HERE / "Q23Imports.lean").read_text()))
    while pending:
        n = pending.pop()
        if n.startswith("Mathlib."):
            require(p.module(math / ".lake/build/lib/lean", n, ".olean").is_file(), n)
        if not n.startswith("OAI.") or n in g or n in ext:
            continue
        file = p.module(src, n, ".lean")
        expected = subprocess.check_output(
            ["git", "show", "HEAD:lean/" + str(file.relative_to(src))], cwd=src)
        require(file.read_bytes() == expected, n)
        ext[n] = set(p.IMPORT.findall(expected.decode()))
        pending.extend(ext[n])
    require(len(ext) == 31, "31 additional modules")
    require(not any(p.module(obj, n, ".olean").exists() for n in list(ext)+NAMES),
            "unexpected preexisting object")

    def external(n):
        out = p.module(obj, n, ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        run([lean, "-j1", "-DautoImplicit=false", "-o", out, p.module(Path("."), n, ".lean")],
            src, env)
        print(n, "built", flush=True)

    def schedule(graph, compile_one):
        left = set(graph)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while left:
                ready = sorted(n for n in left if not left.intersection(graph[n]))
                require(ready, "cycle")
                list(pool.map(compile_one, ready))
                left -= set(ready)

    schedule(ext, external)
    print("All 31 extra pinned modules built.", flush=True)
    graph = {n: set(p.IMPORT.findall((HERE / (n+".lean")).read_text())) for n in NAMES}
    outputs = {}
    isolated = {**env, "LEAN_PATH": os.pathsep.join(env["LEAN_PATH"].split(os.pathsep)[1:])}
    require(all(n.startswith("Mathlib.") for n in graph["Q23Statement"]), "non-Mathlib statement")

    def local(n):
        cmd = [lean, "-j2", "-DautoImplicit=false", "-DwarningAsError=true",
               "-o", obj / (n+".olean"), n+".lean"]
        log = run(cmd, HERE, isolated if n == "Q23Statement" else env)
        check_output(n, log)
        outputs[n] = log
        print(n, "compiled", log, flush=True)

    schedule(graph, local)
    print("Replaying each local module from its imports.", flush=True)
    kernel = run([lean.parent / "leanchecker", "-v", *NAMES], dest, env)
    print(kernel, flush=True)
    receipt = dict(project=OAI, mathlib=MATHLIB, lean=version, prior=len(g),
                   prior_adaptations=base["adaptations"], additional_oai=sorted(ext),
                   sources=sources(), outputs=outputs, leanchecker=kernel)
    check(receipt)
    (dest / "verified.json").write_text(json.dumps(receipt, indent=2, sort_keys=True,
                                                   ensure_ascii=False) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="directory with the earlier base build")
    parser.add_argument("--out", type=Path, help="new directory on the same filesystem")
    parser.add_argument("--audit", type=Path, default=BASE, help="folder with earlier replay.py")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.work is None and args.out is None:
        check(json.loads((HERE / "verified.json").read_text()))
        print("Offline inspection only. Supply --work and --out to compile.")
    else:
        require(args.work and args.out, "supply both --work and --out")
        build(args.work.resolve(), args.out.resolve(), args.audit.resolve(), args.jobs)


if __name__ == "__main__":
    main()
