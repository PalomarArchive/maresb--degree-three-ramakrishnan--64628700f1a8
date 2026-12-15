"""Verify the publication record offline, or compile and replay against a Q23 build."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
Q23 = ROOT / "20261215-q23-lean"
BASE = ROOT / "20261215-q23-integration"
OAI = "d8a83e95f2784780115951f4e26343f0de305676"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
Q23_RECORD = "da61622fa2ea725f06f20dd41315251d9ad04a047238e97aa30c5686c7bd4098"
PINS = {
    "RamakrishnanStatement.lean": "425df8615c54bb825536114b80f0b6a4ecd5f463a99e839681a45fa4e01829b4",
    "RamakrishnanDescent.lean": "cd8c9c4ffc8382e999e93d5fa9c16ef9ec7ec13157bae201c52d54635b15af40",
    "PublicationChecks.lean": "4851179ff35ccc1d3595d2ae0a6a28f60c9f1d41e4509680db516d0de884772a",
}
MODULES = (
    "RamakrishnanStatement", "RamakrishnanWedge", "RamakrishnanAnalytic",
    "RamakrishnanBlocks", "RamakrishnanTranscendence", "RamakrishnanMain",
    "RamakrishnanDescent", "PublicationChecks",
)
ROOTS = {
    "RamakrishnanMain": ["ramakrishnan_degree3", "real_rogers_transcendence",
                         "q23_transcendence", "q23_statement_exact"],
    "RamakrishnanDescent": ["finite_descent", "injectivity_of_number_field_detection"],
    "PublicationChecks": ["sextic_witness"],
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONTROLS = {"rejects_sorry", "rejects_extra_axiom", "isolates_statement", "rejects_weaker_types"}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sources():
    files = sorted((HERE / "lean").glob("*.lean")) + [
        ROOT / "RamakrishnanDescent.lean", ROOT / "PublicationChecks.lean"
    ]
    require({p.stem for p in files} == set(MODULES), "module inventory")
    hashes = {p.name: sha256(p.read_bytes()).hexdigest() for p in files}
    for name, pin in PINS.items():
        require(hashes[name] == pin, "changed specification or check: " + name)
    return hashes


def check_example(record):
    data = record.read_bytes()
    require(sha256(data).hexdigest() == Q23_RECORD, "Q23 receipt digest")
    runpy.run_path(str(Q23 / "verify.py"))["check"](json.loads(data))


def check_axioms(log, names):
    lines = log.splitlines()
    require(len(lines) == len(names), "unexpected compiler output: " + log)
    for name, line in zip(names, lines):
        match = re.fullmatch(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", line)
        require(match and match[1] == name, "axiom report for " + name)
        require({a.strip() for a in match[2].split(",")} == AXIOMS, "unexpected axioms: " + name)


def check(record):
    require(record["project"] == OAI and record["mathlib"] == MATHLIB, "upstream revisions")
    require("version 4.34.1" in record["lean"] and LEAN in record["lean"], "Lean version")
    require(record["q23_sha256"] == Q23_RECORD, "Q23 input")
    require(record["sources"] == sources(), "source hashes")
    require(set(record["outputs"]) == set(MODULES), "module coverage")
    for mod, log in record["outputs"].items():
        check_axioms(log, ["Ramakrishnan." + n for n in ROOTS.get(mod, [])])
    require(sorted(record["leanchecker"].splitlines()) ==
            sorted("replaying " + m for m in MODULES), "replay coverage")
    flags = record["controls"]
    require(isinstance(flags, dict) and set(flags) == CONTROLS
            and all(value is True for value in flags.values()), "incomplete negative controls")


def run(cmd, cwd, env, *, reject=False):
    result = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    expected = 1 if reject else 0
    if result.returncode != expected:
        raise RuntimeError(f"{cmd} returned {result.returncode}\n{result.stdout}")
    return result.stdout


def controls(cmd, dest, env, isolated):
    def probe(name, text, reject=False, scope=env):
        path = dest / (name + ".lean")
        path.write_text(text)
        return run([*cmd, path.name], dest, scope, reject=reject)

    header = "import RamakrishnanStatement\n"
    prop = "Ramakrishnan.RamakrishnanDegree3Statement"
    sorry = probe("BadSorry", header + f"example : {prop} := by sorry\n", True)
    require("error: declaration uses `sorry`" in sorry, sorry)
    bad = probe("BadImport", "import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem\n",
                True, isolated)
    require("error: unknown module prefix 'OAI'" in bad, bad)
    axiom = probe("BadAxiom", header + f"axiom fake : {prop}\n#print axioms fake\n")
    require(re.search(r"'fake' depends on axioms: \[[^]]*\bfake\b", axiom), axiom)
    try:
        check_axioms(axiom, ["fake"])
    except ValueError as exc:
        require(str(exc) == "unexpected axioms: fake", str(exc))
    else:
        raise ValueError("accepted an extra axiom")

    # Preserve the names and standard axiom lists. Test the same four type ascriptions
    # as the positive build, changing only the declarations under test.
    checks = (ROOT / "PublicationChecks.lean").read_text().split("section Descent")[0]
    checks = checks.replace("import RamakrishnanDescent", header)
    names = ROOTS["RamakrishnanMain"]
    weak = "".join(f"theorem {name} : (3/2 : ℝ) < 2 := by norm_num\n#print axioms {name}\n"
                   for name in names)
    code = checks.replace("namespace Ramakrishnan\n", "namespace Ramakrishnan\n" + weak)
    log = probe("Weaker", code + "end Ramakrishnan\n", True)
    check_axioms(log.split("Weaker.lean:")[0], ["Ramakrishnan." + n for n in names])
    errors = re.findall(r"error: Type mismatch\s+(\w+)\s+has type\s+3 / 2 < 2\s+"
                        r"but is expected to have type\s+(\w+)", log)
    expected = re.findall(r"^example : (\w+) := (\w+)$", checks, re.MULTILINE)
    require([n for n, _ in errors] == names and errors == [(n, t) for t, n in expected]
            and log.count("error:") == len(names), log)
    return dict.fromkeys(CONTROLS, True)


def build(work, dest):
    pins = sources()
    check_example(work / "clean-q23-1/verified.json")
    base = runpy.run_path(str(BASE / "replay.py"))
    require(base["git"](work / "source", "rev-parse", "HEAD") == OAI, "openai/math HEAD")
    lean, env, version = base["environment"](work, work / "source/lean")
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    math = env["LEAN_PATH"].split(os.pathsep)[1:]
    isolated = {**env, "LEAN_PATH": os.pathsep.join(math)}
    obj = dest / "objects"
    obj.mkdir()
    prior = work / "clean-q23-1/objects"
    env["LEAN_PATH"] = os.pathsep.join([str(obj), str(prior), *math])
    cmd = [lean, "-j1", "-DautoImplicit=false", "-DwarningAsError=true"]
    logs = {}
    for mod in MODULES:
        cwd = ROOT if mod in MODULES[-2:] else HERE / "lean"
        scope = isolated if mod == "RamakrishnanStatement" else env
        logs[mod] = run([*cmd, "-o", obj / (mod + ".olean"), mod + ".lean"], cwd, scope)
        print("Compiled", mod, flush=True)
    replay = run([lean.parent / "leanchecker", "-v", *MODULES], dest, env)
    print(replay, flush=True)
    record = dict(project=OAI, mathlib=MATHLIB, lean=version, q23_sha256=Q23_RECORD,
                  sources=pins, outputs=logs, leanchecker=replay.strip(),
                  controls=controls(cmd, dest, env, isolated))
    check(record)
    (dest / "verified.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    print("Checked theorem types, axiom reports, replay and negative controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--workspace", type=Path, help="prepared workspace with clean-q23-1")
    parser.add_argument("--dest", type=Path, help="new directory, defaults to a unique temporary path")
    args = parser.parse_args()
    if args.build:
        if not args.workspace:
            parser.error("--build requires --workspace")
        if args.dest is None:
            dest = Path(tempfile.mkdtemp(prefix="degree-three-"))
        else:
            args.dest.mkdir(parents=True, exist_ok=False)
            dest = args.dest.resolve()
        print("Output directory", dest, flush=True)
        build(args.workspace.resolve(), dest)
    else:
        if args.dest or args.workspace:
            parser.error("--workspace and --dest require --build")
        check_example(Q23 / "verified.json")
        check(json.loads((HERE / "verified.json").read_text()))
        print("Checked archived sources and recorded results offline. Lean was not run.")


if __name__ == "__main__":
    main()
