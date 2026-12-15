"""Reproduce the external Lean build and check the recorded Q23 receipt.

Python 3.10+ and git. See README for the pinned directory layout. Nothing is
downloaded by this script. The default action checks the archived receipt.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PROJECT = "d8a83e95f2784780115951f4e26343f0de305676"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
ARCHIVE = "47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4"
PREFIX = "OAI.NumberTheory.Transcendence."
ROOT = PREFIX + "Proofs.PeriodComparison"
GEOMETRY = PREFIX + "Proofs.GeometricPeriodFields"
MATCH = PREFIX + "MumfordTate.Realization.ArchMatch"
GRAPH = "05d9088ca84c4ec31b329cc0316d68bd18103912043d56eb4a6bee6b620dab00"
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([^\s/]+)", re.M
)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def git(path, *args):
    return subprocess.check_output(["git", *args], cwd=path, text=True).strip()


def module(base, name, ext):
    return base.joinpath(*name.split(".")).with_suffix(ext)


FOCUS = PREFIX + "Deep.Absolute.PPOmegaAction"
VIEW = PREFIX + "Deep.Absolute.PPProjective"
FROB = PREFIX + "Deep.Frob.RelayEval"
REFLECT = PREFIX + "Deep.Relative.Reflect"
ADAPTED = {
    FOCUS: "80b327d63dec19465f6e10faa061cfc4a129ed6395b344424f5b1fefe6f61acd",
    VIEW: "88d994bf00e7674ceea1803fa298ca3f535065c9dec7883bfbb9ec83be8c6379",
    FROB: "83d68843547c15fb5a68c382b28eea32929025764b3163f0f0c49a28b5c4f53a",
    REFLECT: "4d68ca789f20e7ffa278dc65eb9540037e27efae94cacadd56de61f46cf5f7c7",
}


def adapt(n, source):
    """All local changes, retaining the statements used downstream."""
    if n == FOCUS:
        lines = source.splitlines(keepends=True)
        return "".join(line for i, line in enumerate(lines, 1)
                       if not (68 <= i <= 82 or 86 <= i <= 97))
    if n == VIEW:
        helper = """def generalView {I : Type*} [Category* I] {S : LogSch} (F : I ⥤ LogFam S) (L : J ⥤ I) :
    (coeffs (L ⋙ F)).hcell Y i ≃+
      Piece.H L Y i (DiffSpace.derived.eval (spaces F)) :=
  Piece.view L Y i (coeffs F)

set_option maxHeartbeats 1200000 in
lemma generalView_over {I K : Type*} [Category* I] [Category* K] {S : LogSch}
    (F : I ⥤ LogFam S) (G : K ⥤ LogFam S) (L : J ⥤ I) (B : I ⥤ K) (f : B ⋙ G ⟶ F) (x) :
    generalView Y i G (L ⋙ B)
      ((DMap.ofHom (Functor.whiskerLeft L f)).coeffArrow.hcell Y i x) =
    Piece.map L Y i (Q := B.op ⋙ DR G) (DMap.ofHom f).dr (generalView Y i F L x) :=
  Piece.view_over L Y i B (Q := coeffs G) (DMap.ofHom f).coeffArrow x

set_option maxHeartbeats 1200000 in
lemma generalView_pin {I : Type*} [Category* I] {S : LogSch} (F : I ⥤ LogFam S)
    (L : J ⥤ I) (x : ((Y.map L).coh (DR F)).H i) :
    generalView Y i F L (Piece.pin L Y i (DR F) x) = Piece.pin L Y i (DR F) x :=
  Piece.view_hpre L Y i (coeffs F) x

"""
        source = source.replace("def openView", helper + "def openView")
        source = source.replace("  Piece.view Z Y i (coeffs (ofSFT (Sp (Qpbar p))))",
                                "  generalView Y i (ofSFT (Sp (Qpbar p))) Z")
        return source.replace("  view_over X Y i (openF p) (Q := coeffs (ofSFT _))\n"
                              "    (DMap.ofHom (SnPair.logJNat _)).coeffArrow x",
                              "  generalView_over Y i (snF p) (ofSFT (Sp (Qpbar p))) X "
                              "(openF p) (SnPair.logJNat _) x")
    require(n in [FROB, REFLECT], "unexpected module")
    L, Y = ("X", "A") if n == FROB else ("Z", "Y")
    return source.replace(f"Piece.view_hpre {L} {Y} i (LogFam.coeffs (LogFam.ofSFT (Sp (Qpbar p)))) x",
                          f"generalView_pin {Y} i (LogFam.ofSFT (Sp (Qpbar p))) {L} x")


def select_declarations(root, work, create):
    for n, sha in ADAPTED.items():
        raw = adapt(n, module(root, n, ".lean").read_text()).encode()
        dest = module(work / "slice", n, ".lean")
        require(hashlib.sha256(raw).hexdigest() == sha, "unexpected adaptation " + n)
        if create:
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as f:
                f.write(raw)
        require(dest.read_bytes() == raw, "local adaptation mismatch " + n)
    print("Local changes match the four reproducible adaptations.")


MIT_REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MIT_LIST = "043bddcc007d803229a1ff87d1aaeea73c88d005149562422461f9a49f22b688"


def compare_report(work, root, graph):
    listing = work / "mit-modules.txt"
    require(digest(listing) == MIT_LIST, "MIT module list")
    names = set(listing.read_text().split())
    subset, todo = set(), [GEOMETRY, MATCH]
    while todo:
        n = todo.pop()
        if n in graph and n not in subset:
            subset.add(n)
            todo.extend(graph[n])
    require(len(subset) == 3064 and subset <= names, "missing modules in independent build list")
    previous = {line.split("\t")[1]: line.split()[2] for line in
                git(root, "ls-tree", "-r", MIT_REV, "--", "OAI").splitlines()}
    for n in list(subset) + [PREFIX + "CurvePeriods.ApproximationAndSubspace"]:
        p = module(root, n, ".lean")
        buf = p.read_bytes()
        oid = hashlib.sha1(f"blob {len(buf)}\0".encode() + buf).hexdigest()
        require(previous[str(p.relative_to(root))] == oid, "different MIT input " + n)
    print("The 3064 original modules for the shorter proof agree with the independent build.")


def dependencies(root):
    """Import syntax of this revision only. Fail if the graph fingerprint changes."""
    require(git(root, "rev-parse", "HEAD") == PROJECT, "openai/math revision")
    tree = {}
    for line in git(root, "ls-tree", "-r", "HEAD", "--", "OAI").splitlines():
        meta, name = line.split("\t")
        tree[name] = meta.split()[2]
    graph, external, todo = {}, set(), [ROOT, MATCH]
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        if not name.startswith("OAI."):
            external.add(name)
            continue
        path = module(root, name, ".lean")
        buf = path.read_bytes()
        oid = hashlib.sha1(f"blob {len(buf)}\0".encode() + buf).hexdigest()
        require(oid == tree[str(path.relative_to(root))], f"changed source {name}")
        graph[name] = set(IMPORT.findall(buf.decode()))
        todo.extend(graph[name])
    h = hashlib.sha256()
    for name in sorted(graph):
        oid = tree[str(module(root, name, ".lean").relative_to(root))]
        h.update(f"{oid}  {name}\n".encode())
    require(h.hexdigest() == GRAPH and len(graph) == 4594, "import closure")
    require({n.split(".")[0] for n in external} == {"Mathlib", "Lean"}, "packages")
    inputs = sorted(n for n in external if n.startswith("Mathlib."))
    require(len(inputs) == 1189, "Mathlib imports")
    print(f"{len(graph)} source blobs matched HEAD, SHA-256 of sorted list {GRAPH}")
    return graph, inputs


def environment(work, root):
    math = work / "mathlib"
    require(git(math, "rev-parse", "HEAD") == MATHLIB, "mathlib revision")
    pins = {p["name"]: p["rev"] for p in json.loads(
        git(root, "show", "HEAD:lean/lake-manifest.json"))["packages"]}
    require(pins["mathlib"] == MATHLIB, "Mathlib pin")
    paths = [work / "selected"]
    packages = json.loads(git(math, "show", "HEAD:lake-manifest.json"))["packages"]
    require(len(packages) == 8, "mathlib dependencies")
    for p in packages:
        name = p["name"]
        checkout = math / ".lake/packages" / name
        require(p["rev"] == pins[name] == git(checkout, "rev-parse", "HEAD"), name)
        paths.append(checkout / ".lake/build/lib/lean")
    paths.extend([math / ".lake/build/lib/lean", work / "lean/lib/lean"])
    lean = work / "lean/bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("version 4.34.1" in version and LEAN in version, version)
    archive = work / "lean.tar.zst"
    if archive.is_file():
        require(digest(archive) == ARCHIVE, "Lean archive checksum")
    return lean, dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
                      LEAN_NUM_THREADS="1"), version


def build(work, root, graph, jobs, lean, env):
    """Clean build. The import graph priorities only affect scheduling."""
    out, logs = work / "selected", work / "receipts"
    out.mkdir()
    logs.mkdir()
    pred = {n: v.intersection(graph) for n, v in graph.items()}
    succ = {n: set() for n in graph}
    for n, edges in pred.items():
        for dep in edges:
            succ[dep].add(n)
    height = {ROOT: 0, MATCH: 0}

    def score(n):
        if n not in height:
            size = module(root, n, ".lean").stat().st_size
            height[n] = max(score(k) for k in succ[n]) + 1 + min(5, size/7500)
        return height[n]

    def compile_one(n):
        obj = module(out, n, ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "-DautoImplicit=false", "-j1", "-o", obj,
               module(Path("."), n, ".lean")]
        with (logs / (n+".txt")).open("wb") as f:
            cwd = work / "slice" if n in ADAPTED else root
            if n in ADAPTED:
                cmd.insert(1, "-DElab.async=false")
            r = subprocess.run(cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
        (logs / (n+".json")).write_text(json.dumps(dict(module=n, returncode=r.returncode)))
        r.check_returncode()

    ready = [(-score(n), n) for n in pred if not pred[n]]
    heapq.heapify(ready)
    busy, count = {}, 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or busy:
            require(shutil.disk_usage(work).free > 15 * 2**30, "disk reserve")
            while ready and len(busy) < jobs:
                _, n = heapq.heappop(ready)
                busy[pool.submit(compile_one, n)] = n
            finished, _ = wait(busy, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                n = busy.pop(future)
                count += 1
                if count % 100 == 0:
                    print(count, "compiled", flush=True)
                for k in succ[n]:
                    pred[k].remove(n)
                    if not pred[k]:
                        heapq.heappush(ready, (-score(k), k))
    require(count == len(graph), "unbuilt modules")


def validate(receipt):
    require(receipt["project"] == PROJECT and receipt["mathlib"] == MATHLIB, "pins")
    require(LEAN in receipt["lean"] and receipt["archive_sha256"] == ARCHIVE, "compiler")
    require(receipt["graph_sha256"] == GRAPH and receipt["compiled"] == 4594, "closure")
    require(receipt["adaptations"] == ADAPTED, "local changes")
    require(receipt["probe_sha256"] == digest(HERE / "Probe.lean"), "probe changed")
    result = receipt["output"]
    targets = re.findall(r"^#print axioms (\S+)$", (HERE / "Probe.lean").read_text(), re.M)
    require(len(targets) == 21 and targets[0] == PREFIX + "MumfordTate.G.ComparisonTheorem.assembled",
            "expected probe roots")
    actual = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result)
    require([name for name, _ in actual] == targets, "missing or extra axiom listings")
    for name, axioms in actual:
        used = {s.strip() for s in axioms.split(",") if s.strip()}
        require(used <= EXPECTED, f"extra axioms in {name}: {used - EXPECTED}")
    require({s.strip() for s in actual[0][1].split(",")} == EXPECTED, "root axioms")
    print("Twenty-one declarations checked against the three permitted axioms.")


def inspect(work, graph, lean, env, version):
    for name in graph:
        info = json.loads((work / "receipts" / (name+".json")).read_text())
        require(info["module"] == name and info["returncode"] == 0, name)
        require(module(work / "selected", name, ".olean").is_file(), name)
    probe = HERE / "Probe.lean"
    out = subprocess.run([lean, "-j2", probe], cwd=work, env=env, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(out.stdout, flush=True)
    out.check_returncode()
    receipt = dict(project=PROJECT, mathlib=MATHLIB, lean=version, archive_sha256=ARCHIVE,
                   graph_sha256=GRAPH, adaptations=ADAPTED, compiled=len(graph), probe_sha256=digest(probe),
                   output=out.stdout)
    validate(receipt)
    (work / "receipt.json").write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="directory with source, lean and mathlib")
    parser.add_argument("--action", choices=["inputs", "build", "inspect", "report"], default="inspect")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.work is None:
        require(args.action == "inspect", "supply --work for source actions")
        validate(json.loads((HERE / "receipt.json").read_text()))
        return
    work = args.work.resolve()
    root = work / "source/lean"
    graph, inputs = dependencies(root)
    if args.action == "report":
        compare_report(work, root, graph)
        return
    if args.action == "inputs":
        (work / "mathinputs").write_text("\n".join(inputs) + "\n")
        return
    select_declarations(root, work, args.action == "build")
    lean, env, version = environment(work, root)
    if args.action == "build":
        require(0 < args.jobs, "jobs must be positive")
        build(work, root, graph, args.jobs, lean, env)
    inspect(work, graph, lean, env, version)


if __name__ == "__main__":
    main()
