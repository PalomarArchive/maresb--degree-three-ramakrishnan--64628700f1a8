#!/usr/bin/env python3
"""Build the upstream modules and the modules of this repository for Borel's theorem."""

import argparse
from collections import deque
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE / "20261215-q23-integration"
GENERAL = HERE / "20261215-ramakrishnan-degree3-lean"

BOREL_OAI_ROOTS = [
    "OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelBound",
    "OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableKunneth",
    "OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionComplete",
    "OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsResult",
    "OAI.NumberTheory.Transcendence.Geo.Smooth.PD",
    "OAI.NumberTheory.Transcendence.MixedTate.MT.Change",
    "OAI.NumberTheory.Transcendence.MixedTate.MT.Symphony",
    "OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Sampling",
    "OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Atlas",
    "OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Independence",
    "OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Span",
    "OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Tangent",
    "OAI.NumberTheory.Transcendence.Curves.Paths.Cuts",
]

BOREL_APP_MODULES = [
    ("RamakrishnanUnconditionalStatement", HERE / "RamakrishnanUnconditionalStatement.lean", True),
    ("BorelInterface", HERE / "BorelInterface.lean", False),
    ("BorelUpstream", HERE / "BorelUpstream.lean", False),
    ("BorelPinch", HERE / "BorelPinch.lean", False),
    ("BorelSpan", HERE / "BorelSpan.lean", False),
    ("BorelPreBlochSymm", HERE / "BorelPreBlochSymm.lean", False),
    ("BorelMotivicHedge", HERE / "BorelMotivicHedge.lean", False),
    ("BorelGTZCocycle", HERE / "BorelGTZCocycle.lean", False),
    ("BorelGL2Surj", HERE / "BorelGL2Surj.lean", False),
    ("RamakrishnanBorel", HERE / "RamakrishnanBorel.lean", False),
    ("RegulatorVolume", HERE / "RegulatorVolume.lean", False),
    ("ShortStatements", HERE / "ShortStatements.lean", False),
]

IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(OAI\.[A-Za-z0-9_.]+)",
    re.M,
)


def parse_oai_imports(src_root: Path, mod: str) -> list[str]:
    src = src_root.joinpath(*mod.split(".")).with_suffix(".lean")
    text = src.read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--.*", "", text)
    return list(dict.fromkeys(IMPORT_RE.findall(text)))


def build_oai_graph(src_root: Path, roots: list[str]) -> tuple[dict[str, set[str]], list[str]]:
    deps: dict[str, set[str]] = {}
    visited: set[str] = set()
    order: list[str] = []

    def dfs(mod: str) -> None:
        if mod in visited:
            return
        visited.add(mod)
        imps = parse_oai_imports(src_root, mod)
        deps[mod] = set(imps)
        for imp in imps:
            dfs(imp)
        order.append(mod)

    for r in roots:
        dfs(r)
    return deps, order


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str]) -> str:
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {' '.join(cmd)}\n{p.stdout}")
    return p.stdout


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True,
                        help="workspace prepared as in README.md, with source, clean-q23-1 and degree-three")
    parser.add_argument("--dest", type=Path, help="output directory (default: <work>/borel)")
    parser.add_argument("--workers", type=int, default=1, help="max parallel lean workers (default 1)")
    parser.add_argument("--memory-mb", type=int, default=18432, help="Lean -M limit in MiB")
    args = parser.parse_args()

    work = args.work.resolve()
    dest = (args.dest or (work / "borel")).resolve()
    oai_obj = dest / "oai-objects"
    app_obj = dest / "objects"
    oai_obj.mkdir(parents=True, exist_ok=True)
    app_obj.mkdir(parents=True, exist_ok=True)

    base = runpy.run_path(str(BASE / "replay.py"))
    src_root = work / "source" / "lean"
    lean, env, version = base["environment"](work, src_root)
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    math = env["LEAN_PATH"].split(os.pathsep)[1:]
    q23_obj = work / "clean-q23-1" / "objects"
    app_prior = work / "degree-three" / "objects"

    isolated_env = {**env, "LEAN_PATH": os.pathsep.join([str(app_prior), *math])}
    full_env = {**env, "LEAN_PATH": os.pathsep.join([str(app_obj), str(oai_obj), str(app_prior), str(q23_obj), *math])}

    # Lean looks for every OAI module in the first search path entry with an OAI folder.
    # Start from the complete tree of the example build and add the missing modules to it.
    if not (oai_obj / "OAI").is_dir():
        partial = oai_obj / "OAI.partial"
        shutil.rmtree(partial, ignore_errors=True)
        shutil.copytree(q23_obj / "OAI", partial, copy_function=os.link)
        partial.rename(oai_obj / "OAI")

    # 1. Build missing upstream OAI modules needed by BorelUpstream / BorelSpan / BorelGTZCocycle
    deps, topo_all = build_oai_graph(src_root, BOREL_OAI_ROOTS)

    def has_olean(mod: str) -> bool:
        rel = Path(*mod.split(".")).with_suffix(".olean")
        return (oai_obj / rel).is_file()

    # The example build compares its own modules with the pinned commit. Compare all modules here.
    base["require"](base["git"](src_root, "rev-parse", "HEAD") == base["PROJECT"], "openai/math revision")
    blobs = {}
    for line in base["git"](src_root, "ls-tree", "-r", "HEAD", "--", "OAI").splitlines():
        meta, name = line.split("\t")
        blobs[name] = meta.split()[2]
    for m in topo_all:
        path = Path(*m.split(".")).with_suffix(".lean")
        data = (src_root / path).read_bytes()
        oid = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        base["require"](blobs.get(path.as_posix()) == oid, f"changed source {m}")

    missing = [m for m in topo_all if not has_olean(m)]
    missing_set = set(missing)
    print(f"{version}\nUpstream OAI closure: {len(topo_all)} modules ({len(missing)} to compile)", flush=True)

    if missing:
        rem = {m: deps[m] & missing_set for m in missing}
        rev: dict[str, set[str]] = {m: set() for m in missing}
        for m, ds in rem.items():
            for d in ds:
                rev[d].add(m)
        ready = deque(m for m in missing if not rem[m])
        done = 0

        def compile_oai(mod: str) -> float:
            t0 = time.monotonic()
            src = src_root.joinpath(*mod.split(".")).with_suffix(".lean")
            out = oai_obj.joinpath(*mod.split(".")).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            cmd = [str(lean), "-j1", "-M", str(args.memory_mb), "-DautoImplicit=false", "-R", str(src_root), "-o", str(out), str(src)]
            run_cmd(cmd, src_root, full_env)
            return time.monotonic() - t0

        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.workers)) as ex:
            in_flight: dict[concurrent.futures.Future, str] = {}
            while ready or in_flight:
                while ready and len(in_flight) < max(1, args.workers):
                    m = ready.popleft()
                    in_flight[ex.submit(compile_oai, m)] = m
                done_futs, _ = concurrent.futures.wait(in_flight, return_when=concurrent.futures.FIRST_COMPLETED)
                for fut in done_futs:
                    m = in_flight.pop(fut)
                    dt = fut.result()
                    done += 1
                    print(f"[{done}/{len(missing)}] Compiled {m} ({dt:.1f}s)", flush=True)
                    for nxt in rev[m]:
                        rem[nxt].discard(m)
                        if not rem[nxt]:
                            ready.append(nxt)

    # 2. Build Borel + unconditional application modules
    lean_cmd = [str(lean), "-j1", "-M", str(args.memory_mb), "-DwarningAsError=true", "-DautoImplicit=false"]
    outputs: dict[str, str] = {}
    for mod, src_path, is_isolated in BOREL_APP_MODULES:
        out_olean = app_obj / f"{mod}.olean"
        scope = isolated_env if is_isolated else full_env
        t0 = time.monotonic()
        out = run_cmd([*lean_cmd, "-o", str(out_olean), src_path.name], src_path.parent, scope)
        outputs[mod] = out
        print(f"Compiled {mod} ({time.monotonic() - t0:.1f}s)", flush=True)

    # 3. Kernel-check all newly built application modules
    mod_names = [m for m, _, _ in BOREL_APP_MODULES]
    replay_out = run_cmd([str(lean.parent / "leanchecker"), "-v", *mod_names], dest, full_env)
    print(replay_out, end="", flush=True)

    receipt = {
        "lean": version,
        "modules": mod_names,
        "outputs": outputs,
        "leanchecker": replay_out.strip(),
    }
    (dest / "borel-verified.json").write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print("Modules for Borel's theorem built and checked.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
