#!/usr/bin/env python3
"""Rebuild the project AND its external Lean module closure with empty outputs.
Supply existing Git checkouts and the ProofWidgets JavaScript release assets.
The Git checkouts serve only as object databases for pinned source commits.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packages", type=Path, required=True)
    p.add_argument("--js", type=Path, help="ProofWidgets .lake/build/js")
    p.add_argument("--lean", type=Path, required=True, help="Lean 4.19.0 binary, not an elan shim")
    p.add_argument("--output", type=Path, required=True, help="Must not yet exist")
    p.add_argument("--jobs", type=int, default=3)
    args = p.parse_args()
    src = ROOT/"lean"
    info = json.loads((HERE/"artifacts.json").read_text())
    pkgs = args.packages.resolve()
    lean = args.lean.resolve()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("Release_fix8060" in version, "Use the rebuilt checker with the upstream #8060 fix")
    print("Checker:", version, sha(lean), flush=True)
    require(sha(ROOT/"CODE.sha256") == info["project"]["manifest"], "Wrong source manifest")
    require(subprocess.check_output([lean, "--githash"], text=True).strip() ==
            "6caaee842e9495688c1567e78c0e68dbb96942aa", "Unexpected Lean toolchain")
    out = args.output.resolve()
    out.mkdir()
    # The official launcher and all static assets except the checker are unchanged.
    release = (lean.parent.parent/"lib/lean").resolve().parents[1]
    tc = out/"sdk"
    (tc/"bin").mkdir(parents=True)
    for rel in ["lib","include","share","src"]:
        (tc/rel).symlink_to(release/rel, target_is_directory=True)
    shutil.copy2(lean, tc/"bin/lean")
    shutil.copy2(release/"bin/lake", tc/"bin/lake")
    lean = tc/"bin/lean"
    lake = tc/"bin/lake"
    (out/"tmp").mkdir()
    (out/".lake/packages").mkdir(parents=True)
    env = dict(LEAN_SYSROOT=str(tc),LEAN=str(lean),PATH=os.pathsep.join([str(lean.parent), os.defpath]), HOME=str(out),
               TMPDIR=str(out/"tmp"), MATHLIB_NO_CACHE_ON_UPDATE="1",
               GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_TERMINAL_PROMPT="0", LEAN_NUM_THREADS=str(args.jobs))
    def run(argv, cwd=out):
        subprocess.run(argv, check=True, cwd=cwd, env=env)
    for row in (ROOT/"CODE.sha256").read_text().splitlines():
        h, name = row.split("  ")
        file = ROOT/name
        require(file.parent == src and file.is_file() and sha(file) == h, "Bad source " + name)
        shutil.copyfile(file, out/file.name)
    for pkg in json.loads((out/"lake-manifest.json").read_text())["packages"]:
        name, rev = pkg["name"], pkg["rev"]
        require(info[name]["commit"] == rev, "Unrecognized pin")
        dest = out/".lake/packages"/name
        run(["git", "clone", "-q", "--no-local", "--no-checkout", pkgs/name, dest])
        run(["git", "remote", "set-url", "origin", pkg["url"]], dest)
        run(["git", "checkout", "-q", "--detach", rev], dest)
        run(["git", "diff", "--exit-code", "HEAD", "--"], dest)
    assets = args.js or pkgs/"proofwidgets/.lake/build/js"
    dest = out/".lake/packages/proofwidgets/.lake/build/js"
    dest.mkdir(parents=True)
    for name, digest in info["proofwidgets_javascript_assets"].items():
        require(sha(assets/name) == digest, "Unexpected ProofWidgets asset " + name)
        shutil.copyfile(assets/name, dest/name)
    require(not any(out.rglob("*.olean")), "Found old Lean object")
    print("Source checkouts ready. No Lean objects in the new directory.", flush=True)
    run([lake, "--no-cache", "env", "lean", "--version"])
    run([lake, "--no-cache", "build"])
    for name, entry in info.items():
        if "lean_objects" not in entry:
            continue
        path = out if name == "project" else out/".lake/packages"/name
        count = len(list((path/".lake/build/lib/lean").rglob("*.olean")))
        require(count == entry["lean_objects"], "Unexpected output count for " + name)
        print(name, count, flush=True)
    run([lake, "--no-cache", "env", "lean", "-t0", "-s65536",
         HERE/"Statement26.lean"])
    expected = json.loads((HERE.parent/"fresh/replay.json").read_text())["local_olean_sha256"]
    hashes = {p.stem:sha(p) for p in (out/".lake/build/lib/lean").glob("*.olean")}
    print("Objects identical to the archived run:",sum(hashes.get(m)==v for m,v in expected.items()))
    print("PASS")


if __name__ == "__main__":
    main()
