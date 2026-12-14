#!/usr/bin/env python3
"""Re-export the fixed project on 4.19 + #8060, check the export on 4.36."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

here = Path(__file__).resolve().parent
package = here.parents[1]


def ensure(flag, message):
    if not flag:
        raise SystemExit(str(message))


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ["lean", "leanc", "modern", "packages", "obj", "output"]:
        p.add_argument("--" + arg, type=Path, required=True)
    p.add_argument("--exact", action="store_true", help="require recorded object and export hashes")
    args = p.parse_args()
    lean, leanc, modern, packages, obj, out = [
        getattr(args, k).resolve() for k in ("lean", "leanc", "modern", "packages", "obj", "output")]
    out.mkdir(parents=True, exist_ok=False)
    name = "phase26"
    spec = json.loads((here/(name+".checks.json")).read_text())
    core = package/"CODE.sha256"
    ensure(digest(core) == "83494df9dbe0fab953611325134eb40f83e8868753c2685532617c3892292077", "different Lean revision")
    for line in core.read_text().splitlines():
        h, path = line.split("  ", 1)
        ensure(digest(package/path) == h, path)
    libraries = []
    for pin in json.loads((package/"lean/lake-manifest.json").read_text())["packages"]:
        loc = packages/pin["name"]
        git = ["git", "-C", str(loc)]
        ensure(subprocess.check_output(git+["rev-parse", "HEAD"]).decode().strip() == pin["rev"], loc)
        subprocess.run(git+["diff", "--quiet", "HEAD", "--"], check=True)
        lib = loc/".lake/build/lib/lean"
        libraries.append(lib)
    for line in (package/"reviews/fresh/OBJECTS.sha256").read_text().splitlines():
        h, key = line.split("  ", 1)
        ensure((obj/key).is_file(), key)
        if args.exact:
            ensure(digest(obj/key) == h, key)
    env = dict(os.environ)
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN"):
        env.pop(k, None)
    env.update(LEAN_NUM_THREADS="1")
    clean = dict(env)
    env.update(LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=str(out),
               PATH=str(lean.parent)+os.pathsep+env["PATH"])
    for mod in ("Export", "All"):
        shutil.copyfile(here/"export"/(mod+".lean"), out/(mod+".lean"))
        subprocess.run([lean, "-j1", "-t0", "-s65536", "-c", mod+".c", "-o",
                        mod+".olean", mod+".lean"], check=True, cwd=out, env=env)
    linker = dict(clean, PATH=str(leanc.parent)+os.pathsep+clean["PATH"])
    subprocess.run([leanc, "-O3", "-o", "dumpmath", "All.c", "Export.c"],
                   cwd=out, env=linker, check=True)
    export = out/spec["export"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj]+libraries))
    with export.open("wb") as f:
        subprocess.run([out/"dumpmath", "Furedi", core], cwd=out, env=env,
                       stdout=f, check=True)
    h = digest(export)
    print("export", h, "reference match", h == spec["sha256"], flush=True)
    if args.exact:
        ensure(h == spec["sha256"], "different export")
    config = here/(name+".config")
    setup = json.loads(config.read_text())
    ensure(setup["unpermitted_axiom_hard_error"] and set(setup["permitted_axioms"]) ==
           {"propext", "Classical.choice", "Quot.sound"}, "axiom policy")
    ensure(setup["export_file_path"] == export.name and not setup["use_stdin"], "input")
    shutil.copyfile(config, out/config.name)
    env2 = dict(clean, LEAN_SYSROOT=str(modern), PATH=str(modern/"bin")+os.pathsep+clean["PATH"])
    for tool in spec["checks"]:
        ensure(tool in ("nanoda_bin","leanchecker","leanchecker-paranoid"), "unexpected external checker")
        cmd = modern/"bin"/tool
        trial = spec["checks"][tool]
        with (out/trial["log"]).open("wb") as f:
            subprocess.run([cmd]+trial["arguments"], cwd=out, env=env2,
                           stdout=f, stderr=subprocess.STDOUT, check=True)
        result = (out/trial["log"]).read_text()
        if tool == "nanoda_bin":
            ensure(re.search(r"Checked [1-9]\d* declarations with no errors", result), result[-400:])
            for item in spec["entries"]:
                ensure(item in result, item)
        else:
            ensure("kernel accepts the solution" in result, result[-400:])
        print(tool, digest(cmd), result.strip().splitlines()[-1], flush=True)


if __name__ == "__main__":
    main()
