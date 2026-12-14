"""Check the correspondence of source, build records, and the literal statement audit."""
import argparse
from pathlib import Path
from hashlib import sha256
import re
import json

ROOT = Path(__file__).resolve().parents[1]
FRESH = ROOT / "reviews/fresh"
PIN = "83494df9dbe0fab953611325134eb40f83e8868753c2685532617c3892292077"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL: " + str(msg))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def ledger(path):
    entries = {}
    for line in path.read_text().splitlines():
        h, key = line.split("  ", 1)
        require(key not in entries and re.fullmatch("[0-9a-f]{64}", h), key)
        entries[key] = h
    return entries


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--objects", type=Path, help="optional directory of objects from the archived build")
    args = ap.parse_args()
    meta = json.loads((FRESH / "replay.json").read_text())
    fix = json.loads((FRESH / "backport.json").read_text())
    require(meta["snapshot"] == PIN == digest(ROOT / "CODE.sha256"), "source inventory")
    require(meta["lean_binary_sha256"] == fix["binary_sha256"] and
            meta["commit"] == fix["lean_source"] and "fix8060" in meta["lean"], "checker build")
    lock = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    require(meta["dependencies"] == {q["name"]: q["rev"] for q in lock["packages"]}, "package pins")
    sources = ledger(ROOT / "CODE.sha256")
    require(len(sources) == 934 and {str(p.relative_to(ROOT)) for p in (ROOT / "lean").glob("*.lean")} ==
            {s for s in sources if s.endswith(".lean")}, "module inventory")
    for path, h in sources.items():
        p = ROOT / path
        require(p.parent == ROOT / "lean" and p.is_file() and not p.is_symlink() and digest(p) == h, path)
    order = meta["completed_order"]
    require(len(order) == len(set(order)) == 931 and meta["initial_project_objects"] == 0, "build size")
    require(set(order) == {Path(p).stem for p in sources if p.endswith(".lean")} ==
            set(meta["logs"]) == set(meta["local_olean_sha256"]), "build coverage")
    rows = (FRESH / "Build.txt").read_text().splitlines()
    require(rows[-931:] == [f"{i} {s}" for i,s in enumerate(order,1)], "build trace")
    prior = set()
    for mod in order:
        imports = set(re.findall(r"^import ([\w.]+)", (ROOT / "lean"/(mod+".lean")).read_text(), re.M))
        deps = set(meta["dependencies_project"][mod])
        require(deps == imports.intersection(meta["logs"]) and deps <= prior, "imports: " + mod)
        require("error:" not in meta["logs"][mod], mod)
        prior.add(mod)
    require(digest(FRESH / "OBJECTS.sha256") == meta["project_digest"], "objects ledger")
    objects = ledger(FRESH / "OBJECTS.sha256")
    require(objects == {k+".olean": v for k,v in meta["local_olean_sha256"].items()}, "object map")
    if args.objects:
        for p, h in objects.items():
            require(digest(args.objects / p) == h, p)
        print("PASS archived object bytes (931)")
    print("PASS 934 source/configuration hashes, 931 build records and their dependency order")
    audit = meta["logs"]["ProofAudit"]
    require("Checked 930 source modules and 31134 theorem entries" in audit and
            "Transitive axioms [propext, Quot.sound, Classical.choice]" in audit, "audit receipt")
    claims = {"Furedi."+s for s in ["furedi","labeled","optimal","extend_every_matching","exact_minimum"]}
    entries = {}
    for line in (FRESH / "closures.txt").read_text().splitlines():
        match = re.fullmatch(r"closure (\S+) 1 \d+ 0 #\[([^\]]+)\]", line)
        require(match and set(match[2].split(", ")) == AXIOMS, line)
        entries[match[1]] = line
    require(set(entries) == claims, "axiom records")
    proof = (FRESH / "TypeCheck.txt").read_text().splitlines()
    require(proof[-1] == "PASS" and claims <= {s.split()[1] for s in proof if s.startswith("Type ")},
            "type comparisons")
    require(sum(s.startswith("Type ") for s in proof) == 12, "statement count")
    faults = (FRESH / "faults.txt").read_text().splitlines()
    require(len(faults) == len(set(faults)) == 64 and
            [s for s in proof if s.startswith("Rejected ")] == ["Rejected " + f for f in faults], "mutations")
    require([int(s.split()[1]) for s in proof if s.startswith("Dimension ")] == list(range(4203)),
            "dimension routes")
    print("PASS recorded dependencies, 12 type comparisons, 64 rejections and 4,203 dimension routes")
    print("This checks archived evidence. It does not invoke Lean or replay the kernel.")


if __name__ == "__main__":
    main()
