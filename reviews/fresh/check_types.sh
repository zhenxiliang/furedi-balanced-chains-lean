#!/bin/sh
# Run from lean/ with "lake env sh ../reviews/fresh/check_types.sh".
set -eu
base=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
: "${LEAN_PATH:?Run this script using lake env}"
export LEAN_PATH="$(python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$out"
mkdir expected
for name in Statements Faults Bridges TypeCheck; do cp "$base/$name.lean" .; done
cp "$base/faults.txt" .
lean -t0 -s65536 -j1 -o expected/Statements.olean Statements.lean
export LEAN_PATH="$out/expected:$LEAN_PATH"
lean -t0 -s65536 -j1 -o expected/Faults.olean Faults.lean
lean -t0 -s65536 -j1 -o expected/Bridges.olean Bridges.lean
lean -t0 -s65536 -j1 --run TypeCheck.lean
