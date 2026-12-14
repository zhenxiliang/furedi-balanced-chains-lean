#!/usr/bin/env python3
"""Regenerate or compare XSData.lean for the short stock certificates.

The JSON-lines input supplies integer flows. Shared parsing, apportionment and
reserve changes are in restore_ft.py. The resulting Lean file contains complete
stocks and is independently checked by the kernel.
"""

import argparse
from collections import Counter
import hashlib
import importlib.util
import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
INPUT_SHA256 = "e2c62f583b549fcef2aceee044c6ea94960425d304358e038dd24593186a9c47"
FIRST = 53
LAST = 119


def shared_code():
    """Use the same renderer and integer slot conventions as the 121..4201 table."""
    for parent in (HERE, HERE.parent):
        script = parent / "restore_ft.py"
        if script.is_file():
            spec = importlib.util.spec_from_file_location("restore_ft", script)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
    raise FileNotFoundError("Put restore_ft.py beside this script")


ft = shared_code()


def read_input(path):
    payload = path.read_bytes()
    ft.require(hashlib.sha256(payload).hexdigest() == INPUT_SHA256,
               "Input does not match the published witness")
    rows = [json.loads(line) for line in payload.splitlines()]
    ft.require([row[0] for row in rows] == list(range(41, LAST + 1, 2)),
               "Unexpected dimension order")
    return [row for row in rows if row[0] >= FIRST]


def reconstruct(cert):
    n, style, bit, cut, transfers, steps = cert
    ft.require(not transfers, "The short templates use no transfers")
    m = n // 2
    width = math.comb(n, m)
    h, rem = divmod(1 << (n - 1), width)
    q = m - h
    long = int(2 * rem > width)
    ft.require(style in (0, 1) and (long or not style), "Invalid template mode")
    ft.require(h == (4 if n <= 61 else 5 if n <= 89 else 6), "Unexpected height")
    ft.require(h + 6 <= cut <= q - 2, "Invalid cut")

    def rank(r):
        return math.comb(n, r) if r >= 0 else 0

    def diff(r):
        return rank(r) - rank(r - 1)

    # Place every rod in its retained-length class. Its lower cells go
    # straight into fixed requests. This avoids expanding individual copies.
    capacity = [0] * (cut + 1)
    totals = Counter()
    for length in range(1, q + 2):
        retained = cut - 1 if long and length == cut + 1 else min(length, cut)
        count = diff(q + 1 - length)
        capacity[retained] += count
        ft.total_add(totals, ft.filler(length - retained, long), count)
    reserve = width // (1 << bit)
    capacity[h + 6] -= 2 * reserve * (h - 1 + long)
    ft.require(min(capacity) >= 0, "Negative remaining population")
    patterns = ft.realize_slots(steps, capacity, h, long, style)
    for k in range(1, cut + 1):
        ft.require(sum(patterns[k].values()) == capacity[k], "Missing prefix")
        for pattern, count in patterns[k].items():
            ft.total_add(totals, pattern, count)

    target = [rank(q + 1)] + [diff(q + t + 1) for t in range(1, h)]
    revised, empty = ft.settle(totals, target, reserve, h, long, style)
    for plus, minus, count in revised:
        patterns[h + 6][plus] += count
        patterns[h + 6][minus] += 2 * reserve - count
    stock = [(count, pattern) for k in range(1, cut + 1)
             for pattern, count in patterns[k].items() if count]
    for count, pattern in stock:
        ft.require(count > 0, "Negative pattern multiplicity")
        ft.validate_pattern(pattern, sum(ft.extent(t, long) for t in pattern), h, long, style)

    # Only the distinguished zero of each rod is forced. A second zero
    # may be assigned there precisely when the first tile has no other zero.
    top = rank(q)
    busy = sum(c for c, pattern in stock if pattern[0] == (0, 0))
    ft.require(sum(c for c, _ in stock) == top, "Incorrect number of rods")
    ft.require(rank(q + 1) <= 2 * top, "Insufficient capacity at the top")
    ft.require(0 <= empty <= top - busy, "Empty requests exceed the free tops")
    if style:
        ft.require(busy == empty == 0, "A late-zero template used an extra top zero")
    else:
        ft.require(empty + busy == diff(q + 1), "Incorrect number of extra top zeros")
    return q, h, long, empty, stock


def entry(cert):
    n, style, _, cut, _, _ = cert
    q, h, long, empty, stock = reconstruct(cert)
    data = ",\n  ".join(f"({count},{ft.pattern_lit(p)})" for count, p in stock)
    return f"""private def xs{n} : Stock := [
  {data}]

theorem small{n} : ValidSmall {n} {n//2} {q} :=
  Short.checked {n} {n//2} {q} {h} {cut} {empty} {ft.bool_lit(long)} {ft.bool_lit(style)} xs{n}
    (by decide +kernel)
"""


def generate(rows):
    blocks = [entry(row) for row in rows]
    cases = "\n".join(f"  · exact small{row[0]}" for row in rows)
    return ("""import XSSound

/-! Integer stocks with the free top convention. Each guard is evaluated
inside the kernel. The statement of each entry still requires the separate
matching estimate to produce the final partition. -/
namespace Furedi.Outer
open FiniteTable

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 200000

""" + "\n".join(blocks) + f"""
def shortBase (n : ℕ) := n/2 - (if n ≤ 61 then 4 else if n ≤ 89 then 5 else 6)

theorem smallByHalf {{m : ℕ}} (lo : {FIRST//2} ≤ m) (hi : m ≤ {LAST//2}) :
    ValidSmall (2*m+1) m (shortBase (2*m+1)) := by
  interval_cases m
{cases}

end Furedi.Outer
""").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("proof/small.jsonl"))
    dest = parser.add_mutually_exclusive_group(required=True)
    dest.add_argument("--check", type=Path, metavar="FILE")
    dest.add_argument("--output", type=Path, metavar="FILE")
    args = parser.parse_args()
    rows = read_input(args.input)
    result = generate(rows)
    if args.check:
        ft.require(args.check.read_bytes() == result, "The Lean source differs")
        action = "Matched"
    else:
        with args.output.open("xb") as target:
            target.write(result)
        action = "Wrote"
    print(f"{action} {len(rows)} odd cases from {FIRST} through {LAST}, {len(result)} bytes")
    print("SHA-256", hashlib.sha256(result).hexdigest())


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        raise SystemExit(f"restore_short.py failed. {exc}") from exc

