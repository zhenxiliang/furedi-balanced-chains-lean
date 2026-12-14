#!/usr/bin/env python3
"""Reconstruct the finite Lean certificate sources using only Python's standard library.

The input is the supplied compressed JSON-lines witness. The program does not call
a solver or a proof engine. Each mathematical conclusion is checked in Lean.
"""

import argparse
import gzip
import hashlib
import json
import math
import re
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path


INPUT_SHA256 = "3c40264f3b9fb2b93a8a37f2210eca58d796e71c588ea47dd0669bae7cd63f4b"
GENERATED = re.compile(r"FT(?:(?:Local|Move|Span)[0-9]+|Small|Complete)\.lean")
LITERAL_END = 277
LAST = 4201
NAMESPACE = "Furedi.Outer.FiniteTable"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_input(path):
    raw = gzip.decompress(path.read_bytes())
    require(hashlib.sha256(raw).hexdigest() == INPUT_SHA256,
            "The decompressed witness does not match the published input")
    entries = [json.loads(line) for line in raw.splitlines()]
    require([e[0] for e in entries] == list(range(121, LAST + 1, 2)),
            "Unexpected dimension order")
    return entries


def apportion(total, rows):
    """Distribute integer positions by successive cumulative floors."""
    require(rows and all(row[0] > 0 for row in rows), "Invalid apportionment row")
    denom = sum(row[0] for row in rows)
    part = 0
    previous = 0
    for weight, *tag in rows:
        part += weight
        now = total * part // denom
        if now > previous:
            yield now - previous, tuple(tag)
        previous = now


def extent(tile, long):
    return sum(tile) + (1 if len(tile) == 2 else long)


def filler(length, long):
    require(length >= 0, "Negative filler length")
    if not long:
        return ((1,),) * length
    require(length != 1, "Isolated filler site in long mode")
    threes = length % 2
    return ((1,),) * ((length - 3 * threes) // 2) + ((2,),) * threes


def reserve_patterns(h, long, style):
    """Produce the two alternatives for each reserve in its fixed index order."""
    def fill(*tiles):
        d = h + 6 - sum(extent(w, long) for w in tiles)
        return tiles + filler(d, long)

    if not long:
        yield fill((0, 1), (1,), (1,), (1,)), fill((0, 1), (1, 1))
        for t in range(2, h):
            yield fill((0, 1), (t,)), fill((0, 1), *((1,),) * t)
        return

    head = ((0,),) if style else ()
    yield fill(*head, (0, 0)), fill(*head, (0,))
    yield fill((0,), (1, 1)), fill((0,), (2,))
    yield fill((0,), (1, 2)), fill((0,), (1,), (1,))
    for t in range(3, h):
        yield fill((0,), (t,)), fill((0,), *filler(t + 1, True))


def default_pattern(kind, length, style, long):
    head = ()
    if not kind:
        if not long:
            head = ((1,),)
        elif length == 2:
            head = ((0, 1),)
        else:
            head = ((0,),)
    unused = length - sum(extent(w, long) for w in head)
    return head + (((0,),) if unused == 1 and style else filler(unused, long))


def validate_pattern(pattern, length, h, long, style):
    require(pattern[0][0] == 0, "Missing distinguished zero")
    require(sum(extent(w, long) for w in pattern) == length, "Incorrect pattern length")
    if style:
        require(long and pattern[0].count(0) == 1, "Incorrect top pair")
    for i, tile in enumerate(pattern):
        require(len(tile) in (1, 2) and all(0 <= t < h for t in tile),
                "Tile type out of range")
        if i:
            require(extent(tile, long) > 0 and (style or 0 not in tile),
                    "Invalid later tile")


def realize_slots(steps, capacity, h, long, style):
    """Allocate lengths first, and then allocate labels to the length classes.

    Symbolic slots have a negative first component. Queue order is significant
    when several patterns have the same multiplicity.
    """
    rows = {(kind, k): arcs for kind, k, arcs in steps}
    require(len(rows) == len(steps), "Repeated flow key")
    cut = len(capacity) - 1
    pending = defaultdict(list)
    for k in range(1, cut + 1):
        if capacity[k]:
            pending[0, k].append((capacity[k], k, ()))

    groups = Counter()
    done = []
    passes = ((0, range(1, cut + 1)), (1, range(cut - 1, 0, -1)))
    for kind, lengths in passes:
        for k in lengths:
            jobs = pending[kind, k]
            total = sum(job[0] for job in jobs)
            if not total:
                continue
            if (kind, k) not in rows:
                ending = default_pattern(kind, k, style, long)
                done.extend((c, old, prefix + ending) for c, old, prefix in jobs)
                continue
            queue = deque(apportion(total, rows[kind, k]))
            for amount, old, prefix in jobs:
                while amount:
                    available, (size,) = queue.popleft()
                    require(1 <= size <= k, "Invalid residual-length transition")
                    c = min(available, amount)
                    amount -= c
                    if available > c:
                        queue.appendleft((available - c, (size,)))
                    symbol = (-kind - 2, size)
                    groups[symbol] += c
                    entry = (c, old, prefix + (symbol,))
                    if k == size:
                        done.append(entry)
                    else:
                        pending[1, k - size].append(entry)
            require(not queue, "Unassigned length slots")
    require(sum(c for c, _, _ in done) == sum(capacity), "Unfinished slot records")

    labels = {tag: deque(apportion(c, rows[-tag[0], tag[1]])) for tag, c in groups.items()}
    whole = defaultdict(Counter)
    for amount, old, pattern in done:
        batches = [(amount, ())]
        for symbol in pattern:
            result = []
            for rest, prefix in batches:
                while rest:
                    if symbol[0] >= 0:
                        available, tile = rest, symbol
                    else:
                        available, tile = labels[symbol].popleft()
                    c = min(rest, available)
                    rest -= c
                    if available > c:
                        labels[symbol].appendleft((available - c, tile))
                    result.append((c, prefix + (tile,)))
            batches = result
        for c, tiles in batches:
            if 0 in tiles[0]:
                final = (tuple(sorted(tiles[0])),) + tiles[1:]
            else:
                final = ((0,),) + tiles
            validate_pattern(final, old, h, long, style)
            whole[old][final] += c
    require(not any(labels.values()), "Unassigned tile labels")
    return whole


def encode(pattern, h):
    word = 0
    for tile in reversed(pattern):
        right = tile[1] + 1 if len(tile) == 2 else 0
        word = word * (h + 1) ** 2 + (h + 1) * right + tile[0] + 1
    return word


def total_add(totals, pattern, count):
    for tile in pattern:
        for t in tile:
            totals[t] += count


def settle(totals, target, reserve, h, long, style):
    """Recompute all exact reserve multiplicities, including the low digits."""
    choices = list(reserve_patterns(h, long, style))
    low = 3 if long else 1
    allocation = [None] * len(choices)

    def put(index, count, prepaid):
        plus, minus = choices[index]
        require(0 <= count <= 2 * reserve, "Reserve capacity exceeded")
        total_add(totals, plus, count)
        total_add(totals, minus, -count if prepaid else 2 * reserve - count)
        allocation[index] = count

    for t in range(2 + long, h):
        put(t - 1 + long, target[t] - totals[t], False)
    for _, minus in choices[:low]:
        total_add(totals, minus, 2 * reserve)
    r0, r1, r2 = (target[t] - totals[t] for t in range(3))
    if long:
        put(0, r0, True)
        put(1, r1 + r2, True)
        put(2, r1 + 2 * r2, True)
        empty = 0
    else:
        put(0, r1, True)
        empty = r0
        totals[0] += empty
    require(all(totals[t] == target[t] for t in range(h)), "Type total mismatch")
    return [(a, b, u) for (a, b), u in zip(choices, allocation)], empty


def build(cert):
    """Reconstruct one dimension and verify the independent integer accounting."""
    n, style, bit, cut, transfers, steps = cert
    m = n // 2
    width = math.comb(n, m)
    h, rem = divmod(1 << (n - 1), width)
    long = int(2 * rem > width)
    q = m - h
    reserve = width // 2 ** bit
    require(3 <= h and h + 6 <= cut <= q - 2 and reserve > 0, "Parameter range")
    require(style in (0, 1) and (long or not style), "Invalid mode")
    require(43 * n <= 100 * q and 100 * h ** 2 <= 49 * n, "Invalid shadow range")

    # Only ranks down to q-cut-2 are needed. All smaller ranks are
    # accounted for by the odd half-volume and an alternating sum.
    ranks = [width]
    for i in range(1, h + cut + 3):
        ranks.append(ranks[-1] * (m + 1 - i) // (m + 1 + i))

    def rank(r):
        require(0 <= m - r < len(ranks), "Missing rank")
        return ranks[m - r]

    def diff(r):
        return rank(r) - rank(r - 1)

    available = [0] + [diff(q + 1 - k) for k in range(1, cut + 1)]
    H = q - cut
    available[cut] += rank(H - long)
    if long:
        available[cut - 1] += diff(H)
    available[h + 6] -= 2 * reserve * (h - 1 + long)
    capacity = available.copy()

    changes = []
    for j, k, amount, t, switch, weight in transfers:
        require(n >= 279 and not style and k == 1 and t == amount and switch == 1,
                "Unexpected direct-transfer form")
        require(0 < amount < h and amount < j and j + 2 <= cut, "Invalid transfer size")
        size = width * weight // 2 ** 54
        require(size * n ** 2 >= 64 * width, "Insufficient transfer multiplicity")
        capacity[j] -= size
        capacity[1] -= size
        low = q - (j - amount)
        mid = (low + q - 1) // 2
        for source, u in ((low, mid), (n - q, n - mid - 1)):
            v = n - u - 1
            require(min(u, v) >= 124 and 100 * min(u, v) >= 44 * n,
                    "Middle rank outside transfer range")
            require(20 <= source <= u - 4 and abs(source - v) >= 20,
                    "Endpoint outside transfer range")
        changes.append((size, j, amount, weight))

    require(min(capacity) >= 0, "Repeated use of a donor or receiver")
    for size, j, amount, _ in changes:
        capacity[j - amount] += size
    ordinary = realize_slots(steps, capacity, h, long, style)

    target = [rank(q + 1)] + [diff(q + t + 1) for t in range(1, h)]
    cells = (1 << (n - 1)) - sum(rank(r) for r in range(H + 1, m + 1))
    triples = rank(H - 2) * (n - (H - 2)) // n if long else 0
    ones = (cells + diff(H) - 3 * triples) // 2 if long else cells
    totals = Counter({1: ones, 2: triples})
    moves = []
    for count, j, amount, weight in changes:
        pool = ordinary[j - amount]
        donor = max(pool, key=pool.get)
        require(pool[donor] >= count, "Donor template is oversubscribed")
        pool[donor] -= count
        available[j] -= count
        available[1] -= count
        total_add(totals, donor, count)
        total_add(totals, ((0, amount),), count)
        moves.append((weight, amount, encode(donor, h)))

    program = []
    for k in range(1, cut + 1):
        options = sorted(((c, p) for p, c in ordinary[k].items() if c), reverse=True)
        total = sum(c for c, _ in options)
        require(options and total == available[k], "Incorrect retained-length population")
        remaining = total
        exceptions = []
        for count, pattern in options[1:]:
            if n > LITERAL_END:
                weight = (count << 64) // total
                count = (total * weight) >> 64
                if count:
                    exceptions.append((weight, encode(pattern, h)))
            remaining -= count
            total_add(totals, pattern, count)
        total_add(totals, options[0][1], remaining)
        program.append((encode(options[0][1], h), exceptions))

    revised, dummy = settle(totals, target, reserve, h, long, style)
    require(0 <= dummy <= rank(q - 5), "Too many empty requests")
    if n <= LITERAL_END:
        for plus, minus, count in revised:
            ordinary[h + 6][plus] += count
            ordinary[h + 6][minus] += 2 * reserve - count
    return q, h, long, dummy, ordinary, program, moves


def bool_lit(value):
    return "true" if value else "false"


def tile_lit(tile):
    return ".one %d" % tile if len(tile) == 1 else ".swap %d %d" % tile


def pattern_lit(pattern):
    return "⟨%s,[%s]⟩" % (tile_lit(pattern[0]), ",".join(map(tile_lit, pattern[1:])))


def program_lit(program):
    columns = []
    for default, extras in program:
        payload = ",".join("(%d,%d)" % pair for pair in extras)
        columns.append("(%d,[%s])" % (default, payload))
    return "[\n    " + ",\n    ".join(columns) + "]"


def dimension(cert):
    n, style, bit, cut, _, _ = cert
    q, h, long, dummy, raw, program, moves = build(cert)
    args = f"{n} {n//2} {q} {h} {cut}"
    if n <= LITERAL_END:
        rows = ["(%d,%s)" % (c, pattern_lit(p))
                for k in sorted(raw) for p, c in raw[k].items() if c]
        payload = ",\n  ".join(rows)
        definitions = f"private def data{n} : Stock := [\n  {payload}]"
        proof = f"checked {args} {dummy} {bool_lit(long)} {bool_lit(style)} data{n}"
    else:
        definitions = f"private def table{n} : Program := {program_lit(program)}"
        args += f" {bit} {bool_lit(long)}"
        if moves:
            payload = ",".join("(%d,%d,%d)" % move for move in moves)
            definitions += f"\n\nprivate def moves{n} : MoveData := [{payload}]"
            proof = f"run_transfer {args} table{n} moves{n}"
        else:
            proof = f"run {args} {bool_lit(style)} table{n}"
    return f"{definitions}\n\ntheorem dim{n} : Solved {n} :=\n  {proof} (by decide +kernel)\n"


def data_file(entries):
    if entries[0][4]:
        module = "FTTransfer"
        note = "Finite stocks with one round of transfers."
        budget = 300000000
    elif entries[0][0] > LITERAL_END:
        module = "FTPacked"
        note = "Compressed finite stocks checked by reduction in the kernel."
        budget = 100000000
    else:
        module = "FTSound"
        note = "Explicit finite stocks checked by reduction in the kernel."
        budget = 100000000
    sections = []
    for entry in entries:
        try:
            sections.append(dimension(entry))
        except ValueError as exc:
            raise ValueError(f"Dimension {entry[0]} failed. {exc}") from exc
    return (f"import {module}\n\n/-! {note} -/\nnamespace {NAMESPACE}\n"
            f"set_option maxHeartbeats {budget}\nset_option maxRecDepth 200000\n\n"
            + "\n".join(sections) + f"\nend {NAMESPACE}\n")

def imports(modules):
    return "\n".join(f"import {m}" for m in modules)


def cases(start, stop):
    return "\n".join(f"  · exact dim{n}" for n in range(start, stop + 1, 2))


def small_file():
    return imports(f"FTLocal{i}" for i in range(121, 278, 20)) + """

/-! The first interval of explicit stocks requires no transfers. -/
namespace Furedi.Outer.FiniteTable
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem small_by_half {m : ℕ} (lo : 60 ≤ m) (hi : m ≤ 138) :
    Solved (2*m+1) := by
  interval_cases m
""" + cases(121, 277) + """

theorem small_odd {n : ℕ} (lo : 121 ≤ n) (hi : n ≤ 277) (odd : n%2 = 1) :
    Solved n := by
  have a := small_by_half (m:=n/2) (by omega) (by omega)
  rwa [show 2*(n/2)+1=n by omega] at a

theorem small_minimum {n : ℕ} (lo : 121 ≤ n) (hi : n ≤ 278) : BalancedMin n := by
  rcases Nat.mod_two_eq_zero_or_one n with e|e
  · have a := (small_odd (n:=n-1) (by omega) (by omega) (by omega)).minimum
    rw [show n-1 = 2*(n/2-1)+1 by omega] at a
    have b := BalancedMin.even a
    rwa [show 2*(n/2-1)+2=n by omega] at b
  exact (small_odd lo (by omega) e).minimum

end Furedi.Outer.FiniteTable
"""


def span_file(a, b, move_batches):
    modules = [f"FTLocal{i}" for i in range(a, b + 1, 40)]
    for name, rows in move_batches:
        if any(a <= row[0] <= b for row in rows):
            modules.append(name)
    return imports(modules) + f"""

/-! Consecutive odd dimensions {a} through {b}, including transfers. -/
namespace {NAMESPACE}
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem span{a} {{m : ℕ}} (lo : {a//2} ≤ m) (hi : m ≤ {b//2}) :
    Solved (2*m+1) := by
  interval_cases m
""" + cases(a, b) + f"\n\nend {NAMESPACE}\n"


def complete_file(ranges):
    modules = ["FTSmall"] + [f"FTSpan{a}" for a, _ in ranges]
    text = imports(modules) + """

/-!
# The finite interval from dimension 121 through dimension 4202

For every odd n in the interval the construction works for an arbitrary
prescribed inclusion matching of the two middle ranks. The next, even
dimension follows by doubling each chain partition along a new coordinate.
-/
namespace Furedi.Outer.FiniteTable
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem all_by_half {m : ℕ} (lo : 60 ≤ m) (hi : m ≤ 2100) :
    Solved (2*m+1) := by
  by_cases c : m ≤ 138
  · exact small_by_half lo c
"""
    for a, b in ranges[:-1]:
        text += f"  by_cases c{a} : m ≤ {b//2}\n  · exact span{a} (by omega) c{a}\n"
    text += f"  exact span{ranges[-1][0]} (by omega) hi\n"
    return text + """
theorem all_odd {n : ℕ} (lo : 121 ≤ n) (hi : n ≤ 4201) (odd : n%2 = 1) :
    Solved n := by
  have a := all_by_half (m:=n/2) (by omega) (by omega)
  rwa [show 2*(n/2)+1=n by omega] at a

theorem all_prescribed {n m : ℕ} (lo : 121 ≤ n) (hi : n ≤ 4201) (hn : n=2*m+1)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  have a := (all_odd lo hi (by omega)).2
  rw [show n/2=m by omega] at a
  exact a π hπ

theorem all_minimum {n : ℕ} (lo : 121 ≤ n) (hi : n ≤ 4202) : BalancedMin n := by
  rcases Nat.mod_two_eq_zero_or_one n with e|e
  · have a := (all_odd (n:=n-1) (by omega) (by omega) (by omega)).minimum
    rw [show n-1 = 2*(n/2-1)+1 by omega] at a
    have b := BalancedMin.even a
    rwa [show 2*(n/2-1)+2=n by omega] at b
  exact (all_odd lo (by omega) e).minimum

end Furedi.Outer.FiniteTable
"""


def generate(entries):
    """Emit data blocks and the complete finite interval case split."""
    local = [row for row in entries if not row[4]]
    moves = [row for row in entries if row[4]]
    require(len(moves) == 28 and sum(len(r[4]) for r in moves) == 117,
            "Unexpected transfer totals")
    files = {}
    for lo, hi, span in ((121, 277, 20), (279, LAST, 40)):
        for a in range(lo, hi + 1, span):
            rows = [r for r in local if a <= r[0] <= min(hi, a + span - 2)]
            files[f"FTLocal{a}.lean"] = data_file(rows)
    move_batches = []
    for start in range(0, len(moves), 4):
        rows = moves[start:start + 4]
        name = f"FTMove{rows[0][0]}"
        move_batches.append((name, rows))
        files[name + ".lean"] = data_file(rows)
    dims = re.findall(r"^theorem dim(\d+) :", "\n".join(files.values()), re.M)
    require(sorted(map(int, dims)) == list(range(121, LAST + 1, 2)),
            "Dimension coverage failed")
    files["FTSmall.lean"] = small_file()
    ranges = [(a, min(LAST, a + 398)) for a in range(279, LAST + 1, 400)]
    for a, b in ranges:
        files[f"FTSpan{a}.lean"] = span_file(a, b, move_batches)
    files["FTComplete.lean"] = complete_file(ranges)
    return {name: text.encode("utf-8") for name, text in files.items()}


def manifest(files):
    return "".join(f"{hashlib.sha256(files[name]).hexdigest()}  {name}\n"
                   for name in sorted(files)).encode("ascii")


def verify_sources(directory, files):
    present = {p.name for p in directory.glob("FT*.lean") if GENERATED.fullmatch(p.name)}
    missing = sorted(set(files) - present)
    extra = sorted(present - set(files))
    changed = sorted(name for name in present.intersection(files)
                     if (directory / name).read_bytes() != files[name])
    if missing or extra or changed:
        for description, names in (("Missing", missing), ("Extra", extra), ("Changed", changed)):
            if names:
                print(description, ", ".join(names), file=sys.stderr)
        raise ValueError("Generated files differ from the reference directory")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("proof/compact-121-4201.jsonl.gz"),
                        help="Compressed witness in the repository's proof directory")
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--check", type=Path, metavar="DIR",
                        help="Compare the generated sources byte-for-byte against DIR")
    target.add_argument("--output", type=Path, metavar="DIR",
                        help="Write all generated Lean sources to a new or empty DIR")
    args = parser.parse_args()
    if args.output and args.output.exists():
        require(args.output.is_dir() and not any(args.output.iterdir()),
                "The output directory must be empty")
    if args.check:
        require(args.check.is_dir(), "The reference directory does not exist")
    files = generate(read_input(args.input))
    if args.check:
        verify_sources(args.check, files)
        verb = "Matched"
    else:
        args.output.mkdir(parents=True, exist_ok=True)
        for name, data in files.items():
            with (args.output / name).open("xb") as output:
                output.write(data)
        verb = "Wrote"
    print(f"{verb} {len(files)} sources, {sum(map(len, files.values()))} bytes")
    print("Odd dimensions 121..4201, 2041 cases, 28 transfer cases, 117 transfer groups")
    print("Manifest SHA-256", hashlib.sha256(manifest(files)).hexdigest())


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        raise SystemExit(f"restore_ft.py failed. {exc}") from exc

