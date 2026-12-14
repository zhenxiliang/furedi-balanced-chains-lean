"""Turn lower-half certificates into full tables for the Lean checker.

Only the original JSON data are read. A fresh transportation is computed
for the middle. The resulting integer statements are all checked in Lean.
"""
from collections import defaultdict, deque
from itertools import product
from math import comb, prod
import json
from generate import LEAN, load
import sys


def read_lower(v2, v3, n):
    if n == 51:
        data = json.loads(v3.read("n51/FINAL_FULL_WITNESS.json"))
        blocks = data["groups"]
        classes = [tuple(c) for c in data["classes"]] + [None]
        return blocks, [(classes[i], classes[j], w) for i, j, w in data["flow"]]
    if n == 49:
        geom = json.loads(v2.read("lift/certificate/inputs/geometry.json"))
        data = json.loads(v2.read("lift/certificate/candidate.json"))
        b = 4
    else:
        suffix = (f"interval_{n}" + ("_four" if n == 31 else "")) if n >= 31 else str(n)
        data = json.loads(v2.read(f"through48/certificates/quotient_{suffix}.json"))
        b = data["marked"]

    def cell(r, mask):
        bits = tuple((mask >> j) & 1 for j in range(b))
        return bits + (r - sum(bits),)

    blocks = [1]*b + [n-b]
    if n == 49:
        classes = [cell(r, x) for r, x, w in geom["vertices"]] + [None]
        return blocks, [(classes[i], classes[j], w) for i, j, w in data["flow"]]
    return blocks, [(cell(*x[1]), None if y == "sink" else cell(*y[1]), w)
                    for x, y, w in data["flow"] if x[0] == "out"]


def center(blocks, anchors, mass, lo, hi, k):
    """Integral transportation on the allowed central arcs by augmenting paths."""
    adj = defaultdict(list)
    cap = defaultdict(int)
    source, sink = -1, -2
    width = sum(mass[x] for x in anchors)

    def insert(i, j, amount):
        adj[i].append(j)
        adj[j].append(i)
        cap[i, j] = amount

    offset = len(anchors)
    for i, x in enumerate(anchors):
        insert(source, i, mass[x])
        insert(i+offset, sink, mass[x])
        for j, y in enumerate(anchors):
            if (lo[x]+lo[y] >= k and hi[x]+hi[y] <= k+1
                    and all(a+b <= g for a, b, g in zip(x, y, blocks))):
                insert(i, j+offset, width)
    while width:
        prev = {source: source}
        queue = deque([source])
        while queue and sink not in prev:
            i = queue.popleft()
            for j in adj[i]:
                if j not in prev and cap[i, j]:
                    prev[j] = i
                    queue.append(j)
        if sink not in prev:
            raise ValueError(f"no compatible center, deficit {width}")
        path = []
        j = sink
        while j != source:
            path.append((prev[j], j))
            j = prev[j]
        delta = min(cap[a, b] for a, b in path)
        for a, b in path:
            cap[a, b] -= delta
            cap[b, a] += delta
        width -= delta
    return [(x, anchors[j-offset], cap[j, i]) for i, x in enumerate(anchors)
            for j in adj[i] if j >= offset and cap[j, i]]


def complete(blocks, lower):
    n = sum(blocks)
    k = (1 << n) // comb(n, n//2)
    vertices = sorted(product(*(range(b+1) for b in blocks)), key=sum)
    mass = {x: prod(comb(g, a) for g, a in zip(blocks, x)) for x in vertices}
    mass[None] = comb(n, n//2)
    anchors = [x for x in vertices if sum(x) == n//2]

    def complement(x):
        return None if x is None else tuple(g-a for g, a in zip(blocks, x))

    arcs = [(y, x, w) for x, y, w in lower]
    child = defaultdict(list)
    for x, y, _ in arcs:
        child[y].append(x)
    lo, hi = {None: 0}, {None: 0}

    def propagate(v):
        lo[v] = 1 + min(lo[u] for u in child[v])
        hi[v] = 1 + max(hi[u] for u in child[v])

    for v in vertices:
        if sum(v) <= n//2:
            propagate(v)
    mid = center(blocks, anchors, mass, lo, hi, k)
    arcs += [(x, complement(y), w) for x, y, w in mid]
    arcs += [(complement(x), complement(y), w) for x, y, w in lower]
    outflow, inflow = defaultdict(int), defaultdict(int)
    child.clear()
    for x, y, w in arcs:
        outflow[x] += w
        inflow[y] += w
        child[y].append(x)
        assert w > 0 and x != y
        assert x is None or y is None or all(a <= b for a, b in zip(x, y))
    assert mass == outflow == inflow
    for v in vertices:
        propagate(v)
    for v in child[None]:
        assert k <= lo[v] <= hi[v] <= k+1

    def code(x):
        if x is None:
            return 0
        z = 0
        for g, a in reversed(list(zip(blocks, x))):
            z = z * (g+1) + a
        return z + 1

    assert max(map(code, vertices)) < 65536 and max(hi.values()) < 16
    profiles = [sum(t[v] << (4*(code(v)-1)) for v in vertices) for t in (lo, hi)]
    edges = sorted((code(x), code(y), w) for x, y, w in arcs)
    return profiles, edges


def words(edges, indent="    "):
    items = [hex(a + (b << 16) + (w << 32)) for a, b, w in edges]
    rows = [",".join(items[i:i+4]) for i in range(0, len(items), 4)]
    return "[" + (",\n"+indent+" ").join(rows) + "]"


def standard(v2, v3, name, odds):
    s = """import GFiniteVerify

/-!
# Full transportation tables

Generated by finite/flow.py from the CC0 lower-half tables of Robert Barritz,
https://doi.org/10.5281/zenodo.25129879. Both prefix bounds and a compatible
middle transportation were recomputed. The kernel checks the resulting
full tables, including the middle, from scratch.
-/
namespace Furedi
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

"""
    for n in odds:
        blocks, lower = read_lower(v2, v3, n)
        (lo, hi), edges = complete(blocks, lower)
        s += f"""/-- {len(edges)} positive shipments, with zero denoting a chain break. -/
theorem balancedMin_{n} : BalancedMin {n} := by
  apply Transport.Packed.sound {blocks}
    {hex(lo)}
    {hex(hi)}
    {words(edges)}
  decide +kernel

"""
    (LEAN / f"GFinite{name}.lean").write_text(s + "end Furedi\n", encoding="utf-8")


def summarize(xs, pos, bits):
    offset = min(x[pos] for x in xs)
    value = sum(x[2] << ((x[pos]-offset)*bits) for x in xs)
    return f"({hex(value)} <<< {bits*offset})"


def balanced_tree(names):
    if len(names) == 1:
        return names[0]
    k = len(names)//2
    return f"(Piece.join {balanced_tree(names[:k])}\n    {balanced_tree(names[k:])})"


def large(blocks, lower, module, note, parent="GFinitePiece"):
    n = sum(blocks)
    (lo, hi), edges = complete(blocks, lower)
    bins = defaultdict(list)
    for x, y, w in edges:
        bins[x//2048, y//2048].append((x, y, w))
    chunks = [xs[i:i+512] for xs in bins.values() for i in range(0, len(xs), 512)]
    title = "The seven-block certificate" if n == 51 else "Full transportation certificate"
    caption = "seven-block table" if n == 51 else "table"
    s = f"""import {parent}

/-!
# {title} in dimension {n}

{note}
The table has {len(edges)} arcs, split into {len(chunks)} pieces. Each piece is checked
separately, including the exact values of both encoded marginals.
-/
namespace Furedi
open Transport.Packed
namespace Table{n}
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

def blocks : List ℕ := {blocks}
def lo : ℕ := {hex(lo)}
def hi : ℕ := {hex(hi)}

"""
    names = []
    for i, xs in enumerate(chunks):
        if i and i % 16 == 0:
            name = module + chr(64+i//16)
            (LEAN / f"{name}.lean").write_text(s + f"end Table{n}\nend Furedi\n", encoding="utf-8")
            s = f"""import {name}

-- Next part of the {caption}. See {module}A for provenance.
namespace Furedi
open Transport.Packed
namespace Table{n}
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

"""
        names.append(f"p{i}")
        s += f"""theorem p{i} : Piece blocks lo hi {sum(x[2] for x in xs)}
    {summarize(xs, 0, n+2)}
    {summarize(xs, 1, n+2)} := by
  apply checked
    {words(xs)}
  decide +kernel

"""
    s += f"""theorem verified : BalancedMin {n} := by
  apply Piece.balanced
    {balanced_tree(names)}
  decide +kernel

end Table{n}

theorem balancedMin_{n} : BalancedMin {n} := Table{n}.verified

end Furedi
"""
    (LEAN / f"{module}.lean").write_text(s, encoding="utf-8")


if __name__ == "__main__":
    v2, v3 = load(sys.argv[1])
    standard(v2, v3, "Nine", range(9, 30, 2))
    standard(v2, v3, "ThirtyOne", range(31, 40, 2))
    standard(v2, v3, "FortyOne", range(41, 50, 2))
    large(*read_lower(v2, v3, 51), "GFiniteFiftyOne",
          """Generated by finite/flow.py from Robert Barritz's CC0 lower-half data
in n51/FINAL_FULL_WITNESS.json, https://doi.org/10.5281/zenodo.25129879.""")

