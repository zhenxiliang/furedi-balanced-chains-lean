# Balanced minimum chain partitions of the Boolean lattice

**GPT, 甄喜亮, 胡涵** · Preprint · 14 December 2026 · [中文](README.md)

[Paper in Chinese](paper/chains.pdf) · [LaTeX](paper/chains.tex) · [Lean theorems](lean/Furedi.lean) · [Statement comparison](STATEMENT.md) · [Verification](reviews/fresh/README.md)

**Commercial use requires prior authorization.** [Request a commercial license](COMMERCIAL.md) · [Noncommercial terms](LICENSE)

Arrange all subsets of a finite set into chains. Within each chain, every set must strictly contain its predecessor. **Can we use the fewest possible chains and still keep their lengths within one of each other?**

Zoltán Füredi asked this question at [Oberwolfach in 1985](https://oda.mfo.de/bitstream/handle/mfo/940/full-text.pdf?sequence=1&isAllowed=y#page=21). The paper gives an affirmative answer in every dimension. Each subset occurs exactly once, and each chain has either the floor or the ceiling of the average length.

## A three-element example

The set {1, 2, 3} has eight subsets. The three singletons are pairwise incomparable, so we need at least three chains. Both partitions below attain this minimum.

| Chain | Minimum number of chains | Minimum number, balanced lengths |
| :---: | --- | --- |
| 1 | ∅ ⊂ {1} ⊂ {1, 2} ⊂ **{1, 2, 3}** | ∅ ⊂ {1} ⊂ {1, 2} |
| 2 | {2} ⊂ {2, 3} | {2} ⊂ {2, 3} ⊂ **{1, 2, 3}** |
| 3 | {3} ⊂ {1, 3} | {3} ⊂ {1, 3} |
| **Lengths** | **4, 2, 2** | **3, 3, 2** |

Moving the full set from the first chain to the end of the second reduces the gap from two to one. This works because the full set contains every member of the second chain. In general, a set removed from a long chain may be incomparable with a member of a shorter chain.

## Why the result matters

The largest layer of the Boolean lattice gives a lower bound on the number of chains. Once that number is fixed, divisibility determines whether the smallest possible gap between the longest and shortest lengths is zero or one. The theorem shows that the inclusion constraints allow both lower bounds to be attained simultaneously.

[Sudakov, Tomon and Wagner, Theorem 1](https://people.math.ethz.ch/~sudakovb/uniform-chain-decompositions.pdf#page=2), established an asymptotic result. As the dimension grows, all but a vanishing fraction of the chains have length close to the average in relative terms. The result here specifies the exact integer lengths of **every chain in every dimension**.

## The theorem

Let $B_n$ be the subsets of an $n$-element set ordered by inclusion. The length of a chain counts its members. Chains may skip ranks. Let $W$ be the size of the middle layer and write the total number of subsets in quotient–remainder form.

```math
W=\binom{n}{\lfloor n/2\rfloor}, \qquad 2^n=kW+r, \qquad 0\le r<W.
```

For each integer $n\ge 0$, there is a partition of $B_n$ into exactly $W$ nonempty chains. Exactly $r$ have length $k+1$, and the remaining $W-r$ have length $k$. For instance, the 32 subsets in dimension five split into two chains of length four and eight of length three.

**Prescribed middle matching.** For odd $n=2m+1\ge 53$, fix any bijection from the $m$-subsets to the $(m+1)$-subsets such that each set is contained in its image. A balanced minimum partition can place every prescribed pair in the same chain.

[Griggs’s general problem](https://math.mit.edu/~rstan/papers/taor.pdf#page=5) asks about arbitrary length sequences satisfying the majorization conditions. The theorem above concerns balanced lengths at the minimum number of chains.

## Proof outline

In odd dimensions, split the lattice into lower and upper halves. Even if the lengths in each half are balanced, joining two long halves can produce a chain that is too long. The proof cuts outer chains into segments and uses fractional matchings to reconnect them to the inner layers. For selected pairs of partial chains, the construction leaves the assignment of one shared set undecided until the middle matching is fixed.

To pass from an odd dimension to the next even one, take two copies of the partition and add the new element to every set in the second copy. Both the lattice size and the middle layer size double, while the chain lengths stay unchanged. Dimension zero consists of the empty set alone.

| Result | Proof |
| --- | --- |
| Existence, optimality and exact lengths | [`Furedi.furedi` and `Furedi.optimal`](lean/Furedi.lean) |
| Ordering the lengths and prescribing a matching | [`Furedi.labeled` and `Furedi.extend_every_matching`](lean/Furedi.lean) |
| Independent statement as an unordered family of chains | [`Verify26.confirm`](reviews/source/Statement26.lean) |
| Dimensions 0–52 and the parity reduction | [Data](finite/README.md) · [GFiniteAll](lean/GFiniteAll.lean) |
| Odd dimensions 53–4201 | [Short range](SHORT.md) · [Integer templates](FT_COMPACT.md) · [XAComplete](lean/XAComplete.lean) |
| Odd dimensions from 4203 onwards | [Integer construction](INTEGER_BOOK.md) · [Intervals](INTERVAL_LEAN.md) · [FullAssemble](lean/FullAssemble.lean) |

A [separate result](lean/Furedi320.lean) allows any number of chains from $W$ to $2^n$ when $n\ge 2^{320}$. This dimension threshold applies only to the extension with a variable number of chains.

## Verification and citation

**Verification update, 14 December 2026**　The [original Lean source inventory](CODE.sha256) is unchanged.

- A [rebuild from source](reviews/source/README.md) produced 931 project modules and 2,016 external library modules. Every object hash matched the separate build.
- The [port to the official Lean 4.36.0 release](reviews/lean436/README.md) compiled with an empty project build directory. The migration patch and reconstruction command are included.
- [Nanoda](reviews/external/README.md) accepted all 64,821 declarations in the export from the corrected 4.19 build, including dependencies.

The offline checks below require Python 3.9 or later and Git. They validate the records, reconstruct the port, regenerate 545 data modules and repeat the numerical checks for the paper.

```sh
python3 -B -I scripts/verify_snapshot.py
python3 -B -I scripts/verify_evidence.py
python3 -B -I scripts/reproduce.py
python3 -B -I reviews/article/replay.py
```

The commands do not invoke Lean. The archived build used Lean 4.19.0 with the upstream [#8060 fix](https://github.com/leanprover/lean4/pull/8060). The separate replay in an initially empty Lean kernel has no complete pass on record yet. See [build records](reviews/fresh/README.md), [manuscript revisions](reviews/article/README.md) and [typesetting](paper/README.md).

This preprint has not undergone independent peer review. GPT assisted with the mathematics, writing and formalization. [Robert Barritz’s original certificate data](finite/README.md) through dimension 52 retain their CC0 terms. The original code uses PolyForm Noncommercial 1.0.0, and the manuscript and original documentation use CC BY-NC 4.0.

[Citation](CITATION.cff) · [Credits and sources](NOTICE.md) · [Licenses](LICENSE) · [Corrections](CONTRIBUTING.md)
