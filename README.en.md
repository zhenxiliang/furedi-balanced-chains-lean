# Balanced minimum chain partitions of the Boolean lattice

**GPT, 甄喜亮, 胡涵** · Research manuscript for review · 14 December 2026 · [中文](README.md)

[Paper in Chinese](paper/chains.pdf) · [Lean theorem](lean/Furedi.lean) · [Independent specification](reviews/source/Statement26.lean) · [Verification](reviews/fresh/README.md)

The manuscript gives a proposed solution to [Füredi’s conjecture](https://people.math.ethz.ch/~sudakovb/uniform-chain-decompositions.pdf#page=2). Write $W=\binom{n}{\lfloor n/2\rfloor}$ and $2^n=kW+r$ with $0\le r<W$. For every $n\ge 0$, the formal statement partitions all subsets of an $n$-element set into $W$ chains under inclusion. Exactly $r$ chains have $k+1$ members, and all others have $k$. Chains may skip ranks. The middle layer forces the minimum number of chains.

For odd $n\ge 53$, the construction can extend a prescribed inclusion matching between the two middle levels. The general Griggs problem of arbitrary admissible length profiles is outside this claim.

## How to review

Start with the quantifiers in [Furedi.furedi](lean/Furedi.lean) and [Verify26.confirm](reviews/source/Statement26.lean). In the repository root, run these offline checks with Python 3.9 or later.

```sh
python3 -B -I scripts/verify_snapshot.py
python3 -B -I scripts/reproduce.py
python3 -B -I reviews/article/replay.py
```

These check archived records, regenerate 545 data modules and repeat numerical tests. The archived Lean build used 4.19.0 with the upstream [#8060 fix](https://github.com/leanprover/lean4/pull/8060) applied. The separate full kernel replay is unconfirmed. No independent human peer review or priority determination is claimed.

GPT is the AI system used in this research. See [credits](NOTICE.md), [licenses](LICENSE) and [source data](finite/README.md). Robert Barritz’s original data through dimension 52 retain their CC0 terms.
