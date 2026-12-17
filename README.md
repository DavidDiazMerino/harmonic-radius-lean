# A sharp harmonic index bound for graphs of maximum degree three

[![Check proofs](https://github.com/DavidDiazMerino/harmonic-radius-lean/actions/workflows/check.yml/badge.svg)](https://github.com/DavidDiazMerino/harmonic-radius-lean/actions/workflows/check.yml)

[Read the note](NOTE.md) · [Download the three-page PDF](output/pdf/harmonic-radius.pdf) · [Reproduce the search](experiments/)

Ilić [asks in Section 6](https://arxiv.org/pdf/2612.21083#page=10) whether the harmonic index of a connected graph is at least its radius, except for paths of even order at least four. This working note gives a proof for subcubic graphs. It also examines a strict inequality in [Deng, Tang and Zhang, Theorem 3.2](https://doi.org/10.2298/FIL1506369D).

For finite simple connected graphs of maximum degree **exactly three**, Lean 4 verifies the following bound.

$$
H(G) - r \ge \max\left\{\frac{1}{15}, \frac{2(n-2r)-3}{10}\right\}.
$$

The smallest gap is attained by taking a path on $2r$ vertices and adding one leaf to its second vertex, for any $r \ge 2$. The five-vertex example already refutes the strict harmonic inequality as printed. The Randić index is a different quantity.

## What is verified?

The main result is [HarmonicRadius.subcubic](HarmonicRadius/Theorem.lean). It starts with a finite simple connected Mathlib graph, all degrees at most three and some vertex of degree three. Its conclusion uses the rational harmonic index and Mathlib’s radius. Both inequalities and the equivalence for equality are checked end to end.

| File | Role |
| --- | --- |
| [Center](HarmonicRadius/Center.lean) | Bound radius using connected dominating sets and a refinement for triangles. |
| [Growth](HarmonicRadius/Growth.lean) | Grow a dominating set greedily, counting degree-three vertices and leaves. This replaces the earlier appeal to Karpov. |
| [Count](HarmonicRadius/Count.lean) | Sum exact edge contributions and rule out smaller gaps. |
| [Equality](HarmonicRadius/Equality.lean) | Prove equality iff the graph is an odd-order tree with just one cubic vertex and exactly two leaves adjacent to it. |
| [Theorem](HarmonicRadius/Theorem.lean) | Convert integer arithmetic to the original rational inequality. |
| [Witness](HarmonicRadius/Witness.lean) | Separate kernel computation for the five-vertex counterexample in a finite edge-list model. |

[Profile](HarmonicRadius/Profile.lean) preserves an earlier conditional calculation for comparison. The main proof does not import it. The direct computation for the remaining paths and cycles of maximum degree below three is given in the note.

**Status.** AI-assisted working note. No peer review or priority claim. Corrections and earlier references are welcome via issues.

## Reproduce

With Lean 4.37.0 on PATH (or elan respecting the toolchain file), run the following from the repository root.

```sh
./fetch-cache.sh
./verify.sh
```

The first command downloads the relevant dependencies of the pinned Mathlib release. The second builds the library, prints the axioms of seven results and checks three deliberately false variants. The only axioms reported are propext, Classical.choice and Quot.sound.

## Computational checks

With Python 3, a C++17 compiler and nauty installed, run the following. Set GENG to the path of geng if your distribution uses that name.

```sh
./experiments/run.sh 14 > /tmp/harmonic-counts.txt
diff -u experiments/counts.txt /tmp/harmonic-counts.txt
./experiments/degree4.sh 12 > /tmp/degree4.txt
diff -u experiments/degree4.txt /tmp/degree4.txt
```

The [subcubic enumeration](experiments/counts.txt) covers 358,891 connected graphs up to isomorphism through order 14, including 358,865 of maximum degree exactly three. CI repeats this check through order 12.

**Open follow-up.** The [degree-four search](experiments/degree4.txt) tested 7,616,447 connected graphs of maximum degree exactly four through order 12. The least gap observed was 1/5. Every tie was an even-order tree with a degree-four vertex, three arms of length one and one longer arm. The [checker](experiments/degree4.cpp) tests the lower bound and both directions of this proposed equality criterion using exact integer arithmetic. This is finite evidence only.

To regenerate the PDF from the note, run `python3 render.py` with ReportLab and DejaVu fonts available.
