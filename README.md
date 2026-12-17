# A sharp harmonic index bound for graphs of maximum degree three

[![Check proofs](https://github.com/DavidDiazMerino/harmonic-radius-lean/actions/workflows/check.yml/badge.svg)](https://github.com/DavidDiazMerino/harmonic-radius-lean/actions/workflows/check.yml)

[Read the note](NOTE.md) · [Download the three-page PDF](output/pdf/harmonic-radius.pdf) · [Reproduce the search](experiments/)

Ilić [asks in Section 6](https://arxiv.org/pdf/2612.21083#page=10) whether the harmonic index of a connected graph is at least its radius, except for paths of even order at least four. This working note gives a proof for subcubic graphs. It also examines a strict inequality in [Deng, Tang and Zhang, Theorem 3.2](https://doi.org/10.2298/FIL1506369D).

For finite simple connected graphs of maximum degree **exactly three**, the proposed bound is

$$
H(G) - r \ge \max\left\{\frac{1}{15}, \frac{2(n-2r)-3}{10}\right\}.
$$

The smallest gap is attained by taking a path on $2r$ vertices and adding one leaf to its second vertex, for any $r \ge 2$. The five-vertex example already refutes the strict harmonic inequality as printed. The Randić index is a different quantity.

## What is verified?

| Claim | Evidence |
| --- | --- |
| The explicit graph is a branching tree with radius 2 and harmonic index 31/15 | [Lean kernel computation and refutation](HarmonicRadius/Witness.lean) using a finite edge-list model |
| The counting conditions imply the bounds and the equality profile | [Lean theorems](HarmonicRadius/Profile.lean) over natural numbers, with all conditions explicit |
| Every graph in the class meets those conditions, and the equality profile determines the tree | [Written proof](NOTE.md), including [Karpov’s spanning-tree theorem](https://arxiv.org/abs/1205.5163). This step still needs formalization. |
| Finite check through order 14 | [358,891 connected subcubic graphs](experiments/counts.txt) up to isomorphism, including 358,865 of maximum degree exactly three |

**Status.** AI-assisted working note. No peer review or priority claim. Results for larger maximum degree are outside its scope. The model assistance and antecedents are described in the note. Corrections and earlier references are welcome via issues.

## Reproduce

With Lean 4.37.0 on PATH (or elan respecting the toolchain file), run these commands from the repository root.

```sh
./verify.sh
```

This builds the library from Lean’s standard distribution, prints the axioms of all six results, and checks that two intentionally incorrect variants fail. There are no Mathlib or external theorem dependencies in the Lean code. The graph arguments listed above remain outside it.

With Python 3 and nauty installed, run the following to reproduce the enumeration. Set GENG to the path of geng if your distribution uses that name.

```sh
./experiments/run.sh 14 > /tmp/harmonic-counts.txt
diff -u experiments/counts.txt /tmp/harmonic-counts.txt
```

The Python checker reads graph6, computes eccentricities by breadth-first search, and scales H by 60 for exact integer comparisons. It checks both structural restrictions in Section 4, both lower bounds and the shape of every equality case. CI repeats the search through order 12. To regenerate the PDF, run `python3 render.py` with ReportLab and DejaVu fonts available.

## Finding another problem

1. Read the questions at the end of a recent paper. Extract a single quantified statement, including degenerate cases and exceptions.
2. Search by equivalent formulations and extremal examples. A bound for fixed diameter can imply a bound phrased in terms of radius.
3. Enumerate small cases using exact arithmetic. Save minimal counterexamples, all ties and the smallest positive gaps.
4. Isolate a proof obligation that Lean can express. A concrete witness can be checked directly. For an infinite family, identify the structural lemmas and the algebra they feed into.
5. Check every assumption against the original problem, inspect axioms and mutate the conclusion. Record which steps still rely on written arguments.
6. Publish code, sources, unsuccessful checks and limitations alongside the result. Independent review and a priority search are separate tasks.

A concrete follow-up is to test how the deficit argument changes for maximum degree four. The extra edge types change the weights and the leaf estimate. Look first for a counterexample to the same constant before trying to prove a generalization.
