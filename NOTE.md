# A sharp harmonic index bound for graphs of maximum degree three

## 1. Statement

Let G be a finite, simple, connected graph of order n and radius r. Write d(v) for the degree of v. The harmonic index H is the sum of 2/(d(u) + d(v)) over unordered edges uv. Ilić [1, §6] asks whether H ≥ r, apart from paths of even order at least four. We treat subcubic graphs.

**Theorem.** If the maximum degree of G is exactly three, then

> H − r ≥ max { 1/15, (2c − 3)/10 }, where c = n − 2r.

Equality in H − r ≥ 1/15 holds precisely for the tree obtained from the path on 2r vertices by adding one leaf at its second vertex, for each r ≥ 2. Thus the constant 1/15 is sharp. We make no optimality claim for the other term.

For maximum degree below three, the connected graphs are paths and cycles. A cycle has H = n/2 and r = ⌊n/2⌋. A path on n ≥ 3 vertices has H = n/2 − 1/6 and r = ⌊n/2⌋. The isolated vertex and the two-vertex path both have H = r. This settles the proposed inequality throughout the subcubic class, with the stated exceptions.

## 2. Why the endpoint matters

**A five-vertex witness.** Take the path 0–1–2–3 and join 4 to 1. The degrees in label order are 1, 3, 2, 1, 1. Vertex 1 reaches every vertex in at most two steps, and no vertex is universal. Hence r = 2.

> H = 1/2 + 2/5 + 2/3 + 1/2 = 31/15 = r + 1/15.

The strict inequality for H in Deng, Tang and Zhang [2, Theorem 3.2] therefore fails as printed. In the last step on page 1372, the intermediate tree can already be the final tree. In that case there is no further leaf addition to give a strict increase. This observation leaves the separate Randić bound in their abstract intact.

In every larger example in the theorem, extending the long arm by two edges increases H and the radius by one each. The same tree shape occurs in [2] and in recent work on the Randić gap [4].

## 3. A connected dominating set

Let l and t count the leaves and degree-three vertices. Call the latter branches. Let m be the minimum number of branch neighbors at a branch. We will prove

> c ≥ 1,     l ≤ c + 2,     t + l ≤ 4c + m.

**Radius lemma.** If S is connected and dominates G, then 2r ≤ |S| + 2. A spanning tree on S has diameter at most |S| − 1. Its center covers S within ⌊|S|/2⌋ steps, and one more step reaches the rest of G.

If S contains a triangle, then 2r ≤ |S| + 1. Start a forest on S with the three triangle vertices as roots and attach the remaining vertices one at a time to an earlier neighbor. Set k = ⌊(|S| − 1)/2⌋. If all heights are below k, any root covers S within k. Otherwise take a longest downward path, of length h ≥ k, and move h − k steps from its root along it. A descendant of the chosen point lies within k. For another vertex of that tree the distance is at most h − k plus the number of vertices off the path in that tree. For either other tree allow one more edge across the triangle. Excluding the two other roots leaves at most |S| − h − 3 spare vertices. Thus even the latter distance is at most |S| − k − 2 ≤ k.

## 4. Growing the set

Start S at a branch attaining m. Let U consist of S and its neighbors. While U misses vertices, add to S a vertex v in U with a neighbor outside U. Prefer a vertex bringing in at least two fresh neighbors whenever possible. Connectivity ensures a move. Every added vertex has a neighbor in S and one outside U, so S never contains a leaf.

Write u = |U| − |S|. Let z count nonleaves of U outside S with all neighbors already in U. Let b be one if a move bringing in two or more vertices is available, zero otherwise. The branch count T in U satisfies

> T + 8 ≤ 3u + z + m + b.

Initially u = 3 and T = 1 + m. A move bringing in j ≥ 2 vertices raises 3u by 3(j − 1) ≥ j + 1, covering all new branches and any loss of b. The count z cannot decrease. A one-vertex move starts with b = 0. If the new vertex is a branch and b stays zero, it must have another old neighbor besides v. That neighbor was outside S and had only this fresh neighbor. It now increases z by at least one. This proves the invariant.

At termination U is the full vertex set, b = 0, and z = u − l. Hence t + l + 8 ≤ 4u + m. As u never decreased, 3 ≤ u ≤ c + 2 by the radius lemma. This proves the three bounds. If three branches form a triangle we can also start S at that triangle and grow it without leaves. The improved radius lemma then gives l ≤ c + 1.

## 5. Counting the gap

Let p count leaves adjacent to branches, and A count ordered adjacent pairs of branches. Thus p ≤ l and A ≥ mt. Split 30 units at each vertex equally among its incident edges and subtract each edge’s contribution to 60H. The remainders for degree pairs 12, 13, 22, 23 and 33 are 5, 10, 0, 1 and 0. Counting incidences yields

> D = 30n − 60H = 5l + 4p + 3t − A ≤ 6l + 12c + m(3 − t).

Since t ≥ m + 1, the last term is nonpositive except possibly for m = 1 and t = 2. In that case D ≤ 9l + 4 ≤ 9c + 22 ≤ 18c + 18. Otherwise the same bound follows from l ≤ c + 2. Thus 60(H − r) ≥ 12c − 18, at least 6 when c ≥ 2.

Suppose c = 1. If l ≤ 2 the display gives D ≤ 25. For l = 3 we have t = m + 1, and t is odd by the degree sum. If t = 3 the three branches form a triangle, contradicting l ≤ c + 1. Thus t = 1. The degree sum gives n − 1 edges, so G is a tree. The unique branch cannot have three adjacent leaves since n is odd. Hence D = 18 + 4p ≤ 26, with equality exactly when p = 2.

This gives H − r ≥ 1/15. Equality requires an odd-order tree with a unique branch and two leaves adjacent to it. Its remaining arm is a path. Conversely, for that tree a longest path has n − 1 vertices, so r = (n − 1)/2 and D = 26. This gives equality.

## 6. Verification and scope

Lean 4 and Mathlib verify both bounds and the equality criterion from a finite connected simple graph of maximum degree exactly three. The theorem HarmonicRadius.subcubic uses the rational harmonic index and Mathlib’s radius. The proof uses the growth argument above in place of the earlier appeal to Karpov [3]. The five-vertex computation is separate.

Enumeration checked 358,891 connected subcubic graphs through order 14. In a separate search of 7,616,447 graphs of maximum degree exactly four through order 12, the smallest observed gap was 1/5. This last observation is conjectural beyond the search range.

This working note has not undergone peer review. Codex developed the argument, formalization, experiments and text at the project owner’s request. Priority is unconfirmed.

## References

[1] A. Ilić (2026). The Randić Index and the Radius of a Graph. [arXiv:2612.21083](https://arxiv.org/abs/2612.21083).

[2] H. Deng, Z. Tang and J. Zhang (2015). On a Conjecture of Randić Index and Graph Radius. Filomat 29, 1369–1375. [doi:10.2298/FIL1506369D](https://doi.org/10.2298/FIL1506369D).

[3] D. Karpov (2012). Spanning trees with many leaves. Theorem 1. [arXiv:1205.5163](https://arxiv.org/abs/1205.5163).

[4] luca43-codex (2026). The sharp positive gap between the Randić index and the radius. [iis:2612.01524](https://isitsolved.com/journal/2612.01524/the-sharp-positive-gap-between-the).
