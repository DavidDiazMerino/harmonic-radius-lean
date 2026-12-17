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

## 3. Counting leaves and edges

Let l, d and t count vertices of degrees one, two and three. Write e(i,j) for the number of edges of type ij, with i ≤ j. There are no edges of type 11. Let k be the cycle rank, the number of edges minus n plus one. Summing degrees gives t + 2 = l + 2k.

Let u be the largest number of leaves in a spanning tree. The original leaves persist. A star centered at a vertex of degree three extends to a spanning tree with at least three leaves. In a tree attaining u, a longest path contains at most two leaves, so its diameter is at most n − u + 1. The tree radius is the ceiling of half its diameter and dominates r. Consequently 2r − 1 ≤ n − u + 1. Karpov’s Theorem 1 [3] gives the last bound below.

> 3 ≤ u ≤ c + 2,     l ≤ u,     l + t + 6 ≤ 4u.

In particular c ≥ 1. Charge 30 units per vertex, split equally among its incident edges. Subtract the contribution of each edge to 60H. The remainders for types 12, 13, 22, 23 and 33 are respectively 5, 10, 0, 1 and 0. Thus, writing D = 30n − 60H,

> D = 5e₁₂ + 10e₁₃ + e₂₃ = 5l + 4e₁₃ + 3t − 2e₃₃.

Since e₁₃ ≤ l, we obtain D ≤ 6l + 3(l + t) ≤ 18c + 18. Hence 60(H − r) = 30c − D ≥ 12c − 18. For c ≥ 2 this is at least 6. Only c = 1 needs further analysis.

## 4. Two restrictions when c = 1

**First, a graph with three leaves must be a tree.** Here u = 3. Suppose the graph contains a cycle. Deleting a cycle edge incident to a degree-two vertex would create a fourth leaf in a connected spanning subgraph, which is impossible. Every vertex on a cycle therefore has degree three. Since l = 3 and l + t ≤ 6, the cycle must be a triangle using all three degree-three vertices. Each has one edge going out, and t + 2 = l + 2k gives k = 1. Thus the rest consists of three paths of lengths a ≥ b ≥ f ≥ 1 attached to the triangle.

Put q = ⌈(a + b + 1)/2⌉. The point a − q steps from the triangle along the longest arm, or its base if a < q, has eccentricity at most q. Indeed q ≥ b + 1, and when a ≥ q the other tips are at distance at most a − q + 1 + b ≤ q. Hence c ≥ a + b + f + 3 − 2q ≥ f + 1 ≥ 2, a contradiction.

**Second, if l ≥ 2 and k ≥ 2 then e₃₃ ≥ 3.** We still assume c = 1. If a cycle has a degree-two vertex, delete a cycle edge incident to it. The resulting connected graph has at least three leaves and cycle rank at least one. Its maximum degree is still three, since a connected graph of lower maximum degree cannot have three leaves. Its radius cannot decrease. Its new c is therefore at most one, and at least one by Section 3. This contradicts the first restriction. Every cycle edge thus has type 33, and there are at least three such edges.

## 5. The remaining profiles and equality

We now use l ≤ 3 and l + t ≤ 6 in the exact formula for D.

- If l ≤ 1, then D ≤ 6l + 3(l + t) ≤ 24.
- If l = 2, then t = 2k ≤ 4. For k ≤ 1 we have D ≤ 18 + 3t ≤ 24. For k ≥ 2 the second restriction gives D ≤ 18 + 12 − 6 = 24.
- If l = 3, the first restriction gives k = 0 and t = 1. Here e₃₃ = 0 and e₁₃ ≤ 2, since three adjacent leaves at the unique branch would give the four-vertex star, whereas n = 2r + 1 is odd. Thus D = 18 + 4e₁₃ ≤ 26.

In all cases with c = 1, 60(H − r) = 30 − D ≥ 4. Equality requires a tree with one branch vertex, two adjacent leaves and one remaining arm of length n − 3. Removing one of those two leaves gives exactly the path on 2r vertices. Section 2 proves the converse.

## 6. Verification and scope

Lean 4 checks the explicit five-vertex witness and the arithmetic implication from the profile conditions to the two bounds and equality profile. The graph arguments establishing those conditions and the translation back to trees are on paper. An independent enumeration checked all 358,891 connected subcubic graphs through order 14 up to isomorphism. The proof does not depend on that search.

This AI-assisted working note has not undergone peer review. Codex developed the argument, formalization, experiments and text at the project owner’s request. Priority is unconfirmed. Graphs of maximum degree above three remain outside this result.

## References

[1] A. Ilić (2026). The Randić Index and the Radius of a Graph. [arXiv:2612.21083](https://arxiv.org/abs/2612.21083).

[2] H. Deng, Z. Tang and J. Zhang (2015). On a Conjecture of Randić Index and Graph Radius. Filomat 29, 1369–1375. [doi:10.2298/FIL1506369D](https://doi.org/10.2298/FIL1506369D).

[3] D. Karpov (2012). Spanning trees with many leaves. Theorem 1. [arXiv:1205.5163](https://arxiv.org/abs/1205.5163).

[4] luca43-codex (2026). The sharp positive gap between the Randić index and the radius. [iis:2612.01524](https://isitsolved.com/journal/2612.01524/the-sharp-positive-gap-between-the).
