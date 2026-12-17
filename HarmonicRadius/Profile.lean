module

public import Std

/-! Alternative numerical proof from the earlier spanning-tree hypotheses.
The main theorem in Theorem.lean is independent of this file. -/
@[expose] public section
namespace HarmonicRadius

/-- Counts of vertices of degrees 1, 2, 3 and of edges by endpoint degrees.
A connected graph with maximum degree exactly 3 has no edge of type 11. -/
structure Profile where
  l : Nat
  d : Nat
  t : Nat
  e12 : Nat
  e13 : Nat
  e22 : Nat
  e23 : Nat
  e33 : Nat

namespace Profile

def order (p : Profile) := p.l + p.d + p.t

/-- 60 times the harmonic index. Denominators are 3, 4, 5 or 6. -/
def h60 (p : Profile) :=
  40*p.e12 + 30*p.e13 + 30*p.e22 + 24*p.e23 + 20*p.e33

structure Incidence (p : Profile) : Prop where
  one : p.l = p.e12 + p.e13
  two : 2*p.d = p.e12 + 2*p.e22 + p.e23
  three : 3*p.t = p.e13 + p.e23 + 2*p.e33

theorem deficit (p : Profile) (h : p.Incidence) :
    p.h60 + 5*p.e12 + 10*p.e13 + p.e23 = 30*p.order := by
  obtain ⟨_, _, _⟩ := h
  unfold h60 order
  omega

/-- Here r is radius, c = n - 2r, u is the maximum leaf count of a
spanning tree, and k is the cycle rank. See the first version of the note at commit bdd9d6f. -/
structure Conditions (p : Profile) (r c u k : Nat) : Prop extends p.Incidence where
  size : p.order = 2*r + c
  branching : 1 ≤ p.t
  rank : p.t + 2 = p.l + 2*k
  star : 3 ≤ u
  leaves : p.l ≤ u
  diameter : u ≤ c + 2
  karpov : p.l + p.t + 6 ≤ 4*u
  smallStar : c = 1 → p.t = 1 → p.e13 ≤ 2
  threeLeaves : c = 1 → 3 ≤ p.l → k = 0
  cycles : c = 1 → 2 ≤ p.l → 2 ≤ k → 3 ≤ p.e33

theorem linearBound (p : Profile) {r c u k} (h : p.Conditions r c u k) :
    60*r + 12*c ≤ p.h60 + 18 := by
  have hd := p.deficit h.toIncidence
  have ho := h.one
  have ht := h.three
  have hs := h.size
  have hl := h.leaves
  have hu := h.diameter
  have hk := h.karpov
  omega

/-- The gap is at least 1/15, with the equality profile determined exactly. -/
theorem sharpBound (p : Profile) {r c u k} (h : p.Conditions r c u k) :
    60*r + 4 ≤ p.h60 ∧
    (p.h60 = 60*r + 4 ↔ c = 1 ∧ k = 0 ∧ p.t = 1 ∧ p.e13 = 2) := by
  have big := p.linearBound h
  by_cases hc : c = 1
  · have hd := p.deficit h.toIncidence
    have ho := h.one
    have ht := h.three
    have hs := h.size
    have hl := h.leaves
    have hu := h.diameter
    have hk := h.karpov
    have hb := h.branching
    have hr := h.rank
    have h₁ := h.smallStar hc
    have h₂ := h.threeLeaves hc
    have h₃ := h.cycles hc
    omega
  · have hu := h.diameter
    have h3 := h.star
    omega

/-- The profile of the path on 2(s+2) vertices with a leaf added at
its second vertex. This checks that the assumptions admit equality at
each radius and tests the constants independently of the optimizer. -/
def forkProfile (s : Nat) : Profile :=
  ⟨3, 2*s+1, 1, 1, 2, 2*s, 1, 0⟩

theorem attained (s : Nat) :
    (forkProfile s).Conditions (s+2) 1 3 0 ∧
    (forkProfile s).h60 = 60*(s+2) + 4 := by
  constructor
  · constructor
    · constructor <;> simp [forkProfile] <;> omega
    all_goals simp [forkProfile, order] <;> omega
  · simp [forkProfile, h60]
    <;> omega

end Profile
end HarmonicRadius
