module

public import HarmonicRadius.Equality
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace HarmonicRadius
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every edge occurs in both orientations, each with half its weight. -/
def harmonicIndex : ℚ :=
  ∑ v, ∑ w ∈ G.neighborFinset v, (1 : ℚ) / (G.degree v + (G.degree w : ℚ))

variable {G}
lemma Three.scale (h : Three G) : (H120 G : ℚ) = 120 * harmonicIndex G := by
  unfold H120 darts harmonicIndex
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  have a := h.pos v
  have b := h.pos w
  have c := h.cap v
  have d := h.cap w
  rcases show G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 by omega with i|i|i <;>
    rcases show G.degree w = 1 ∨ G.degree w = 2 ∨ G.degree w = 3 by omega with j|j|j <;>
    norm_num [i,j]

/-- End-to-end theorem. No assumptions on counts, spanning trees or
profiles. The radius is Mathlib's graph radius, finite by connectivity. -/
theorem subcubic (g : G.Connected) (cap : ∀ v, G.degree v ≤ 3)
    (branch : ∃ v, G.degree v = 3) :
    let r : ℚ := G.radius.toNat
    let gap := harmonicIndex G - r
    1/15 ≤ gap ∧ (2*((Fintype.card V : ℚ) - 2*r)-3)/10 ≤ gap ∧
    (gap = 1/15 ↔ Fork G) := by
  dsimp only
  have h : Three G := ⟨g,cap,branch⟩
  obtain ⟨lo,lin,_⟩ := h.bounds
  obtain ⟨x,dx⟩ := branch
  have n := (growStar g dx).1
  have linear : 120*G.radius.toNat + 24*Fintype.card V ≤
      H120 G + 36 + 48*G.radius.toNat := by omega
  have lo' : 120*(G.radius.toNat : ℚ) + 8 ≤ (H120 G : ℚ) := by exact_mod_cast lo
  have lin' : 120*(G.radius.toNat : ℚ) + 24*(Fintype.card V : ℚ) ≤
      (H120 G : ℚ) + 36 + 48*(G.radius.toNat : ℚ) := by exact_mod_cast linear
  have scale := h.scale
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← h.equality]
  constructor
  · intro eq
    have e : (H120 G : ℚ) = 120*(G.radius.toNat : ℚ) + 8 := by linarith
    exact_mod_cast e
  · intro eq
    have e : (H120 G : ℚ) = 120*(G.radius.toNat : ℚ) + 8 := by exact_mod_cast eq
    linarith

end HarmonicRadius
