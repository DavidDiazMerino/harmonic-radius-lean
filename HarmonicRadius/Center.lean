module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A connected dominating set gives a radius bound. Starting the set
with a triangle saves one vertex in the bound. -/
@[expose] public section
namespace HarmonicRadius
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

inductive Root (G : SimpleGraph V) : Finset V → V → Prop
  | one (x : V) : Root G {x} x
  | join {s t x y} : Root G s x → Root G t y → G.Adj x y →
      Disjoint s t → Root G (s ∪ t) x

variable {s t : Finset V} {x y z : V}
lemma Root.mem (a : Root G s x) : x ∈ s := by
  induction a with
  | one => simp
  | join _ _ _ _ ih _ => exact mem_union_left _ ih

lemma Root.add (a : Root G s x) (hy : y ∈ s) (hz : z ∉ s) (e : G.Adj y z) :
    Root G (insert z s) x := by
  induction a with
  | one =>
    obtain rfl := mem_singleton.mp hy
    rw [← singleton_union, union_comm]
    exact .join (.one _) (.one _) e (by simpa [eq_comm] using hz)
  | @join s t x v a b f d ia ib =>
    simp only [mem_union, not_or] at hz
    rcases mem_union.mp hy with h | h
    · rw [← insert_union]
      exact .join (ia h hz.1) b f (disjoint_insert_left.mpr ⟨hz.2,d⟩)
    · rw [union_comm, ← insert_union, union_comm]
      exact .join a (ib h hz.2) f (disjoint_insert_right.mpr ⟨hz.1,d⟩)

/-- At offset i along a longest downward branch, vertices off that
branch cost at most i plus the number of spare vertices. -/
def Height (G : SimpleGraph V) (s : Finset V) (x : V) (h : ℕ) : Prop :=
  h < #s ∧ (∀ v ∈ s, G.dist x v ≤ h) ∧
  ∀ i ≤ h, ∃ p, G.dist p x ≤ i ∧ ∀ v ∈ s,
    G.dist p v ≤ max (h-i) (#s-1-h+i)

lemma Root.height (a : Root G s x) (g : G.Connected) :
    ∃ h, Height G s x h := by
  induction a with
  | one x =>
    refine ⟨0, by simp, by simp, fun i _ => ⟨x, by simp, by simp⟩⟩
  | @join s t x y _ _ e d ia ib =>
    obtain ⟨h, hs, ax, bx⟩ := ia
    obtain ⟨k, kt, ay, by'⟩ := ib
    have ed := dist_eq_one_iff_adj.mpr e
    have cs := card_union_of_disjoint d
    have far : ∀ v ∈ s ∪ t, G.dist x v ≤ max h (k+1) := by
      intro v hv
      rcases mem_union.mp hv with u | u
      · exact le_max_of_le_left (ax v u)
      · have := g.dist_triangle (u:=x) (v:=y) (w:=v)
        specialize ay v u
        omega
    refine ⟨max h (k+1), by omega, far, ?_⟩
    intro i hi
    by_cases hh : k+1 ≤ h
    · obtain ⟨p,hp,f⟩ := bx i (by omega)
      refine ⟨p,hp,fun v hv => ?_⟩
      rcases mem_union.mp hv with u | u
      · specialize f v u
        omega
      · have := g.dist_triangle (u:=p) (v:=x) (w:=v)
        have := g.dist_triangle (u:=x) (v:=y) (w:=v)
        specialize ay v u
        omega
    · by_cases hi0 : i = 0
      · exact ⟨x, by simp, fun v hv => le_max_of_le_left (by simpa [hi0] using far v hv)⟩
      obtain ⟨p,hp,f⟩ := by' (i-1) (by omega)
      have := g.dist_triangle (u:=p) (v:=y) (w:=x)
      rw [dist_comm (u:=x) (v:=y)] at ed
      refine ⟨p,by omega,fun v hv => ?_⟩
      rcases mem_union.mp hv with u | u
      · have := g.dist_triangle (u:=p) (v:=x) (w:=v)
        specialize ax v u
        omega
      · specialize f v u
        omega

def Dominates (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ v, v ∈ s ∨ ∃ u ∈ s, G.Adj u v

omit [DecidableEq V] in
lemma cover (g : G.Connected) (ds : Dominates G s) {p : V} {k : ℕ}
    (h : ∀ v ∈ s, G.dist p v ≤ k) : G.radius.toNat ≤ k+1 := by
  have he : G.eccent p ≤ (↑(k+1 : ℕ) : ℕ∞) := by
    refine iSup_le fun v => ?_
    rw [← (g p v).coe_dist_eq_edist]
    apply Nat.cast_le.mpr
    rcases ds v with hv | ⟨u,hu,e⟩
    · exact (h v hv).trans (by omega)
    · have := g.dist_triangle (u:=p) (v:=u) (w:=v)
      have := dist_eq_one_iff_adj.mpr e
      specialize h u hu
      omega
  exact ENat.toNat_le_toNat (radius_le_eccent.trans he) (by simp)

lemma Root.radius (a : Root G s x) (g : G.Connected) (ds : Dominates G s) :
    2*G.radius.toNat ≤ #s + 2 := by
  obtain ⟨h,hs,hx,f⟩ := a.height g
  by_cases hu : h ≤ #s/2
  · have := cover g ds hx
    omega
  obtain ⟨p,_,hp⟩ := f (h-#s/2) (by omega)
  have := cover g ds hp
  omega

def TriangleCover (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ a b c x y z, Root G a x ∧ Root G b y ∧ Root G c z ∧
    G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
    (∀ v, v ∈ s ↔ v ∈ a ∨ v ∈ b ∨ v ∈ c) ∧ #a + #b + #c = #s

lemma TriangleCover.add (tc : TriangleCover G s) (hy : y ∈ s) (hz : z ∉ s)
    (e : G.Adj y z) : TriangleCover G (insert z s) := by
  obtain ⟨a,b,c,i,j,k,A,B,C,f,g,h,m,q⟩ := tc
  have hn := mt (m z).mpr hz
  simp only [not_or] at hn
  rw [m] at hy
  rcases hy with u | u | u
  case' inl => refine ⟨_,_,_,_,_,_,A.add u hn.1 e,B,C,f,g,h,?_,?_⟩
  case' inr.inl => refine ⟨_,_,_,_,_,_,A,B.add u hn.2.1 e,C,f,g,h,?_,?_⟩
  case' inr.inr => refine ⟨_,_,_,_,_,_,A,B,C.add u hn.2.2 e,f,g,h,?_,?_⟩
  all_goals first
    | (intro v; simp only [mem_insert,m]; tauto)
    | (simp only [card_insert_of_notMem hz, card_insert_of_notMem hn.1,
        card_insert_of_notMem hn.2.1,card_insert_of_notMem hn.2.2]; omega)

omit [DecidableEq V] in
private lemma tall {a b c : Finset V} {i j k : ℕ} (g : G.Connected)
    (A : Height G a x i) (B : Height G b y j) (C : Height G c z k)
    (f : G.Adj x y) (e : G.Adj x z) (hj : j ≤ i) (hk : k ≤ i) :
    ∃ p, ∀ v, v ∈ a ∨ v ∈ b ∨ v ∈ c →
      G.dist p v ≤ (#a + #b + #c - 1)/2 := by
  obtain ⟨ia,ax,ai⟩ := A
  obtain ⟨jb,by',_⟩ := B
  obtain ⟨kc,cz,_⟩ := C
  obtain ⟨p,hp,H⟩ := ai (i - (#a+#b+#c-1)/2) (by omega)
  refine ⟨p,fun v hv => ?_⟩
  have := g.dist_triangle (u:=p) (v:=x) (w:=v)
  rcases hv with u | u | u
  · specialize H v u
    specialize ax v u
    by_cases h : i ≤ (#a+#b+#c-1)/2 <;> omega
  · have := g.dist_triangle (u:=x) (v:=y) (w:=v)
    have := dist_eq_one_iff_adj.mpr f
    specialize by' v u
    by_cases h : i ≤ (#a+#b+#c-1)/2 <;> omega
  · have := g.dist_triangle (u:=x) (v:=z) (w:=v)
    have := dist_eq_one_iff_adj.mpr e
    specialize cz v u
    by_cases h : i ≤ (#a+#b+#c-1)/2 <;> omega

lemma TriangleCover.radius (tc : TriangleCover G s) (g : G.Connected)
    (ds : Dominates G s) : 2*G.radius.toNat ≤ #s + 1 := by
  obtain ⟨a,b,c,x,y,z,A,B,C,f,e,h,m,q⟩ := tc
  obtain ⟨i,ha⟩ := A.height g
  obtain ⟨j,hb⟩ := B.height g
  obtain ⟨k,hc⟩ := C.height g
  have pos := card_pos.mpr ⟨x,A.mem⟩
  rcases show (j ≤ i ∧ k ≤ i) ∨ (i ≤ j ∧ k ≤ j) ∨ (i ≤ k ∧ j ≤ k) by omega with u | u | u
  · obtain ⟨p,hp⟩ := tall g ha hb hc f e u.1 u.2
    have := cover g ds (p:=p) (fun v hv => hp v ((m v).mp hv))
    omega
  · obtain ⟨p,hp⟩ := tall g hb ha hc f.symm h u.1 u.2
    have := cover g ds (p:=p) (fun v hv => hp v (by rw [m] at hv; tauto))
    omega
  · obtain ⟨p,hp⟩ := tall g hc ha hb e.symm h.symm u.1 u.2
    have := cover g ds (p:=p) (fun v hv => hp v (by rw [m] at hv; tauto))
    omega

end HarmonicRadius
