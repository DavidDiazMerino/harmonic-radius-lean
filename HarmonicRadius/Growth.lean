module

public import HarmonicRadius.Center

@[expose] public section
namespace HarmonicRadius
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def branches (b : Finset V) := b.filter fun v => G.degree v = 3
def leaves := univ.filter fun v => G.degree v = 1
def spent (s b : Finset V) :=
  b.filter fun v => v ∉ s ∧ G.degree v ≠ 1 ∧ G.neighborFinset v ⊆ b
def Gain (b : Finset V) := ∃ v ∈ b, 2 ≤ #(G.neighborFinset v \ b)
def Around (s b : Finset V) : Prop :=
  ∀ v, v ∈ b ↔ v ∈ s ∨ ∃ u ∈ s, G.Adj u v

variable {G} {s b : Finset V} {v x : V}
omit [DecidableEq V] in
lemma nbr {u w : V} : w ∈ G.neighborFinset u ↔ G.Adj u w := by simp

lemma boundary (g : G.Connected) (h : b.Nonempty) (ne : b ≠ univ) :
    ∃ v ∈ b, ∃ x ∉ b, G.Adj v x := by
  by_contra! no
  apply ne
  obtain ⟨y,hy⟩ := h
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨p⟩ := g x y
  clear ne
  induction p with
  | nil => exact hy
  | cons e _ ih =>
    by_contra bad
    exact no _ (ih hy) _ bad e.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Around.incl (a : Around G s b) : s ⊆ b := fun u h => (a u).mpr (.inl h)

omit [DecidableEq V] in
lemma Around.inner (a : Around G s b) (h : v ∈ s) : G.neighborFinset v ⊆ b :=
  fun _ e => (a _).mpr (.inr ⟨_,h,nbr.mp e⟩)

lemma Around.step (a : Around G s b) (hv : v ∈ b) :
    Around G (insert v s) (b ∪ G.neighborFinset v) := by
  intro u
  simp only [mem_union,mem_neighborFinset,mem_insert]
  constructor
  · rintro (h|e)
    · rcases (a u).mp h with h | ⟨w,hw,e⟩
      · exact .inl (.inr h)
      · exact .inr ⟨_,.inr hw,e⟩
    · exact .inr ⟨v,.inl rfl,e⟩
  · rintro ((rfl|h)|⟨w,rfl|hw,e⟩)
    · exact .inl hv
    · exact .inl (a.incl h)
    · exact .inr e
    · exact .inl ((a u).mpr (.inr ⟨w,hw,e⟩))

omit [DecidableEq V] in
lemma fresh (a : Around G s b) (hv : v ∈ b) (hx : x ∉ b) (e : G.Adj v x) :
    v ∉ s ∧ G.degree v ≠ 1 ∧ ∃ w ∈ s, G.Adj w v := by
  have hn : v ∉ s := fun hs => hx (a.inner hs (nbr.mpr e))
  obtain ⟨w,hw,f⟩ := ((a v).mp hv).resolve_left hn
  refine ⟨hn, ?_, w,hw,f⟩
  have h : 1 < #(G.neighborFinset v) :=
    one_lt_card.mpr ⟨x,nbr.mpr e,w,nbr.mpr f.symm,
      fun he => hx (he.symm ▸ a.incl hw)⟩
  rw [card_neighborFinset_eq_degree] at h
  omega

lemma bonus (a : Around G s b) (hv : v ∈ b) (hx : x ∉ b) (e : G.Adj v x)
    (ng : ¬ Gain G b) (dx : G.degree x = 3) (ng' : ¬ Gain G (b ∪ G.neighborFinset v)) :
    ∃ w ∈ spent G (insert v s) (b ∪ G.neighborFinset v), w ∉ spent G s b := by
  have sub : b ∪ G.neighborFinset v ⊆ insert x b := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · exact mem_insert_of_mem h
    by_cases hw : w ∈ b
    · exact mem_insert_of_mem hw
    have le : #(G.neighborFinset v \ b) ≤ 1 :=
      Nat.le_of_not_gt fun h => ng ⟨v,hv,h⟩
    exact mem_insert.mpr (.inl (card_le_one.mp le w (mem_sdiff.mpr ⟨h,hw⟩)
      x (mem_sdiff.mpr ⟨nbr.mpr e,hx⟩)))
  have two : 1 < #(G.neighborFinset x ∩ (b ∪ G.neighborFinset v)) := by
    have h := card_sdiff_add_card_inter (G.neighborFinset x) (b ∪ G.neighborFinset v)
    rw [card_neighborFinset_eq_degree,dx] at h
    by_contra! h'
    exact ng' ⟨x,mem_union_right _ (nbr.mpr e),by omega⟩
  obtain ⟨w,hw,wn⟩ : ∃ w ∈ G.neighborFinset x ∩ (b ∪ G.neighborFinset v), w ≠ v := by
    obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp two
    by_cases h : i = v
    · exact ⟨j,hj,h ▸ Ne.symm d⟩
    exact ⟨i,hi,h⟩
  obtain ⟨hw1,hw2⟩ := mem_inter.mp hw
  have f := (nbr.mp hw1).symm
  have wb := (mem_insert.mp (sub hw2)).resolve_left f.ne
  obtain ⟨ws,wd,_⟩ := fresh a wb hx f
  refine ⟨w,mem_filter.mpr ⟨hw2,by simp [wn,ws],wd,?_⟩,
    fun h => hx ((mem_filter.mp h).2.2.2 (nbr.mpr f))⟩
  intro i hi
  by_cases ib : i ∈ b
  · exact mem_union_left _ ib
  have le : #(G.neighborFinset w \ b) ≤ 1 :=
    Nat.le_of_not_gt fun h => ng ⟨w,wb,h⟩
  have eq := card_le_one.mp le i (mem_sdiff.mpr ⟨hi,ib⟩)
    x (mem_sdiff.mpr ⟨nbr.mpr f,hx⟩)
  exact eq.symm ▸ mem_union_right b (nbr.mpr e)

open Classical in
noncomputable def credit (G : SimpleGraph V) [DecidableRel G.Adj] (b : Finset V) :=
  if Gain G b then 1 else 0

def Budget (G : SimpleGraph V) [DecidableRel G.Adj] (s b : Finset V) (m : ℕ) :=
  #(branches G b) + 3*#s + 8 ≤ 3*#b + #(spent G s b) + m + credit G b

lemma pay {m : ℕ} (a : Around G s b) (h : Budget G s b m)
    (hv : v ∈ b) (hx : x ∉ b) (e : G.Adj v x)
    (choose : Gain G b → 2 ≤ #(G.neighborFinset v \ b)) :
    Budget G (insert v s) (b ∪ G.neighborFinset v) m := by
  classical
  have vn := (fresh a hv hx e).1
  have sub : spent G s b ⊆ spent G (insert v s) (b ∪ G.neighborFinset v) := by
    intro w hw
    obtain ⟨wb,ws,wd,sub⟩ := mem_filter.mp hw
    have ne : w ≠ v := by
      rintro rfl
      exact hx (sub (nbr.mpr e))
    exact mem_filter.mpr ⟨mem_union_left _ wb,by simp [ws,ne],wd,
      fun i hi => mem_union_left _ (sub hi)⟩
  have sp := card_le_card sub
  have cb := card_union_add_card_inter b (G.neighborFinset v)
  rw [inter_comm] at cb
  have ci := card_sdiff_add_card_inter (G.neighborFinset v) b
  have pos := card_pos.mpr (show (G.neighborFinset v \ b).Nonempty from
    ⟨x,mem_sdiff.mpr ⟨nbr.mpr e,hx⟩⟩)
  have bd : #(branches G (b ∪ G.neighborFinset v)) ≤
      #(branches G b) + #(G.neighborFinset v \ b) := by
    refine le_trans (card_le_card ?_) (card_union_le (branches G b) (G.neighborFinset v \ b))
    intro w hw
    obtain ⟨wb,d⟩ := mem_filter.mp hw
    by_cases h : w ∈ b
    · exact mem_union_left _ (mem_filter.mpr ⟨h,d⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp wb).resolve_left h,h⟩)
  unfold Budget credit at *
  rw [card_insert_of_notMem vn]
  by_cases hg : Gain G b
  · specialize choose hg
    rw [ite_eq_left hg] at h
    omega
  rw [ite_eq_right hg] at h
  by_cases hg' : Gain G (b ∪ G.neighborFinset v)
  · rw [ite_eq_left hg']
    omega
  by_cases dx : G.degree x = 3
  · obtain ⟨w,hw,wn⟩ := bonus a hv hx e hg dx hg'
    have lt := card_lt_card (show spent G s b ⊂ spent G (insert v s) (b ∪ G.neighborFinset v)
      from ⟨sub,fun sb => wn (sb hw)⟩)
    omega
  have no : branches G (b ∪ G.neighborFinset v) ⊆ branches G b := by
    intro w hw
    obtain ⟨wb,d⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨?_,d⟩
    by_contra h'
    have le : #(G.neighborFinset v \ b) ≤ 1 := Nat.le_of_not_gt fun h => hg ⟨v,hv,h⟩
    have eq := card_le_one.mp le w (mem_sdiff.mpr ⟨(mem_union.mp wb).resolve_left h',h'⟩)
      x (mem_sdiff.mpr ⟨nbr.mpr e,hx⟩)
    exact dx (eq ▸ d)
  have := card_le_card no
  omega

lemma grow {s b : Finset V} (g : G.Connected) {m : ℕ} {P : Finset V → Prop}
    (add : ∀ {s : Finset V} {u v}, P s → u ∈ s → v ∉ s → G.Adj u v → P (insert v s))
    (ps : P s) (ne : s.Nonempty) (no : ∀ v ∈ s, G.degree v ≠ 1)
    (a : Around G s b) (h : Budget G s b m) :
    ∃ t, P t ∧ Dominates G t ∧ (∀ v ∈ t, G.degree v ≠ 1) ∧ Budget G t univ m := by
  classical
  by_cases eq : b = univ
  · subst b
    exact ⟨s,ps,fun v => (a v).mp (mem_univ _),no,h⟩
  obtain ⟨v,hv,x,hx,e,c⟩ : ∃ v ∈ b, ∃ x ∉ b, G.Adj v x ∧
      (Gain G b → 2 ≤ #(G.neighborFinset v \ b)) := by
    by_cases q : Gain G b
    · obtain ⟨v,hv,f⟩ := q
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #(G.neighborFinset v \ b))
      exact ⟨v,hv,x,(mem_sdiff.mp hx).2,nbr.mp (mem_sdiff.mp hx).1,fun _ => f⟩
    obtain ⟨v,hv,x,hx,e⟩ := boundary g (ne.mono a.incl) eq
    exact ⟨v,hv,x,hx,e,fun h => (q h).elim⟩
  obtain ⟨vn,vd,w,hw,f⟩ := fresh a hv hx e
  have no' : ∀ y ∈ insert v s, G.degree y ≠ 1 := by
    intro y hy
    rcases mem_insert.mp hy with rfl | u
    · exact vd
    exact no _ u
  exact grow g add (add ps hw vn f) (insert_nonempty _ _) no' (a.step hv) (pay a h hv hx e c)
termination_by Fintype.card V - #s
decreasing_by
  have hh := card_le_univ (insert v s)
  rw [card_insert_of_notMem vn] at hh ⊢
  omega

lemma finish {m : ℕ} (h : Budget G s univ m) (no : ∀ v ∈ s, G.degree v ≠ 1) :
    #s + #(leaves G) ≤ Fintype.card V ∧
    #(branches G univ) + #(leaves G) + 4*#s + 8 ≤ 4*Fintype.card V + m := by
  have dj : Disjoint s (leaves G) :=
    disjoint_left.mpr fun v hv hl => no _ hv (mem_filter.mp hl).2
  have dj' : Disjoint (s ∪ leaves G) (spent G s univ) := by
    refine disjoint_left.mpr fun v hv hh => ?_
    obtain ⟨_,vn,vd,_⟩ := mem_filter.mp hh
    exact (mem_union.mp hv).elim vn (fun hl => vd (mem_filter.mp hl).2)
  have lim := card_le_univ ((s ∪ leaves G) ∪ spent G s univ)
  rw [card_union_of_disjoint dj',card_union_of_disjoint dj] at lim
  have ng : ¬ Gain G univ := by simp [Gain,sdiff_eq_empty_iff_subset.mpr (subset_univ _)]
  unfold Budget credit at h
  rw [ite_eq_right ng,card_univ] at h
  omega

def cubicNbr (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  #(branches G (G.neighborFinset x))

/-- The greedy estimate at each possible starting vertex. -/
theorem growStar (g : G.Connected) (d : G.degree x = 3) :
    2*G.radius.toNat + 1 ≤ Fintype.card V ∧
    2*G.radius.toNat + #(leaves G) ≤ Fintype.card V + 2 ∧
    #(branches G univ) + #(leaves G) + 8*G.radius.toNat ≤
      4*Fintype.card V + cubicNbr G x := by
  let b := insert x (G.neighborFinset x)
  have a : Around G {x} b := by intro v; simp [b]
  have no : ∀ v ∈ ({x} : Finset V), G.degree v ≠ 1 := by simp [d]
  have h : Budget G {x} b (cubicNbr G x) := by
    have cb : #b = 4 := by simp [b,card_insert_of_notMem,d]
    have ct : #(branches G b) = cubicNbr G x + 1 := by
      unfold b cubicNbr branches
      rw [filter_insert,ite_eq_left d,card_insert_of_notMem]
      simp
    unfold Budget
    rw [ct,cb,card_singleton]
    omega
  obtain ⟨s,ps,ds,ns,hs⟩ := grow g (P:=fun t => Root G t x)
    (fun p hw vn f => p.add hw vn f) (.one _) (singleton_nonempty _) no a h
  obtain ⟨hl,ht⟩ := finish hs ns
  have hr := ps.radius g ds
  have u := card_filter_le (G.neighborFinset x) (fun v => G.degree v = 3)
  rw [card_neighborFinset_eq_degree,d] at u
  have lt : cubicNbr G x < #(branches G univ) := by
    apply card_lt_card
    exact ⟨filter_subset_filter _ (subset_univ _),fun sb =>
      G.notMem_neighborFinset_self x (mem_filter.mp (sb (mem_filter.mpr ⟨mem_univ _,d⟩))).1⟩
  omega

lemma triBound {y z : V} (g : G.Connected) (dx : G.degree x = 3)
    (dy : G.degree y = 3) (dz : G.degree z = 3)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    2*G.radius.toNat + #(leaves G) ≤ Fintype.card V + 1 := by
  classical
  let s : Finset V := {x,y,z}
  let b := univ.filter (fun v => v ∈ s ∨ ∃ u ∈ s, G.Adj u v)
  have a : Around G s b := by intro v; simp [b]
  have no : ∀ v ∈ s, G.degree v ≠ 1 := by simp [s,dx,dy,dz]
  have tc : TriangleCover G s := by
    refine ⟨_,_,_,_,_,_,.one x,.one y,.one z,xy,xz,yz,by simp [s],?_⟩
    simp [s,xy.ne,xz.ne,yz.ne]
  have h : Budget G s b (#(branches G b) + 3*#s + 8) := by unfold Budget; omega
  obtain ⟨t,pt,dt,nt,ht⟩ := grow g (P:=TriangleCover G)
    (fun p hw vn f => p.add hw vn f) tc ⟨x,by simp [s]⟩ no a h
  have := pt.radius g dt
  have := (finish ht nt).1
  omega
end HarmonicRadius
