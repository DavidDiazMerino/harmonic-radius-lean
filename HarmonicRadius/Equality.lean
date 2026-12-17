module

public import HarmonicRadius.Count
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
namespace HarmonicRadius
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An odd-order tree with just one cubic vertex and exactly two leaves
next to it. Under the degree cap, the remaining arm is a simple path. -/
def Fork (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsTree ∧ Fintype.card V % 2 = 1 ∧ ∃ x, B G = {x} ∧ #(buds G x) = 2

lemma Three.tree (h : Three G) :
    G.IsTree ↔ #(leaves G) = #(B G) + 2 := by
  have eq : ∑ v, (G.degree v + (if G.degree v = 1 then 1 else 0)) =
      ∑ v, (2 + if G.degree v = 3 then 1 else 0) := by
    apply sum_congr rfl
    intro v _
    have := h.cap v
    have := h.pos v
    split_ifs <;> omega
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_boole,Nat.cast_id,
    sum_const,smul_eq_mul,card_univ,edgeFinset_card] at eq
  rw [isTree_iff_connected_and_card, and_iff_right h.conn,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  unfold leaves B branches
  omega

variable {p x : V}
noncomputable def shell (G : SimpleGraph V) (p x : V) (i : ℕ) :=
  (univ.erase x).filter (fun v => G.dist v p = i)

lemma prev (g : G.Connected) {v : V} {i : ℕ}
    (hx : G.degree x = 1) (px : p ≠ x) (hv : v ∈ shell G p x (i+1)) :
    ∃ w ∈ shell G p x i, G.Adj w v := by
  obtain ⟨_,eq⟩ := mem_filter.mp hv
  obtain ⟨path,len⟩ := g.exists_walk_length_eq_dist v p
  rw [eq] at len
  cases path with
  | nil => simp at len
  | @cons v w p e q =>
    rw [Walk.length_cons] at len
    have d := g.dist_triangle (u:=v) (v:=w) (w:=p)
    have := dist_eq_one_iff_adj.mpr e
    have := dist_le q
    have wp : G.dist w p = i := by omega
    refine ⟨w,mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,wp⟩,e.symm⟩
    rintro rfl
    cases q with
    | nil => exact px rfl
    | cons f tail =>
      have hh := nbr.mpr f
      rw [onlyNbr hx e.symm] at hh
      obtain rfl := mem_singleton.mp hh
      have := dist_le tail
      rw [Walk.length_cons] at len
      omega

/-- Deleting a leaf other than the center leaves a graph of maximum
degree two. At most two remaining vertices occur at each positive distance. -/
lemma shell_le (g : G.Connected) (hx : G.degree x = 1) (px : p ≠ x)
    (lim : ∀ v, #((G.neighborFinset v).erase x) ≤ 2) (i : ℕ) :
    #(shell G p x (i+1)) ≤ 2 := by
  induction i with
  | zero =>
    apply le_trans _ (lim p)
    apply card_le_card
    intro v hv
    obtain ⟨vv,d⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨(mem_erase.mp vv).1,nbr.mpr (dist_eq_one_iff_adj.mp d).symm⟩
  | succ i ih =>
    let nexts := fun v => ((G.neighborFinset v).erase x).filter
      (fun z => G.dist z p = i+2)
    have small : ∀ v ∈ shell G p x (i+1), #(nexts v) ≤ 1 := by
      intro v hv
      obtain ⟨w,hw,e⟩ := prev g hx px hv
      have hn : w ∉ nexts v := fun h =>
        Nat.ne_of_lt (by omega : i < i+2) ((mem_filter.mp hw).2.symm.trans (mem_filter.mp h).2)
      have sub : insert w (nexts v) ⊆ (G.neighborFinset v).erase x := by
        apply insert_subset
        · exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hw).1).1,nbr.mpr e.symm⟩
        exact filter_subset _ _
      have hh := (card_le_card sub).trans (lim v)
      rw [card_insert_of_notMem hn] at hh
      omega
    have sub : shell G p x (i+2) ⊆ (shell G p x (i+1)).biUnion nexts := by
      intro v hv
      obtain ⟨w,hw,e⟩ := prev g hx px hv
      obtain ⟨vv,d⟩ := mem_filter.mp hv
      exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr
        ⟨mem_erase.mpr ⟨(mem_erase.mp vv).1,nbr.mpr e⟩,d⟩⟩
    have hh := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum small))
    exact hh.trans (by simpa using ih)

lemma room (g : G.Connected) (hx : G.degree x = 1) (px : p ≠ x)
    (lim : ∀ v, #((G.neighborFinset v).erase x) ≤ 2) (k : ℕ)
    (ecc : ∀ v, G.dist v p ≤ k) : Fintype.card V ≤ 2*k+2 := by
  have sub : univ ⊆ insert x (insert p ((range k).biUnion fun i => shell G p x (i+1))) := by
    intro v _
    by_cases vx : v = x
    · exact mem_insert.mpr (.inl vx)
    by_cases vp : v = p
    · exact mem_insert_of_mem (mem_insert.mpr (.inl vp))
    have := g.pos_dist_of_ne vp
    have := ecc v
    exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
      ⟨G.dist v p - 1,mem_range.mpr (by omega),mem_filter.mpr
        ⟨mem_erase.mpr ⟨vx,mem_univ _⟩,by omega⟩⟩))
  have sz := card_le_card sub
  rw [card_univ] at sz
  have bound := card_biUnion_le (s:=range k) (t:=fun i => shell G p x (i+1))
  have bb := bound.trans (sum_le_sum (fun i _ => shell_le g hx px lim i))
  simp only [sum_const,card_range,smul_eq_mul] at bb
  have := card_insert_le p ((range k).biUnion fun i => shell G p x (i+1))
  have := card_insert_le x (insert p ((range k).biUnion fun i => shell G p x (i+1)))
  omega

lemma Three.fork_radius (h : Three G) (f : Fork G) :
    Fintype.card V = 2*G.radius.toNat + 1 := by
  obtain ⟨_,odd,b,hb,bd⟩ := f
  have db := (mem_filter.mp (show b ∈ B G by simp [hb])).2
  have := h.conn.nonempty
  obtain ⟨p,hp⟩ := exists_eccent_eq_radius (G:=G)
  obtain ⟨x,hx,px⟩ : ∃ x ∈ buds G b, p ≠ x := by
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(buds G b) by omega)
    by_cases pu : p = u
    · exact ⟨v,hv,pu ▸ uv⟩
    exact ⟨u,hu,pu⟩
  have lim : ∀ v, #((G.neighborFinset v).erase x) ≤ 2 := by
    intro v
    by_cases d : G.degree v = 3
    · have eq : v = b := by
        have vv : v ∈ B G := mem_filter.mpr ⟨mem_univ _,d⟩
        simpa [hb] using vv
      subst v
      rw [card_erase_of_mem (mem_filter.mp hx).1,card_neighborFinset_eq_degree,db]
    · have := h.cap v
      exact (card_le_card (erase_subset _ _)).trans (by rw [card_neighborFinset_eq_degree]; omega)
  have ecc : ∀ v, G.dist v p ≤ G.radius.toNat := by
    intro v
    rw [dist_comm,← hp,← ENat.toNat_natCast (G.dist p v), (h.conn p v).coe_dist_eq_edist]
    exact ENat.toNat_le_toNat edist_le_eccent (hp ▸ radius_ne_top_iff.mpr h.conn)
  have := room h.conn (mem_filter.mp hx).2 px lim _ ecc
  have := (growStar h.conn db).1
  omega

theorem Three.equality (h : Three G) :
    H120 G = 120*G.radius.toNat + 8 ↔ Fork G := by
  constructor
  · intro eq
    obtain ⟨b,t,l,n⟩ := h.bounds.2.2 eq
    obtain ⟨x,hx⟩ := card_eq_one.mp b
    have := (uniqueTips hx).1
    exact ⟨h.tree.mpr (by omega), by omega, x,hx,by omega⟩
  · intro f
    have := h.fork_radius f
    obtain ⟨tr,_,x,hx,dx⟩ := f
    have := h.tree.mp tr
    have := h.count
    have := card_eq_one.mpr (Exists.intro x hx)
    obtain ⟨_,_⟩ := uniqueTips hx
    omega
end HarmonicRadius
