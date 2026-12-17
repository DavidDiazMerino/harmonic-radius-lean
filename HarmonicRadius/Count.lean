module

public import HarmonicRadius.Growth

@[expose] public section
namespace HarmonicRadius
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every undirected edge contributes twice. On subcubic graphs the
denominators divide 120, so this is exactly 120 times the harmonic index. -/
def darts (f : V → V → ℕ) := ∑ x, ∑ y ∈ G.neighborFinset x, f x y
def H120 := darts G fun x y => 120 / (G.degree x + G.degree y)
def B := branches G univ
def links := ∑ x ∈ B G, cubicNbr G x
def tips := ∑ x ∈ leaves G, cubicNbr G x

variable {G} {x y : V}

structure Three (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  conn : G.Connected
  cap : ∀ v, G.degree v ≤ 3
  has : ∃ v, G.degree v = 3

lemma Three.pos (h : Three G) (v : V) : 0 < G.degree v := by
  obtain ⟨w,d⟩ := h.has
  by_cases hv : v = w
  · rw [hv,d]; decide
  obtain ⟨i,hi,j,hj,e⟩ := boundary h.conn (singleton_nonempty v)
    (fun eq => hv (by have hw : w ∈ ({v} : Finset V) := eq.symm ▸ mem_univ w
                      exact (mem_singleton.mp hw).symm))
  obtain rfl := mem_singleton.mp hi
  rw [← card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨j,nbr.mpr e⟩

omit [DecidableEq V] in
lemma onlyNbr (d : G.degree x = 1) (e : G.Adj x y) : G.neighborFinset x = {y} := by
  apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr (nbr.mpr e)) ?_).symm
  simp [d]

lemma Three.notPair (h : Three G) (e : G.Adj x y) (dx : G.degree x = 1)
    (dy : G.degree y = 1) : False := by
  obtain ⟨w,d⟩ := h.has
  have hn : ({x,y} : Finset V) ≠ univ := by
    intro he
    have hw : w ∈ ({x,y} : Finset V) := he.symm ▸ mem_univ w
    simp at hw
    rcases hw with rfl | rfl <;> omega
  obtain ⟨i,hi,j,hj,f⟩ := boundary h.conn (insert_nonempty _ _) hn
  have hh := nbr.mpr f
  simp at hi
  rcases hi with rfl | rfl
  · rw [onlyNbr dx e] at hh
    exact hj (mem_insert_of_mem hh)
  · rw [onlyNbr dy e.symm] at hh
    exact hj (mem_insert.mpr (.inl (mem_singleton.mp hh)))

lemma Three.parity (h : Three G) :
    (#(leaves G) + #(B G)) % 2 = 0 := by
  have hsum : ∑ v, (G.degree v + (if G.degree v = 1 then 1 else 0)) =
      ∑ v, (2 + if G.degree v = 3 then 1 else 0) := by
    apply sum_congr rfl
    intro v _
    have := h.cap v
    have := h.pos v
    split_ifs <;> omega
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_boole,Nat.cast_id,
    sum_const,smul_eq_mul] at hsum
  unfold B branches leaves
  omega

omit [DecidableEq V] in
lemma tips_le : tips G ≤ #(leaves G) := by
  unfold tips
  calc
    _ ≤ ∑ _x ∈ leaves G, 1 := by
      apply sum_le_sum
      intro x hx
      have h := (mem_filter.mp hx).2
      exact (card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree,h])
    _ = _ := by simp

omit [DecidableEq V] in
lemma cubic_lt (dx : G.degree x = 3) : cubicNbr G x < #(B G) := by
  apply card_lt_card
  exact ⟨filter_subset_filter _ (subset_univ _),fun sb =>
    G.notMem_neighborFinset_self x (mem_filter.mp (sb (mem_filter.mpr ⟨mem_univ _,dx⟩))).1⟩

omit [DecidableEq V] in
lemma darts_flip (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℕ) :
    (darts G fun x y => f y x) = darts G f := by
  simp only [darts, neighborFinset_eq_filter,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

def cost (i j : ℕ) := (if i = 1 then 5 + 4 * (if j = 3 then 1 else 0) else 0) +
  (if i = 3 then 1 else 0)
def both (i j : ℕ) := if i = 3 then (if j = 3 then 1 else 0) else 0

lemma edge_eq (i j : ℕ) (a : 1 ≤ i) (b : i ≤ 3) (c : 1 ≤ j) (d : j ≤ 3)
    (e : i = 1 → j = 1 → False) :
    120 / (i+j) + (cost i j + cost j i) =
    (30/i + 30/j) + (both i j + both j i) := by
  rcases show i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl|rfl|rfl <;>
    rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl <;>
    first | decide | exact (e rfl rfl).elim

omit [DecidableEq V] in
lemma cost_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (darts G fun x y => cost (G.degree x) (G.degree y)) =
      5*#(leaves G) + 4*tips G + 3*#(B G) := by
  unfold darts tips B branches leaves
  rw [card_filter,card_filter,sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold cost cubicNbr branches
  rw [card_filter]
  by_cases h : G.degree v = 1
  · simp [h,sum_add_distrib,← sum_filter,Nat.mul_comm]
  by_cases k : G.degree v = 3
  · simp [k]
  simp [h,k]

omit [DecidableEq V] in
lemma both_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (darts G fun x y => both (G.degree x) (G.degree y)) = links G := by
  unfold darts links B branches
  rw [sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases h : G.degree v = 3 <;> simp [both,h,cubicNbr,branches]

lemma Three.count (h : Three G) :
    H120 G + 10*#(leaves G) + 8*tips G + 6*#(B G) =
      60*Fintype.card V + 2*links G := by
  have unit : (darts G fun x _ => 30 / G.degree x) = 30*Fintype.card V := by
    unfold darts
    rw [sum_const_nat (m:=30),card_univ,Nat.mul_comm]
    intro x _
    have := h.pos x
    have := h.cap x
    rcases show G.degree x = 1 ∨ G.degree x = 2 ∨ G.degree x = 3 by omega with a|a|a <;> simp [a]
  have rev := darts_flip G (fun x _ => 30 / G.degree x)
  have co := darts_flip G (fun x y => cost (G.degree x) (G.degree y))
  have bo := darts_flip G (fun x y => both (G.degree x) (G.degree y))
  have total : (darts G fun x y => 120 / (G.degree x + G.degree y) +
      (cost (G.degree x) (G.degree y) + cost (G.degree y) (G.degree x))) =
      darts G fun x y => (30/G.degree x + 30/G.degree y) +
      (both (G.degree x) (G.degree y) + both (G.degree y) (G.degree x)) := by
    apply sum_congr rfl
    intro x _
    refine sum_congr rfl fun y hy => edge_eq _ _ (h.pos x) (h.cap x) (h.pos y) (h.cap y)
      (h.notPair (nbr.mp hy))
  have ce := cost_eq G
  have be := both_eq G
  unfold H120
  unfold darts at *
  simp only [sum_add_distrib] at total
  dsimp only at *
  omega

def buds (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x).filter (fun v => G.degree v = 1)

omit [DecidableEq V] in
lemma uniqueTips (u : B G = {x}) : tips G = #(buds G x) ∧ links G = 0 := by
  have eq : ∀ y, cubicNbr G y = if G.Adj x y then 1 else 0 := by
    intro y
    have e : branches G (G.neighborFinset y) = (B G).filter (G.Adj y) := by
      ext w
      simp [B,branches,and_comm]
    unfold cubicNbr
    rw [e,u]
    by_cases h : G.Adj x y
    · simp [h,h.symm,filter_singleton]
    · have h' : ¬ G.Adj y x := fun a => h a.symm
      simp [h,h',filter_singleton]
  constructor
  · simp only [tips,eq,sum_boole,Nat.cast_id]
    congr 1
    ext v
    simp [leaves,buds,and_comm]
  · simp [links,u,eq]

lemma Three.buds_le (h : Three G) (d : G.degree x = 3)
    (odd : Fintype.card V % 2 = 1) : #(buds G x) ≤ 2 := by
  by_contra! h3
  have eq : buds G x = G.neighborFinset x :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_neighborFinset_eq_degree,d]; omega)
  let s := insert x (G.neighborFinset x)
  have size : #s = 4 := by simp [s,d]
  have ne : s ≠ univ := by
    intro he
    rw [he,card_univ] at size
    omega
  obtain ⟨i,hi,j,hj,f⟩ := boundary h.conn (insert_nonempty _ _) ne
  rcases mem_insert.mp hi with rfl | he
  · exact hj (mem_insert_of_mem (nbr.mpr f))
  have di := (mem_filter.mp (show i ∈ buds G x by rw [eq]; exact he)).2
  have jx := nbr.mpr f
  rw [onlyNbr di (nbr.mp he).symm] at jx
  exact hj (mem_insert.mpr (.inl (mem_singleton.mp jx)))

lemma triangle_of_three (h : Three G) (t : #(B G) = 3)
    (m : ∀ v ∈ B G, 2 ≤ cubicNbr G v) :
    2*G.radius.toNat + #(leaves G) ≤ Fintype.card V + 1 := by
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp t
  have bi : i ∈ B G := by simp [eq]
  have bj : j ∈ B G := by simp [eq]
  have bk : k ∈ B G := by simp [eq]
  have pair : ∀ a ∈ B G, ∀ b ∈ B G, a ≠ b → G.Adj a b := by
    intro a ha b hb ab
    have e : branches G (G.neighborFinset a) = (B G).erase a := by
      apply eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨hw1,hw2⟩ := mem_filter.mp hw
        exact mem_erase.mpr ⟨(nbr.mp hw1).ne.symm,mem_filter.mpr ⟨mem_univ _,hw2⟩⟩
      rw [card_erase_of_mem ha,t]
      exact m a ha
    have hh : b ∈ branches G (G.neighborFinset a) := by
      rw [e]
      exact mem_erase.mpr ⟨ab.symm,hb⟩
    exact nbr.mp (mem_filter.mp hh).1
  exact triBound h.conn (mem_filter.mp bi).2 (mem_filter.mp bj).2 (mem_filter.mp bk).2
    (pair _ bi _ bj ij) (pair _ bi _ bk ik) (pair _ bj _ bk jk)

lemma arithmetic (n r l t p a m H : ℕ)
    (hr : 2*r+1 ≤ n) (hl : 2*r+l ≤ n+2) (ht : t+l+8*r ≤ 4*n+m)
    (hp : p ≤ l) (odd : (l+t)%2 = 0)
    (cnt : H + 10*l + 8*p + 6*t = 60*n + 2*a)
    (mm : m < t) (cap : m ≤ 3) (ha : m*t ≤ a)
    (star : t = 1 → n%2 = 1 → p ≤ 2)
    (tri : t = 3 → 2 ≤ m → 2*r+l ≤ n+1) :
    120*r + 8 ≤ H ∧ 120*r + 24*(n-2*r) ≤ H + 36 ∧
    (H = 120*r + 8 → t = 1 ∧ p = 2 ∧ l = 3 ∧ n = 2*r+1) := by
  rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega with rfl|rfl|rfl|rfl <;>
    (try simp only [zero_mul,one_mul] at ha) <;> omega

theorem Three.bounds (h : Three G) :
    120*G.radius.toNat + 8 ≤ H120 G ∧
    120*G.radius.toNat + 24*(Fintype.card V-2*G.radius.toNat) ≤ H120 G + 36 ∧
    (H120 G = 120*G.radius.toNat + 8 →
      #(B G) = 1 ∧ tips G = 2 ∧ #(leaves G) = 3 ∧ Fintype.card V = 2*G.radius.toNat+1) := by
  obtain ⟨w,d⟩ := h.has
  obtain ⟨x,hx,minx⟩ := exists_min_image (B G) (cubicNbr G) ⟨w,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  have dx := (mem_filter.mp hx).2
  obtain ⟨hr,hl,ht⟩ := growStar h.conn dx
  have cap : cubicNbr G x ≤ 3 := (card_filter_le _ _).trans (by simp [dx])
  have ha : cubicNbr G x * #(B G) ≤ links G := by
    simpa [Nat.mul_comm,links] using sum_le_sum minx
  refine arithmetic _ _ _ _ _ _ _ _ hr hl ht tips_le h.parity h.count (cubic_lt dx) cap ha ?_ ?_
  · intro one odd
    obtain ⟨y,hy⟩ := card_eq_one.mp one
    have dy : G.degree y = 3 := (mem_filter.mp (show y ∈ B G by simp [hy])).2
    rw [(uniqueTips hy).1]
    exact h.buds_le dy odd
  · exact fun t m => triangle_of_three h t fun v hv => m.trans (minx v hv)

end HarmonicRadius
