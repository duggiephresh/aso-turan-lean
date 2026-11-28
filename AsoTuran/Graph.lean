import AsoTuran.RealFacts
import Challenge

/-!
# ASO as a sum over ordered pairs, and Lemma M (adding an edge increases ASO)
-/

noncomputable section

open Finset Classical

namespace AsoTuran

variable {V : Type*} [Fintype V]

/-- Degree, as the number of neighbours. -/
def dg (G : SimpleGraph V) (v : V) : ℕ := #(univ.filter (G.Adj v))

/-- Twice the ASO index, as a sum over ordered pairs. -/
def A2 (G : SimpleGraph V) : ℝ := ∑ x, ∑ y, if G.Adj x y then fA (dg G x) (dg G y) else 0

lemma degree_eq_dg (G : SimpleGraph V) (v : V) : G.degree v = dg G v := by
  unfold dg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w; simp

lemma sum_edges_eq (G : SimpleGraph V) (F : V → V → ℝ) (hF : ∀ x y, F x y = F y x) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, fun x y => hF x y⟩ e =
      ∑ x, ∑ y, if G.Adj x y then F x y else 0 := by
  rw [← Finset.sum_product' (f := fun x y => if G.Adj x y then F x y else 0), ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ ×ˢ univ).filter fun p : V × V => G.Adj p.1 p.2)
    (t := G.edgeFinset) (g := fun p => s(p.1, p.2)) (by intro p hp; simpa using hp)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := by simpa using he
    have hfib : (((univ ×ˢ univ).filter fun p : V × V => G.Adj p.1 p.2).filter
        fun p => s(p.1, p.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
        Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro h
        refine ⟨?_, h⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
    rw [hfib, Finset.sum_pair (by
      intro h; simp only [Prod.mk.injEq] at h; exact G.loopless.irrefl a (h.1 ▸ hab))]
    simp only [Sym2.lift_mk]
    rw [hF b a]; ring

lemma aso_eq (G : SimpleGraph V) : aso G = A2 G / 2 := by
  have h := sum_edges_eq G (fun x y => fA (dg G x) (dg G y)) (fun x y => fA_comm _ _)
  unfold aso A2
  rw [← h, mul_div_cancel_left₀ _ (two_ne_zero)]
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.ind with
  | _ a b => simp only [Sym2.lift_mk, fA, degree_eq_dg]

/-! ### Adding an edge -/

/-- `G + uv`. -/
def addE (G : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless.irrefl x h
    · exact huv (h1.symm.trans h2)
    · exact huv (h2.symm.trans h1)⟩

lemma addE_adj (G : SimpleGraph V) {u v : V} (huv : u ≠ v) {x y : V} :
    (addE G u v huv).Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := Iff.rfl

lemma dg_addE (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) (x : V) :
    dg (addE G u v huv) x = dg G x + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  unfold dg
  by_cases hxu : x = u
  · subst hxu
    have : univ.filter ((addE G x v huv).Adj x) = insert v (univ.filter (G.Adj x)) := by
      ext w; simp only [addE_adj, mem_filter, mem_univ, true_and, mem_insert]
      have := huv
      tauto
    rw [this, card_insert_of_notMem (by simpa using hn)]
    simp [huv]
  · by_cases hxv : x = v
    · subst hxv
      have : univ.filter ((addE G u x huv).Adj x) = insert u (univ.filter (G.Adj x)) := by
        ext w; simp only [addE_adj, mem_filter, mem_univ, true_and, mem_insert]
        have := huv
        tauto
      rw [this, card_insert_of_notMem (by simpa using fun h => hn h.symm)]
      simp [hxu]
    · have : univ.filter ((addE G u v huv).Adj x) = univ.filter (G.Adj x) := by
        ext w; simp only [addE_adj, mem_filter, mem_univ, true_and]
        tauto
      rw [this]; simp [hxu, hxv]

lemma dg_pos_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : 1 ≤ dg G x := by
  unfold dg
  exact Finset.card_pos.mpr ⟨y, by simpa using h⟩

/-! ### Lemma M -/

/-- Pointwise lower bound for the change of the ordered-pair sum. -/
def lowB (G : SimpleGraph V) (u v : V) (x y : V) : ℝ :=
  (if x = u ∧ y = v then fA ((dg G u : ℝ) + 1) ((dg G v : ℝ) + 1) else 0)
  + (if x = v ∧ y = u then fA ((dg G u : ℝ) + 1) ((dg G v : ℝ) + 1) else 0)
  + (if x = u ∧ G.Adj u y then -lam (dg G u) else 0)
  + (if y = u ∧ G.Adj x u then -lam (dg G u) else 0)
  + (if x = v ∧ G.Adj v y then -lam (dg G v) else 0)
  + (if y = v ∧ G.Adj x v then -lam (dg G v) else 0)

lemma loss_adj (G : SimpleGraph V) (hP : ∀ x y, G.Adj x y → 3 ≤ dg G x + dg G y) {u w : V}
    (h : G.Adj u w) : -lam (dg G u) ≤ fA ((dg G u : ℝ) + 1) (dg G w) - fA (dg G u) (dg G w) := by
  have := loss_le (dg G u) (dg G w) (dg_pos_of_adj h) (dg_pos_of_adj h.symm) (hP u w h)
  push_cast at this
  linarith

lemma pointwise (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (hP : ∀ x y, G.Adj x y → 3 ≤ dg G x + dg G y) (x y : V) :
    lowB G u v x y ≤
      (if (addE G u v huv).Adj x y then fA (dg (addE G u v huv) x) (dg (addE G u v huv) y) else 0)
        - (if G.Adj x y then fA (dg G x) (dg G y) else 0) := by
  have hvu : v ≠ u := Ne.symm huv
  have hn' : ¬ G.Adj v u := fun h => hn h.symm
  have hd := dg_addE G huv hn
  unfold lowB
  rcases eq_or_ne x u with rfl | hxu
  · rcases eq_or_ne y x with rfl | hyu
    · simp [addE_adj, huv, hvu]
    rcases eq_or_ne y v with rfl | hyv
    · simp [addE_adj, huv, hvu, hn, hd]
    · by_cases ha : G.Adj x y
      · simp [addE_adj, huv, hvu, hyu, hyv, ha, hd]
        have := loss_adj G hP ha
        linarith
      · simp [addE_adj, huv, hvu, hyu, hyv, ha, hd]
  rcases eq_or_ne x v with rfl | hxv
  · rcases eq_or_ne y u with rfl | hyu
    · simp [addE_adj, huv, hvu, hn', hd, fA_comm]
    rcases eq_or_ne y x with rfl | hyv
    · simp [addE_adj, huv, hvu]
    · by_cases ha : G.Adj x y
      · simp [addE_adj, huv, hvu, hyu, hyv, hxu, ha, hd]
        have := loss_adj G hP ha
        linarith
      · simp [addE_adj, huv, hvu, hyu, hyv, hxu, ha, hd]
  rcases eq_or_ne y u with rfl | hyu
  · by_cases ha : G.Adj x y
    · simp [addE_adj, hxu, hxv, huv, hvu, ha, hd]
      have := loss_adj G hP ha.symm
      rw [fA_comm (dg G x : ℝ), fA_comm (dg G x : ℝ)]
      linarith
    · simp [addE_adj, hxu, hxv, huv, hvu, ha, hd]
  rcases eq_or_ne y v with rfl | hyv
  · by_cases ha : G.Adj x y
    · simp [addE_adj, hxu, hxv, huv, hvu, hyu, ha, hd]
      have := loss_adj G hP ha.symm
      rw [fA_comm (dg G x : ℝ), fA_comm (dg G x : ℝ)]
      linarith
    · simp [addE_adj, hxu, hxv, huv, hvu, hyu, ha, hd]
  · simp [addE_adj, hxu, hxv, hyu, hyv, hd]

lemma sum_lowB (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    ∑ x, ∑ y, lowB G u v x y = 2 * fA ((dg G u : ℝ) + 1) ((dg G v : ℝ) + 1)
      - 2 * ((dg G u : ℝ) * lam (dg G u)) - 2 * ((dg G v : ℝ) * lam (dg G v)) := by
  have hvu : v ≠ u := Ne.symm huv
  unfold lowB
  simp only [Finset.sum_add_distrib]
  have e1 : ∀ c : ℝ, ∑ x : V, ∑ y : V, (if x = u ∧ G.Adj u y then c else 0) = (dg G u : ℝ) * c := by
    intro c; simp [ite_and, Finset.sum_ite, dg]
  have e2 : ∀ c : ℝ, ∑ x : V, ∑ y : V, (if y = u ∧ G.Adj x u then c else 0) = (dg G u : ℝ) * c := by
    intro c; rw [Finset.sum_comm]; simp [ite_and, Finset.sum_ite, dg, G.adj_comm]
  have e3 : ∀ c : ℝ, ∑ x : V, ∑ y : V, (if x = v ∧ G.Adj v y then c else 0) = (dg G v : ℝ) * c := by
    intro c; simp [ite_and, Finset.sum_ite, dg]
  have e4 : ∀ c : ℝ, ∑ x : V, ∑ y : V, (if y = v ∧ G.Adj x v then c else 0) = (dg G v : ℝ) * c := by
    intro c; rw [Finset.sum_comm]; simp [ite_and, Finset.sum_ite, dg, G.adj_comm]
  rw [e1, e2, e3, e4]
  simp [ite_and]
  ring

/-- **Lemma M.** Adding a non-edge `uv` that does not join two isolated vertices to a graph without a `P₂`
component strictly increases ASO. -/
theorem lemmaM (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (hP : ∀ x y, G.Adj x y → 3 ≤ dg G x + dg G y) (hiso : 1 ≤ dg G u + dg G v) :
    A2 G < A2 (addE G u v huv) := by
  have hsum : A2 (addE G u v huv) - A2 G ≥ ∑ x, ∑ y, lowB G u v x y := by
    unfold A2
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro y _
    exact pointwise G huv hn hP x y
  rw [sum_lowB G huv hn] at hsum
  have hg := gain_gt (dg G u) (dg G v) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hiso)
  linarith

end AsoTuran
