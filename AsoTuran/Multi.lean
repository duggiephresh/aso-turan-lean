import AsoTuran.Graph

/-!
# Reduction to complete multipartite graphs

For a colouring `c : V → Fin k`, `Kc c` is the complete multipartite graph whose parts are the colour classes.
A properly `c`-coloured graph without a `P₂` component has `ASO ≤ ASO(Kc c)`, with equality only for `Kc c`.
-/

noncomputable section

open Finset Classical

namespace AsoTuran

variable {V : Type*} [Fintype V] {k : ℕ}

/-- The complete multipartite graph with the colour classes of `c` as parts. -/
def Kc (c : V → Fin k) : SimpleGraph V where
  Adj x y := c x ≠ c y
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma Kc_adj (c : V → Fin k) {x y : V} : (Kc c).Adj x y ↔ c x ≠ c y := Iff.rfl

/-- Ordered pairs that are edges of `Kc c` but not of `G`. -/
def missing (c : V → Fin k) (G : SimpleGraph V) : Finset (V × V) :=
  (univ ×ˢ univ).filter fun p => c p.1 ≠ c p.2 ∧ ¬ G.Adj p.1 p.2

lemma A2_nonneg (G : SimpleGraph V) : 0 ≤ A2 G := by
  unfold A2
  apply Finset.sum_nonneg; intro x _; apply Finset.sum_nonneg; intro y _
  split_ifs
  · exact fA_nonneg _ _
  · exact le_rfl

lemma A2_bot_of_no_edges (G : SimpleGraph V) (h : ∀ x y, ¬ G.Adj x y) : A2 G = 0 := by
  unfold A2; simp [h]

lemma A2_Kc_pos (c : V → Fin k) (hn : 3 ≤ Fintype.card V) {u v : V} (huv : c u ≠ c v) :
    0 < A2 (Kc c) := by
  have hsum : Fintype.card V ≤ dg (Kc c) u + dg (Kc c) v := by
    unfold dg
    calc Fintype.card V = #(univ : Finset V) := rfl
      _ ≤ #(univ.filter ((Kc c).Adj u) ∪ univ.filter ((Kc c).Adj v)) := by
          apply Finset.card_le_card
          intro y _
          simp only [mem_union, mem_filter, mem_univ, true_and, Kc_adj]
          by_contra hcon; push Not at hcon
          exact huv (hcon.1.trans hcon.2.symm)
      _ ≤ _ := Finset.card_union_le _ _
  have hu : 1 ≤ dg (Kc c) u := dg_pos_of_adj (G := Kc c) huv
  have hterm : 0 < fA (dg (Kc c) u) (dg (Kc c) v) := by
    apply fA_pos
    · have : (3 : ℝ) ≤ (dg (Kc c) u : ℝ) + dg (Kc c) v := by exact_mod_cast hn.trans hsum
      linarith
    · exact_mod_cast hu
  unfold A2
  have hrow : ∀ x : V, 0 ≤ ∑ y, (if (Kc c).Adj x y then fA (dg (Kc c) x) (dg (Kc c) y) else 0) := by
    intro x; apply Finset.sum_nonneg; intro y _; split_ifs
    · exact fA_nonneg _ _
    · exact le_rfl
  calc (0 : ℝ) < fA (dg (Kc c) u) (dg (Kc c) v) := hterm
    _ = (if (Kc c).Adj u v then fA (dg (Kc c) u) (dg (Kc c) v) else 0) := by
        rw [if_pos (show (Kc c).Adj u v from huv)]
    _ ≤ ∑ y, (if (Kc c).Adj u y then fA (dg (Kc c) u) (dg (Kc c) y) else 0) := by
        apply Finset.single_le_sum (f := fun y => if (Kc c).Adj u y then fA (dg (Kc c) u) (dg (Kc c) y) else 0)
          _ (mem_univ v)
        intro y _; split_ifs
        · exact fA_nonneg _ _
        · exact le_rfl
    _ ≤ _ := Finset.single_le_sum (fun x _ => hrow x) (mem_univ u)

/-- **Corollary of Lemma M.** -/
theorem le_Kc (c : V → Fin k) (hn : 3 ≤ Fintype.card V) :
    ∀ (m : ℕ) (G : SimpleGraph V), #(missing c G) = m → (∀ x y, G.Adj x y → c x ≠ c y) →
      (∀ x y, G.Adj x y → 3 ≤ dg G x + dg G y) → A2 G ≤ A2 (Kc c) ∧ (A2 G = A2 (Kc c) → G = Kc c) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hm hGc hP
  by_cases hGK : G = Kc c
  · subst hGK; exact ⟨le_rfl, fun _ => rfl⟩
  -- some missing pair
  have hex : ∃ u v, c u ≠ c v ∧ ¬ G.Adj u v := by
    by_contra hcon; push Not at hcon
    apply hGK; ext x y
    exact ⟨fun h => hGc x y h, fun h => hcon x y h⟩
  obtain ⟨u₀, v₀, huv₀, hn₀⟩ := hex
  by_cases hE : ∃ x y, G.Adj x y
  · -- find a missing pair with a non-isolated endpoint
    have hfind : ∃ u v, c u ≠ c v ∧ ¬ G.Adj u v ∧ 1 ≤ dg G u + dg G v := by
      by_cases h0 : 1 ≤ dg G u₀ + dg G v₀
      · exact ⟨u₀, v₀, huv₀, hn₀, h0⟩
      · push Not at h0
        have hu0 : dg G u₀ = 0 := by omega
        have hiso : ∀ y, ¬ G.Adj u₀ y := by
          intro y hy; have := dg_pos_of_adj hy; omega
        obtain ⟨x, y, hxy⟩ := hE
        have hx := dg_pos_of_adj hxy
        have hy := dg_pos_of_adj hxy.symm
        by_cases hcx : c u₀ = c x
        · refine ⟨u₀, y, ?_, hiso y, by omega⟩
          rw [hcx]; exact hGc x y hxy
        · exact ⟨u₀, x, hcx, hiso x, by omega⟩
    obtain ⟨u, v, huv, hnuv, h1⟩ := hfind
    have hne : u ≠ v := fun h => huv (h ▸ rfl)
    set G' := addE G u v hne with hG'
    have hd := dg_addE G hne hnuv
    have hG'c : ∀ x y, G'.Adj x y → c x ≠ c y := by
      intro x y h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hGc x y h
      · exact huv
      · exact Ne.symm huv
    have hG'P : ∀ x y, G'.Adj x y → 3 ≤ dg G' x + dg G' y := by
      intro x y h
      rw [hd x, hd y]
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := hP x y h; split_ifs <;> omega
      · simp only [if_true, if_neg hne, if_neg (Ne.symm hne)]; omega
      · simp only [if_true, if_neg hne, if_neg (Ne.symm hne)]; omega
    have hlt : #(missing c G') < m := by
      rw [← hm]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(u, v), ?_, ?_⟩
        · simp [missing, huv, hnuv]
        · simp [missing, G', addE_adj]
      · intro p hp
        simp only [missing, mem_filter, mem_product, mem_univ, true_and, G', addE_adj] at hp ⊢
        exact ⟨hp.1, fun h => hp.2 (Or.inl h)⟩
    have hM := lemmaM G hne hnuv hP h1
    have := (ih _ hlt G' rfl hG'c hG'P).1
    refine ⟨by linarith, fun h => ?_⟩
    linarith
  · push Not at hE
    rw [A2_bot_of_no_edges G hE]
    have := A2_Kc_pos c hn huv₀
    exact ⟨this.le, fun h => absurd h this.ne⟩

end AsoTuran
