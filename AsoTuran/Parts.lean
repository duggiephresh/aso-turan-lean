import AsoTuran.Multi

/-!
# Complete multipartite graphs as functions of the part sizes; the Robin Hood exchange

`Phi2 n s = ∑_{p ≠ q} s_p s_q f(n − s_p, n − s_q)` is twice the ASO index of the complete multipartite graph with
part sizes `s`. Moving a vertex from a part of size `a` to a part of size `b ≤ a − 2` raises `Phi2` strictly
(`Lemma P` and `Theorem E*`), so `Phi2` is maximised exactly at balanced size vectors.
-/

noncomputable section

open Finset Classical

namespace AsoTuran

variable {k : ℕ}

/-- The weight of a pair of parts of sizes `x`, `y`. -/
def wt (n : ℝ) (x y : ℕ) : ℝ := (x : ℝ) * y * fA (n - x) (n - y)

lemma wt_comm (n : ℝ) (x y : ℕ) : wt n x y = wt n y x := by
  unfold wt; rw [fA_comm]; ring

/-- Twice the ASO index of the complete multipartite graph with part sizes `s`. -/
def Phi2 (n : ℝ) (s : Fin k → ℕ) : ℝ := ∑ p, ∑ q, if p ≠ q then wt n (s p) (s q) else 0

/-- Balanced size vectors: any two parts differ by at most one. -/
def Balanced (s : Fin k → ℕ) : Prop := ∀ i j, s i ≤ s j + 1

/-! ### Splitting off two parts -/

lemma sum_three {β : Type*} [AddCommMonoid β] {i j : Fin k} (hij : i ≠ j) (F : Fin k → β) :
    ∑ p, F p = F i + F j + ∑ p ∈ (univ.erase i).erase j, F p := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  rw [add_assoc]

lemma Phi2_split (n : ℝ) (s : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) :
    Phi2 n s = 2 * wt n (s i) (s j)
      + 2 * ∑ l ∈ (univ.erase i).erase j, (wt n (s i) (s l) + wt n (s j) (s l))
      + ∑ p ∈ (univ.erase i).erase j, ∑ q ∈ (univ.erase i).erase j, if p ≠ q then wt n (s p) (s q) else 0 := by
  unfold Phi2
  rw [sum_three hij]
  simp only [sum_three hij (fun q => if _ ≠ q then wt n (s _) (s q) else 0)]
  have hmem : ∀ l ∈ (univ.erase i).erase j, l ≠ i ∧ l ≠ j := by
    intro l hl; simp only [mem_erase] at hl; exact ⟨hl.2.1, hl.1⟩
  simp only [ne_eq, not_true_eq_false, if_false, hij, not_false_eq_true, if_true, Ne.symm hij, zero_add]
  have e1 : ∑ x ∈ (univ.erase i).erase j, (if ¬i = x then wt n (s i) (s x) else 0)
      = ∑ x ∈ (univ.erase i).erase j, wt n (s i) (s x) :=
    Finset.sum_congr rfl fun x hx => by rw [if_pos (Ne.symm (hmem x hx).1)]
  have e2 : ∑ x ∈ (univ.erase i).erase j, (if ¬j = x then wt n (s j) (s x) else 0)
      = ∑ x ∈ (univ.erase i).erase j, wt n (s j) (s x) :=
    Finset.sum_congr rfl fun x hx => by rw [if_pos (Ne.symm (hmem x hx).2)]
  have e3 : ∑ x ∈ (univ.erase i).erase j, ((if ¬x = i then wt n (s x) (s i) else 0) +
      (if ¬x = j then wt n (s x) (s j) else 0) +
      ∑ q ∈ (univ.erase i).erase j, if ¬x = q then wt n (s x) (s q) else 0)
      = ∑ x ∈ (univ.erase i).erase j, (wt n (s i) (s x) + wt n (s j) (s x)) +
        ∑ x ∈ (univ.erase i).erase j, ∑ q ∈ (univ.erase i).erase j, if ¬x = q then wt n (s x) (s q) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_pos (hmem x hx).1, if_pos (hmem x hx).2, wt_comm n (s x), wt_comm n (s x)]
  rw [e1, e2, e3, Finset.sum_add_distrib, wt_comm n (s j) (s i)]
  ring

/-! ### The exchange step -/

/-- The vector after moving one vertex from part `i` to part `j`. -/
def move (s : Fin k → ℕ) (i j : Fin k) : Fin k → ℕ :=
  Function.update (Function.update s i (s i - 1)) j (s j + 1)

lemma Delta_pos (n a b : ℕ) (hn : 3 ≤ n) (hab : b + 2 ≤ a) (t : Finset (Fin k)) (ts : Fin k → ℕ)
    (hR : a + b + ∑ l ∈ t, ts l = n) :
    0 < Pair n a b + ∑ l ∈ t, (ts l : ℝ) * ((a - 1) * fA (n - (a - 1)) (n - ts l)
      + (b + 1) * fA (n - (b + 1)) (n - ts l) - a * fA (n - a) (n - ts l) - b * fA (n - b) (n - ts l)) := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have habr : (b : ℝ) + 2 ≤ a := by exact_mod_cast hab
  have hRr : (a : ℝ) + b + ∑ l ∈ t, (ts l : ℝ) = n := by exact_mod_cast hR
  set R := ∑ l ∈ t, ts l with hRdef
  by_cases hR0 : R = 0
  · have hz : ∀ l ∈ t, ts l = 0 := Finset.sum_eq_zero_iff.mp hR0
    have : ∑ l ∈ t, (ts l : ℝ) * ((a - 1) * fA (n - (a - 1)) (n - ts l)
      + (b + 1) * fA (n - (b + 1)) (n - ts l) - a * fA (n - a) (n - ts l) - b * fA (n - b) (n - ts l)) = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [hz l hl]; simp
    rw [this, add_zero]
    apply pair_pos _ _ _ hnr (Nat.cast_nonneg _) habr
    have : (R : ℝ) = 0 := by exact_mod_cast hR0
    push_cast [hRdef] at this
    linarith
  · have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR0
    have hRpos : (0 : ℝ) < R := by linarith
    have hRcast : (R : ℝ) = ∑ l ∈ t, (ts l : ℝ) := by rw [hRdef]; push_cast; rfl
    have key : Pair n a b + ∑ l ∈ t, (ts l : ℝ) * ((a - 1) * fA (n - (a - 1)) (n - ts l)
        + (b + 1) * fA (n - (b + 1)) (n - ts l) - a * fA (n - a) (n - ts l) - b * fA (n - b) (n - ts l)) =
        ∑ l ∈ t, ((ts l : ℝ) / R) * Estar n a b (ts l) := by
      simp only [Estar_eq]
      have hnab : (n : ℝ) - a - b = R := by rw [hRcast]; linarith
      simp only [hnab, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_div, ← hRcast, div_self hRpos.ne', one_mul, add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro l _
      field_simp
    rw [key]
    obtain ⟨l0, hl0, hl0pos⟩ : ∃ l ∈ t, 0 < ts l := by
      by_contra hcon; push Not at hcon
      exact hR0 (Finset.sum_eq_zero fun l hl => Nat.le_zero.mp (hcon l hl))
    have hle : ∀ l ∈ t, ts l ≤ R := fun l hl => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl
    apply Finset.sum_pos'
    · intro l hl
      rcases Nat.eq_zero_or_pos (ts l) with h0 | hpos
      · rw [h0]; simp
      · apply le_of_lt; apply mul_pos (div_pos (by exact_mod_cast hpos) hRpos)
        apply Estar_pos _ _ _ _ (Nat.cast_nonneg _) habr (by exact_mod_cast hpos)
        have : (ts l : ℝ) ≤ R := by exact_mod_cast hle l hl
        rw [hRcast] at this; linarith
    · refine ⟨l0, hl0, mul_pos (div_pos (by exact_mod_cast hl0pos) hRpos) ?_⟩
      apply Estar_pos _ _ _ _ (Nat.cast_nonneg _) habr (by exact_mod_cast hl0pos)
      have : (ts l0 : ℝ) ≤ R := by exact_mod_cast hle l0 hl0
      rw [hRcast] at this; linarith

/-- **Robin Hood step.** Moving a vertex from a part of size `a` to a part of size `b ≤ a − 2` strictly
increases `Phi2`. -/
theorem exchange_lt (n : ℕ) (hn : 3 ≤ n) (s : Fin k → ℕ) (hsum : ∑ l, s l = n) {i j : Fin k} (hij : i ≠ j)
    (hgap : s j + 2 ≤ s i) : Phi2 n s < Phi2 n (move s i j) := by
  have hi : move s i j i = s i - 1 := by
    simp [move, Function.update_of_ne hij]
  have hj : move s i j j = s j + 1 := by simp [move]
  have hl : ∀ l ∈ (univ.erase i).erase j, move s i j l = s l := by
    intro l hl; simp only [mem_erase] at hl
    simp [move, Function.update_of_ne hl.1, Function.update_of_ne hl.2.1]
  rw [Phi2_split _ s hij, Phi2_split _ (move s i j) hij, hi, hj]
  have hrest : (∑ p ∈ (univ.erase i).erase j, ∑ q ∈ (univ.erase i).erase j,
      if p ≠ q then wt n (move s i j p) (move s i j q) else 0) =
      ∑ p ∈ (univ.erase i).erase j, ∑ q ∈ (univ.erase i).erase j, if p ≠ q then wt n (s p) (s q) else 0 :=
    Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by rw [hl p hp, hl q hq]
  have hrest2 : ∑ l ∈ (univ.erase i).erase j, (wt n (s i - 1) (move s i j l) + wt n (s j + 1) (move s i j l)) =
      ∑ l ∈ (univ.erase i).erase j, (wt n (s i - 1) (s l) + wt n (s j + 1) (s l)) :=
    Finset.sum_congr rfl fun l hl' => by rw [hl l hl']
  rw [hrest, hrest2]
  have hsplit := sum_three hij s
  rw [hsum] at hsplit
  have hD := Delta_pos n (s i) (s j) hn hgap ((univ.erase i).erase j) s (by omega)
  have ha1 : ((s i - 1 : ℕ) : ℝ) = (s i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  suffices h : 0 < (wt n (s i - 1) (s j + 1) - wt n (s i) (s j)) +
      ∑ l ∈ (univ.erase i).erase j, ((wt n (s i - 1) (s l) + wt n (s j + 1) (s l)) -
        (wt n (s i) (s l) + wt n (s j) (s l))) by
    rw [Finset.sum_sub_distrib] at h
    linarith
  convert hD using 2
  · simp only [wt, Pair, ha1]; push_cast; ring
  · apply Finset.sum_congr rfl; intro l _
    simp only [wt, ha1]; push_cast; ring

/-! ### Robin Hood descent -/

lemma move_sum (s : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) (hgap : s j + 2 ≤ s i) :
    ∑ l, move s i j l = ∑ l, s l := by
  rw [sum_three hij (move s i j), sum_three hij s]
  have hi : move s i j i = s i - 1 := by simp [move, Function.update_of_ne hij]
  have hj : move s i j j = s j + 1 := by simp [move]
  have hl : ∑ l ∈ (univ.erase i).erase j, move s i j l = ∑ l ∈ (univ.erase i).erase j, s l := by
    apply Finset.sum_congr rfl; intro l hl; simp only [mem_erase] at hl
    simp [move, Function.update_of_ne hl.1, Function.update_of_ne hl.2.1]
  rw [hi, hj, hl]; omega

lemma move_sq (s : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) (hgap : s j + 2 ≤ s i) :
    ∑ l, move s i j l ^ 2 < ∑ l, s l ^ 2 := by
  rw [sum_three hij (fun l => move s i j l ^ 2), sum_three hij (fun l => s l ^ 2)]
  have hi : move s i j i = s i - 1 := by simp [move, Function.update_of_ne hij]
  have hj : move s i j j = s j + 1 := by simp [move]
  have hl : ∑ l ∈ (univ.erase i).erase j, move s i j l ^ 2 = ∑ l ∈ (univ.erase i).erase j, s l ^ 2 := by
    apply Finset.sum_congr rfl; intro l hl; simp only [mem_erase] at hl
    simp [move, Function.update_of_ne hl.1, Function.update_of_ne hl.2.1]
  rw [hi, hj, hl]
  have : (s i - 1) ^ 2 + (s j + 1) ^ 2 < s i ^ 2 + s j ^ 2 := by
    obtain ⟨a, ha⟩ : ∃ a, s i = a + 1 := ⟨s i - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel]; nlinarith
  omega

/-- **Robin Hood descent.** Every size vector is dominated by a balanced one, strictly if it is not balanced. -/
theorem robin_hood (n : ℕ) (hn : 3 ≤ n) : ∀ (M : ℕ) (s : Fin k → ℕ), ∑ l, s l ^ 2 = M → ∑ l, s l = n →
    ∃ b : Fin k → ℕ, Balanced b ∧ ∑ l, b l = n ∧ Phi2 n s ≤ Phi2 n b ∧ (¬ Balanced s → Phi2 n s < Phi2 n b) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro s hM hs
  by_cases hb : Balanced s
  · exact ⟨s, hb, hs, le_rfl, fun h => absurd hb h⟩
  · have : ∃ i j, s j + 2 ≤ s i := by
      unfold Balanced at hb; push Not at hb
      obtain ⟨i, j, h⟩ := hb; exact ⟨i, j, by omega⟩
    obtain ⟨i, j, hgap⟩ := this
    have hij : i ≠ j := by rintro rfl; omega
    obtain ⟨b, hbb, hbs, hle, -⟩ := ih _ (hM ▸ move_sq s hij hgap) (move s i j) rfl
      ((move_sum s hij hgap).trans hs)
    have hlt := exchange_lt n hn s hs hij hgap
    exact ⟨b, hbb, hbs, by linarith, fun _ => by linarith⟩

/-! ### Balanced vectors are unique up to permutation -/

lemma Phi2_perm (n : ℝ) (s : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) : Phi2 n (s ∘ σ) = Phi2 n s := by
  unfold Phi2
  exact Fintype.sum_equiv σ _ _ (fun p => Fintype.sum_equiv σ _ _ (fun q => by
    simp [σ.injective.ne_iff]))

lemma balanced_count (s : Fin k → ℕ) (hb : Balanced s) (hk : 0 < k) :
    ∃ m c, c < k ∧ ∑ l, s l = k * m + c ∧ ∀ v, #(univ.filter (s · = v)) =
      (if v = m then k - c else 0) + (if v = m + 1 then c else 0) := by
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image univ s ⟨⟨0, hk⟩, mem_univ _⟩
  set m := s i0
  have hrange : ∀ l, s l = m ∨ s l = m + 1 := by
    intro l; have h1 := hmin l (mem_univ l); have h2 := hb l i0; omega
  set c := #(univ.filter (s · = m + 1)) with hc
  have hcount0 : #(univ.filter (s · = m)) = k - c := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun l => s l = m)
    have : univ.filter (fun l => ¬ s l = m) = univ.filter (s · = m + 1) := by
      ext l; simp only [mem_filter, mem_univ, true_and]; have := hrange l; omega
    rw [this, card_univ, Fintype.card_fin] at h
    omega
  have hck : c < k := by
    have h1 : 0 < #(univ.filter (s · = m)) := Finset.card_pos.mpr ⟨i0, by simp [m]⟩
    have h2 : c ≤ k := by
      rw [hc]; exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  refine ⟨m, c, hck, ?_, ?_⟩
  · have : ∀ l, s l = m + (if s l = m + 1 then 1 else 0) := by
      intro l; rcases hrange l with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib, Finset.sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, Finset.sum_boole]
    simp [hc]
  · intro v
    by_cases hv : v = m
    · subst hv; simp [hcount0]
    · by_cases hv1 : v = m + 1
      · subst hv1; simp [hc]
      · simp only [hv, hv1, if_false, add_zero]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro l _; have := hrange l; omega

lemma balanced_perm (s t : Fin k → ℕ) (hs : Balanced s) (ht : Balanced t) (hst : ∑ l, s l = ∑ l, t l) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, s (σ i) = t i := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; exact ⟨Equiv.refl _, fun i => i.elim0⟩
  obtain ⟨m, c, hc, hsum, hcnt⟩ := balanced_count s hs hk
  obtain ⟨m', c', hc', hsum', hcnt'⟩ := balanced_count t ht hk
  have hmm : m = m' ∧ c = c' := by
    rw [hsum, hsum'] at hst
    have h1 : (k * m + c) / k = m ∧ (k * m + c) % k = c := (Nat.div_mod_unique hk).mpr ⟨by ring, hc⟩
    have h2 : (k * m' + c') / k = m' ∧ (k * m' + c') % k = c' := (Nat.div_mod_unique hk).mpr ⟨by ring, hc'⟩
    rw [hst] at h1
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  obtain ⟨rfl, rfl⟩ := hmm
  have hfib : ∀ v, Fintype.card {a // t a = v} = Fintype.card {b // s b = v} := by
    intro v
    rw [Fintype.card_subtype, Fintype.card_subtype, hcnt, hcnt']
  let e : ∀ v, {a // t a = v} ≃ {b // s b = v} := fun v => Fintype.equivOfCardEq (hfib v)
  exact ⟨Equiv.ofFiberEquiv e, fun i => Equiv.ofFiberEquiv_map e i⟩

lemma Phi2_balanced_eq (n : ℝ) (s t : Fin k → ℕ) (hs : Balanced s) (ht : Balanced t)
    (hst : ∑ l, s l = ∑ l, t l) : Phi2 n s = Phi2 n t := by
  obtain ⟨σ, hσ⟩ := balanced_perm s t hs ht hst
  have : t = s ∘ σ := funext fun i => (hσ i).symm
  rw [this, Phi2_perm]

end AsoTuran
