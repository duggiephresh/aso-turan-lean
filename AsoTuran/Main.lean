import AsoTuran.Parts

/-!
# Assembly: Conjecture 4.1
-/

noncomputable section

open Finset Classical SimpleGraph

namespace AsoTuran

variable {V : Type*} [Fintype V] {k : ℕ}

/-- Sizes of the colour classes. -/
def sizes (c : V → Fin k) (i : Fin k) : ℕ := #(univ.filter fun x => c x = i)

lemma sum_sizes (c : V → Fin k) : ∑ i, sizes c i = Fintype.card V := by
  unfold sizes
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => mem_univ (c x))]
  rfl

lemma dg_Kc (c : V → Fin k) (x : V) : (dg (Kc c) x : ℝ) = Fintype.card V - sizes c (c x) := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun y => c y = c x)
  have e : univ.filter (fun y => ¬ c y = c x) = univ.filter ((Kc c).Adj x) := by
    ext y; simp only [mem_filter, mem_univ, true_and, Kc_adj]; exact ⟨fun h => Ne.symm h, fun h => Ne.symm h⟩
  rw [e, card_univ] at h
  unfold dg sizes
  rw [← h]; push_cast; ring

lemma sum_color (c : V → Fin k) (g : Fin k → ℝ) : ∑ x, g (c x) = ∑ i, (sizes c i : ℝ) * g i := by
  rw [← Finset.sum_fiberwise univ c (fun x => g (c x))]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
  rfl

lemma A2_Kc (c : V → Fin k) : A2 (Kc c) = Phi2 (Fintype.card V) (sizes c) := by
  unfold A2 Phi2
  simp only [Kc_adj, dg_Kc]
  have inner : ∀ x, (∑ y, if c x ≠ c y then fA (Fintype.card V - sizes c (c x)) (Fintype.card V - sizes c (c y))
      else 0) = ∑ j, (sizes c j : ℝ) * (if c x ≠ j then fA (Fintype.card V - sizes c (c x))
        (Fintype.card V - sizes c j) else 0) :=
    fun x => sum_color c (fun j => if c x ≠ j then fA (Fintype.card V - sizes c (c x))
        (Fintype.card V - sizes c j) else 0)
  simp only [inner]
  rw [sum_color c (fun i => ∑ j, (sizes c j : ℝ) * (if i ≠ j then fA (Fintype.card V - sizes c i)
        (Fintype.card V - sizes c j) else 0))]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  unfold wt
  split_ifs <;> ring

/-! ### The Turán graph -/

/-- The colouring `v ↦ v mod k` of `Fin n`. -/
def tcol (n k : ℕ) (hk : 0 < k) : Fin n → Fin k := fun v => ⟨v % k, Nat.mod_lt _ hk⟩

lemma turan_eq (n k : ℕ) (hk : 0 < k) : turanGraph n k = Kc (tcol n k hk) := by
  ext v w
  simp [turanGraph_adj, Kc_adj, tcol, Fin.ext_iff]

lemma sizes_tcol (n k : ℕ) (hk : 0 < k) (i : Fin k) :
    sizes (tcol n k hk) i = n / k + if (i : ℕ) < n % k then 1 else 0 := by
  have hi : (i : ℕ) % k = i := Nat.mod_eq_of_lt i.isLt
  conv_rhs => rw [← hi]
  rw [← Nat.count_modEq_card _ hk, Nat.count_eq_card_filter_range]
  unfold sizes
  apply Finset.card_bij (fun (v : Fin n) _ => (v : ℕ))
  · intro v hv
    simp only [mem_filter, mem_univ, true_and, tcol, Fin.ext_iff] at hv
    simp only [mem_filter, mem_range]
    refine ⟨v.isLt, ?_⟩
    unfold Nat.ModEq; rw [hv, Nat.mod_eq_of_lt i.isLt]
  · intro a _ b _ h; exact Fin.ext h
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, tcol, Fin.ext_iff]
    have := hx.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt i.isLt]

lemma tcol_balanced (n k : ℕ) (hk : 0 < k) : Balanced (sizes (tcol n k hk)) := by
  intro i j
  rw [sizes_tcol, sizes_tcol]
  split_ifs <;> omega

/-! ### Isomorphism invariance -/

lemma dg_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : V) :
    dg H (e x) = dg G x := by
  unfold dg
  rw [← Finset.card_map e.toEquiv.toEmbedding]
  congr 1
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
  constructor
  · intro h; exact ⟨e.symm y, by rw [← e.map_adj_iff]; simpa using h, by simp⟩
  · rintro ⟨z, hz, rfl⟩; exact e.map_adj_iff.mpr hz

lemma A2_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    A2 G = A2 H := by
  unfold A2
  refine Fintype.sum_equiv e.toEquiv _ _ (fun x => Fintype.sum_equiv e.toEquiv _ _ (fun y => ?_))
  change _ = if H.Adj (e x) (e y) then fA (dg H (e x)) (dg H (e y)) else 0
  rw [dg_iso e x, dg_iso e y]
  simp [e.map_adj_iff]

lemma aso_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    aso G = aso H := by
  rw [aso_eq, aso_eq, A2_iso e]

/-! ### The main theorem -/

theorem main (k : ℕ) (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hk : G.Colorable k)
    (hP₂ : ∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) :
    aso G ≤ aso (turanGraph (Fintype.card V) k) ∧
      (aso G = aso (turanGraph (Fintype.card V) k) ↔ Nonempty (G ≃g turanGraph (Fintype.card V) k)) := by
  obtain ⟨C⟩ := hk
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      exact (C (Classical.arbitrary V)).elim0
    · exact h
  set n := Fintype.card V with hndef
  let c : V → Fin k := fun x => C x
  have hGc : ∀ x y, G.Adj x y → c x ≠ c y := fun x y h => C.valid h
  have hP : ∀ x y, G.Adj x y → 3 ≤ dg G x + dg G y := by
    intro x y h
    have h1 := dg_pos_of_adj h
    have h2 := dg_pos_of_adj h.symm
    have h3 := hP₂ x y h
    rw [degree_eq_dg, degree_eq_dg] at h3
    omega
  obtain ⟨hle, heq⟩ := le_Kc c hn _ G rfl hGc hP
  obtain ⟨b, hb, hbs, hle2, hlt2⟩ := robin_hood n hn _ (sizes c) rfl (sum_sizes c)
  have hT : A2 (turanGraph n k) = Phi2 n b := by
    rw [turan_eq n k hk0, A2_Kc, Fintype.card_fin]
    refine Phi2_balanced_eq _ _ _ (tcol_balanced n k hk0) hb ?_
    rw [sum_sizes, Fintype.card_fin, hbs]
  have hKc := A2_Kc c
  rw [← hndef] at hKc
  have hmain : A2 G ≤ A2 (turanGraph n k) := by linarith
  refine ⟨by rw [aso_eq, aso_eq]; linarith, ⟨fun h => ?_, fun ⟨e⟩ => aso_iso e⟩⟩
  rw [aso_eq, aso_eq] at h
  have h' : A2 G = A2 (turanGraph n k) := by linarith
  have hGK : G = Kc c := heq (by linarith)
  have hbal : Balanced (sizes c) := by
    by_contra hcon
    have := hlt2 hcon
    linarith
  -- build the isomorphism
  obtain ⟨σ, hσ⟩ := balanced_perm (sizes (tcol n k hk0)) (sizes c) (tcol_balanced n k hk0) hbal
    (by rw [sum_sizes, sum_sizes, Fintype.card_fin])
  have hfib : ∀ j, Fintype.card {x : V // σ (c x) = j} = Fintype.card {y : Fin n // tcol n k hk0 y = j} := by
    intro j
    have e1 : Fintype.card {x : V // σ (c x) = j} = sizes c (σ.symm j) := by
      rw [Fintype.card_subtype]; unfold sizes; congr 1; ext x; simp [Equiv.eq_symm_apply]
    have e2 : Fintype.card {y : Fin n // tcol n k hk0 y = j} = sizes (tcol n k hk0) j := by
      rw [Fintype.card_subtype]; rfl
    rw [e1, e2, ← hσ, Equiv.apply_symm_apply]
  let ef : ∀ j, {x : V // σ (c x) = j} ≃ {y : Fin n // tcol n k hk0 y = j} :=
    fun j => Fintype.equivOfCardEq (hfib j)
  let e : V ≃ Fin n := Equiv.ofFiberEquiv ef
  have he : ∀ x, tcol n k hk0 (e x) = σ (c x) := fun x => Equiv.ofFiberEquiv_map ef x
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  rw [turan_eq n k hk0, hGK]
  simp only [Kc_adj, he, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-! ### Connected graphs -/

lemma connected_noP2 (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected) :
    ∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1) := by
  intro u v huv ⟨hu, hv⟩
  rw [degree_eq_dg] at hu hv
  have hnu : ∀ y, G.Adj u y → y = v := by
    intro y hy
    have : univ.filter (G.Adj u) = {v} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨by simpa using huv, fun z hz => ?_⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hu
      have h1 : z ∈ ({a} : Finset V) := ha ▸ hz
      have h2 : v ∈ ({a} : Finset V) := ha ▸ (by simpa using huv)
      simp only [mem_singleton] at h1 h2; rw [h1, h2]
    have : y ∈ univ.filter (G.Adj u) := by simpa using hy
    simpa [*] using this
  have hnv : ∀ y, G.Adj v y → y = u := by
    intro y hy
    have : univ.filter (G.Adj v) = {u} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨by simpa using huv.symm, fun z hz => ?_⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hv
      have h1 : z ∈ ({a} : Finset V) := ha ▸ hz
      have h2 : u ∈ ({a} : Finset V) := ha ▸ (by simpa using huv.symm)
      simp only [mem_singleton] at h1 h2; rw [h1, h2]
    have : y ∈ univ.filter (G.Adj v) := by simpa using hy
    simpa [*] using this
  have hwalk : ∀ (a w : V) (p : G.Walk a w), (a = u ∨ a = v) → (w = u ∨ w = v) := by
    intro a w p
    induction p with
    | nil => exact id
    | cons h p ih =>
      intro ha
      apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (hnu _ h)
      · exact Or.inl (hnv _ h)
  have hall : ∀ w, w = u ∨ w = v := fun w => hwalk u w (hc.preconnected u w).some (Or.inl rfl)
  have : Fintype.card V ≤ 2 := by
    calc Fintype.card V = #(univ : Finset V) := rfl
      _ ≤ #({u, v} : Finset V) := Finset.card_le_card (fun w _ => by
          rcases hall w with rfl | rfl <;> simp)
      _ ≤ 2 := Finset.card_le_two
  omega

end AsoTuran
