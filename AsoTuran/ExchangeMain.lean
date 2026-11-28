import AsoTuran.Exchange

noncomputable section

namespace AsoTuran

open PsiR IA

lemma fA_scale (n ε X Y : ℝ) (hn : 0 < n) (hne : n * ε = 1) :
    fA (n * X) (n * Y) = Real.sqrt n * Real.sqrt ((X ^ 2 + Y ^ 2) / (X + (Y - (ε + ε)))) := by
  unfold fA
  rw [← Real.sqrt_mul hn.le]
  congr 1
  have h1 : n * X + n * Y - 2 = n * (X + (Y - (ε + ε))) := by linear_combination 2 * hne
  rw [h1, show (n * X) ^ 2 + (n * Y) ^ 2 = n * (n * (X ^ 2 + Y ^ 2)) by ring,
    mul_div_mul_left _ _ hn.ne', mul_div_assoc]

lemma pair_arg (m d0 ε : ℝ) (h : 1 - m - ε ≠ 0) :
    ((1 - (m + d0)) ^ 2 + (1 - (m - d0)) ^ 2) / ((1 - (m + d0)) + ((1 - (m - d0)) - (ε + ε))) =
      1 / (1 - m - ε) * ((1 - m) ^ 2 + d0 ^ 2) := by
  have h2 : (1 - (m + d0)) + ((1 - (m - d0)) - (ε + ε)) = 2 * (1 - m - ε) := by ring
  rw [h2]
  field_simp
  ring

lemma final_assembly (n β Δ ε sq a1 a2 a3 a4 r1 r2 C2E PtE : ℝ) (hne : n * ε = 1)
    (hcross : (β + (Δ - ε)) * a4 + (β + ε) * a1 - (β + (Δ - ε) + ε) * a3 - β * a2 = ε * (Δ - ε) * C2E)
    (hpair : ((β + Δ / 2) ^ 2 - (Δ / 2 - ε) ^ 2) * r1 - ((β + Δ / 2) ^ 2 - (Δ / 2) ^ 2) * r2 =
      ε * (2 * (Δ / 2 - ε) + ε) * PtE) :
    (n - n * (β + Δ) - n * β) * ((n * (β + Δ) - 1) * (sq * a4) + (n * β + 1) * (sq * a1)
        - n * (β + Δ) * (sq * a3) - n * β * (sq * a2))
      + ((n * (β + Δ) - 1) * (n * β + 1) * (sq * r1) - n * (β + Δ) * (n * β) * (sq * r2)) =
    sq * (n * Δ - 1) * ((1 - (β + β) - Δ) * C2E + PtE) := by
  linear_combination (n * (1 - 2 * β - Δ) * n * sq) * hcross + (n ^ 2 * sq) * hpair
    + (-sq * (C2E * Δ ^ 2 * n + 2 * C2E * Δ * β * n - C2E * Δ * ε * n - C2E * Δ * n - C2E * Δ
      - 2 * C2E * β * ε * n - 2 * C2E * β + C2E * ε * n + C2E - Δ * PtE * n - Δ * a1 * n + Δ * a4 * n
      + Δ * n * r1 + PtE * ε * n + PtE - 2 * a1 * β * n + a1 * n + 2 * a4 * β * n - a4 * n - ε * n * r1
      - r1)) * hne

/-- **The exchange identity** in scaled form: with `ε = 1/n`,
`E*(n, n(β+Δ), nβ, nτ) = √n · (nΔ − 1) · Ψ(β, Δ, τ, ε)`. -/
theorem Estar_scaled (n β Δ τ ε : ℝ) (hn : 0 < n) (hne : n * ε = 1) (hε : 0 < ε) (h0 : 0 ≤ β)
    (h31 : 2 * ε ≤ Δ) (h32 : ε ≤ τ) (hsum : 2 * β + Δ + τ ≤ 1) :
    Estar n (n * (β + Δ)) (n * β) (n * τ) =
      Real.sqrt n * (n * Δ - 1) * Ex.evalR PsiE.psi ![β, Δ, τ, ε] := by
  rw [evalR_psi]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  -- the points
  have hQ2 : n - (n * (β + Δ) - 1) = n * (1 - (β + Δ) + ε) := by linear_combination -hne
  have hP1 : n - (n * β + 1) = n * (1 - β - ε) := by linear_combination hne
  have hQ1 : n - n * (β + Δ) = n * (1 - (β + Δ)) := by ring
  have hP2 : n - n * β = n * (1 - β) := by ring
  have hYn : n - n * τ = n * (1 - τ) := by ring
  have hf1 : fA (n - (n * (β + Δ) - 1)) (n - n * τ) = Real.sqrt n * s (1 - τ) ε (1 - (β + Δ) + ε) := by
    rw [hQ2, hYn, fA_scale n ε _ _ hn hne]; rfl
  have hf2 : fA (n - (n * β + 1)) (n - n * τ) = Real.sqrt n * s (1 - τ) ε (1 - β - ε) := by
    rw [hP1, hYn, fA_scale n ε _ _ hn hne]; rfl
  have hf3 : fA (n - n * (β + Δ)) (n - n * τ) = Real.sqrt n * s (1 - τ) ε (1 - (β + Δ)) := by
    rw [hQ1, hYn, fA_scale n ε _ _ hn hne]; rfl
  have hf4 : fA (n - n * β) (n - n * τ) = Real.sqrt n * s (1 - τ) ε (1 - β) := by
    rw [hP2, hYn, fA_scale n ε _ _ hn hne]; rfl
  have hm2 : 1 - (β + Δ / 2) - ε ≠ 0 := by linarith
  have hf5 : fA (n - (n * (β + Δ) - 1)) (n - (n * β + 1)) = Real.sqrt n *
      Real.sqrt (1 / (1 - (β + Δ / 2) - ε) * ((1 - (β + Δ / 2)) ^ 2 + (Δ / 2 - ε) ^ 2)) := by
    rw [hQ2, hP1, fA_scale n ε _ _ hn hne]
    congr 2
    have := pair_arg (β + Δ / 2) (Δ / 2 - ε) ε hm2
    rw [← this]
    congr 1 <;> ring
  have hf6 : fA (n - n * (β + Δ)) (n - n * β) = Real.sqrt n *
      Real.sqrt (1 / (1 - (β + Δ / 2) - ε) * ((1 - (β + Δ / 2)) ^ 2 + (Δ / 2) ^ 2)) := by
    rw [hQ1, hP2, fA_scale n ε _ _ hn hne]
    congr 2
    have := pair_arg (β + Δ / 2) (Δ / 2) ε hm2
    rw [← this]
    congr 1 <;> ring
  unfold Estar
  rw [hf1, hf2, hf3, hf4, hf5, hf6]
  -- positivity facts
  have hU : ∀ X, 1 - (β + Δ) ≤ X → 0 < U (1 - τ) ε X := by
    intro X hX; simp only [U, e]; linarith
  have hN : ∀ X, 1 - (β + Δ) ≤ X → 0 < X ^ 2 + (1 - τ) ^ 2 := by
    intro X hX; have : 0 < X := by linarith
    positivity
  have hs : ∀ X, 1 - (β + Δ) ≤ X → 0 < s (1 - τ) ε X :=
    fun X hX => s_pos (1 - τ) ε X (hU X hX) (hN X hX)
  have lP1 : 1 - (β + Δ) ≤ 1 - β - ε := by linarith
  have lP2 : 1 - (β + Δ) ≤ 1 - β := by linarith
  have lQ1 : 1 - (β + Δ) ≤ 1 - (β + Δ) := le_refl _
  have lQ2 : 1 - (β + Δ) ≤ 1 - (β + Δ) + ε := by linarith
  have sP1 := hs _ lP1; have sP2 := hs _ lP2; have sQ1 := hs _ lQ1; have sQ2 := hs _ lQ2
  -- the divided differences
  have e12 := s_sub (1 - τ) ε _ _ (hU _ lP1) (hU _ lP2) (by linarith)
  have eQ := s_sub (1 - τ) ε _ _ (hU _ lQ1) (hU _ lQ2) (by linarith)
  have e1 := s_sub (1 - τ) ε _ _ (hU _ lP1) (hU _ lQ1) (by linarith)
  have e2 := s_sub (1 - τ) ε _ _ (hU _ lP2) (hU _ lQ2) (by linarith)
  rw [show (1 - β - ε) - (1 - β) = -ε by ring] at e12
  rw [show (1 - (β + Δ)) - (1 - (β + Δ) + ε) = -ε by ring] at eQ
  rw [show (1 - β - ε) - (1 - (β + Δ)) = Δ - ε by ring] at e1
  rw [show (1 - β) - (1 - (β + Δ) + ε) = Δ - ε by ring] at e2
  have ehd : hd (1 - τ) ε (1 - β - ε) (1 - β) - hd (1 - τ) ε (1 - (β + Δ)) (1 - (β + Δ) + ε) =
      (Δ - ε) * (K (1 - τ) ε * (U (1 - τ) ε (1 - (β + Δ)) + U (1 - τ) ε (1 - (β + Δ) + ε) + (Δ - ε)) /
        (U (1 - τ) ε (1 - β - ε) * U (1 - τ) ε (1 - β) *
          (U (1 - τ) ε (1 - (β + Δ)) * U (1 - τ) ε (1 - (β + Δ) + ε)))) := by
    have a1 := (hU _ lP1).ne'; have a2 := (hU _ lP2).ne'; have a3 := (hU _ lQ1).ne'
    have a4 := (hU _ lQ2).ne'
    simp only [hd]
    have hu1 : U (1 - τ) ε (1 - β - ε) = U (1 - τ) ε (1 - (β + Δ)) + (Δ - ε) := by simp only [U]; ring
    have hu2 : U (1 - τ) ε (1 - β) = U (1 - τ) ε (1 - (β + Δ) + ε) + (Δ - ε) := by simp only [U]; ring
    rw [hu1] at a1; rw [hu2] at a2; rw [hu1, hu2]
    generalize U (1 - τ) ε (1 - (β + Δ)) = u3 at *
    generalize U (1 - τ) ε (1 - (β + Δ) + ε) = u4 at *
    generalize K (1 - τ) ε = k
    generalize Δ - ε = d at *
    field_simp
    ring
  have hcross := cross_identity β (Δ - ε) ε _ _ _ _ _ _ _ _ _ (by linarith) (by linarith)
    (by linarith) (by linarith) e12 eQ e1 e2 ehd
  -- the pair part
  have hA : 0 < 1 / (1 - (β + Δ / 2) - ε) := by apply div_pos one_pos; linarith
  have hc : 0 < (1 - (β + Δ / 2)) ^ 2 := by
    have : 0 < 1 - (β + Δ / 2) := by linarith
    positivity
  have hpair := pair_identity (β + Δ / 2) (Δ / 2 - ε) ε (1 / (1 - (β + Δ / 2) - ε))
    ((1 - (β + Δ / 2)) ^ 2) _
    (Real.sqrt (1 / (1 - (β + Δ / 2) - ε) * ((1 - (β + Δ / 2)) ^ 2 + (Δ / 2) ^ 2))) hA hc.le
    (by linarith) hε.le rfl (by rw [show Δ / 2 - ε + ε = Δ / 2 by ring])
    (by
      have : 0 < Real.sqrt (1 / (1 - (β + Δ / 2) - ε) * ((1 - (β + Δ / 2)) ^ 2 + (Δ / 2 - ε) ^ 2)) :=
        Real.sqrt_pos.mpr (by positivity)
      have := Real.sqrt_nonneg (1 / (1 - (β + Δ / 2) - ε) * ((1 - (β + Δ / 2)) ^ 2 + (Δ / 2) ^ 2))
      linarith)
  rw [show Δ / 2 - ε + ε = Δ / 2 by ring] at hpair
  exact final_assembly n β Δ ε _ _ _ _ _ _ _ _ _ hne hcross hpair

/-- **Theorem E\*.** For `b + 2 ≤ a`, `1 ≤ t` and `a + b + t ≤ n`, the exchange quantity is positive. -/
theorem Estar_pos (n a b t : ℝ) (hb0 : 0 ≤ b) (hab : b + 2 ≤ a) (ht : 1 ≤ t) (hR : a + b + t ≤ n) :
    0 < Estar n a b t := by
  have hn : 0 < n := by linarith
  set ε := 1 / n with hε
  have hne : n * ε = 1 := by rw [hε]; field_simp
  have hε0 : 0 < ε := by positivity
  have key := Estar_scaled n (b / n) ((a - b) / n) (t / n) ε hn hne hε0 (by positivity)
    (by rw [hε, show 2 * (1 / n) = 2 / n by ring, div_le_div_iff_of_pos_right hn]; linarith)
    (by rw [hε, div_le_div_iff_of_pos_right hn]; linarith)
    (by
      have : 2 * (b / n) + (a - b) / n + t / n = (a + b + t) / n := by ring
      rw [this, div_le_one hn]; linarith)
  have e1 : n * (b / n + (a - b) / n) = a := by field_simp; ring
  have e2 : n * (b / n) = b := by field_simp
  have e3 : n * (t / n) = t := by field_simp
  rw [e1, e2, e3] at key
  rw [key]
  have hD : Dom ![b / n, (a - b) / n, t / n, ε] := by
    simp only [Dom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by positivity, hε0.le, ?_, ?_, ?_⟩
    · rw [hε, show 2 * (1 / n) = 2 / n by ring, div_le_div_iff_of_pos_right hn]; linarith
    · rw [hε, div_le_div_iff_of_pos_right hn]; linarith
    · have : 2 * (b / n) + (a - b) / n + t / n = (a + b + t) / n := by ring
      rw [this, div_le_one hn]; linarith
  have hpsi := psi_pos hD
  have h1 : 0 < n * ((a - b) / n) - 1 := by
    rw [show n * ((a - b) / n) = a - b by field_simp]; linarith
  have h2 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  positivity

end AsoTuran
