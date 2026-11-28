import AsoTuran.ExchangeMain

/-!
# Real-number facts about `f(x, y) = √((x² + y²)/(x + y − 2))`

* symmetry and positivity;
* `pair_pos` (Lemma P): `(a−1)(b+1) f(n−a+1, n−b−1) > a b f(n−a, n−b)` for `b + 2 ≤ a`, `a + b ≤ n`;
* `loss_le`: the loss bound used in Lemma M, `f(X, z) − f(X+1, z) ≤ 1/√(2(3X+1))`;
* `gain_gt`: `X/√(2(3X+1)) + Y/√(2(3Y+1)) < f(X+1, Y+1)`.
-/

noncomputable section

namespace AsoTuran

open PsiR IA

lemma fA_comm (x y : ℝ) : fA x y = fA y x := by
  unfold fA; rw [add_comm (x ^ 2), add_comm x]

lemma fA_nonneg (x y : ℝ) : 0 ≤ fA x y := Real.sqrt_nonneg _

lemma fA_pos {x y : ℝ} (hxy : 2 < x + y) (hx : 0 < x) : 0 < fA x y := by
  unfold fA; apply Real.sqrt_pos.mpr
  have : 0 < x + y - 2 := by linarith
  positivity

/-- `h(x, y) ≥ (x + y)/2`, hence `f(x, y) ≥ √((x + y)/2)`. -/
lemma fA_ge (x y : ℝ) (hxy : 2 < x + y) : Real.sqrt ((x + y) / 2) ≤ fA x y := by
  unfold fA
  apply Real.sqrt_le_sqrt
  have h : 0 < x + y - 2 := by linarith
  rw [div_le_div_iff₀ (by norm_num) h]
  nlinarith [sq_nonneg (x - y)]

/-! ### Lemma P -/

/-- The pair term. -/
def Pair (n a b : ℝ) : ℝ := (a - 1) * (b + 1) * fA (n - (a - 1)) (n - (b + 1)) - a * b * fA (n - a) (n - b)

lemma Estar_eq (n a b t : ℝ) : Estar n a b t = (n - a - b) * ((a - 1) * fA (n - (a - 1)) (n - t)
    + (b + 1) * fA (n - (b + 1)) (n - t) - a * fA (n - a) (n - t) - b * fA (n - b) (n - t)) + Pair n a b :=
  rfl

theorem pair_pos (n a b : ℝ) (hn3 : 3 ≤ n) (hb0 : 0 ≤ b) (hab : b + 2 ≤ a) (hR : a + b ≤ n) :
    0 < Pair n a b := by
  have hn : 0 < n := by linarith
  set ε := 1 / n with hεd
  have hne : n * ε = 1 := by rw [hεd]; field_simp
  have hε : 0 < ε := by positivity
  have hε3 : ε ≤ 1 / 3 := by rw [hεd]; exact one_div_le_one_div_of_le (by norm_num) hn3
  set β := b / n with hβ
  set Δ := (a - b) / n with hΔ
  have ea : a = n * (β + Δ) := by rw [hβ, hΔ]; field_simp; ring
  have eb : b = n * β := by rw [hβ]; field_simp
  have h0 : 0 ≤ β := by positivity
  have h31 : 2 * ε ≤ Δ := by
    rw [hεd, hΔ, show 2 * (1 / n) = 2 / n by ring, div_le_div_iff_of_pos_right hn]; linarith
  have hsum : 2 * β + Δ ≤ 1 := by
    have : 2 * β + Δ = (a + b) / n := by rw [hβ, hΔ]; ring
    rw [this, div_le_one hn]; exact hR
  unfold Pair
  rw [ea, eb]
  have hQ2 : n - (n * (β + Δ) - 1) = n * (1 - (β + Δ) + ε) := by linear_combination -hne
  have hP1 : n - (n * β + 1) = n * (1 - β - ε) := by linear_combination hne
  have hQ1 : n - n * (β + Δ) = n * (1 - (β + Δ)) := by ring
  have hP2 : n - n * β = n * (1 - β) := by ring
  have hm2 : 1 - (β + Δ / 2) - ε ≠ 0 := by linarith
  rw [hQ2, hP1, hQ1, hP2, fA_scale n ε _ _ hn hne, fA_scale n ε _ _ hn hne]
  have hp1 := pair_arg (β + Δ / 2) (Δ / 2 - ε) ε hm2
  have hp2 := pair_arg (β + Δ / 2) (Δ / 2) ε hm2
  rw [show (1 - (β + Δ / 2 + (Δ / 2 - ε))) = 1 - (β + Δ) + ε by ring,
    show (1 - (β + Δ / 2 - (Δ / 2 - ε))) = 1 - β - ε by ring] at hp1
  rw [show (1 - (β + Δ / 2 + Δ / 2)) = 1 - (β + Δ) by ring,
    show (1 - (β + Δ / 2 - Δ / 2)) = 1 - β by ring] at hp2
  rw [hp1, hp2]
  set A := 1 / (1 - (β + Δ / 2) - ε) with hA
  set m := β + Δ / 2 with hm
  have hA0 : 0 < A := by rw [hA]; apply div_pos one_pos; rw [hm]; linarith
  have hc : 0 < (1 - m) ^ 2 := by
    have : 0 < 1 - m := by rw [hm]; linarith
    positivity
  set r1 := Real.sqrt (A * ((1 - m) ^ 2 + (Δ / 2 - ε) ^ 2)) with hr1
  set r2 := Real.sqrt (A * ((1 - m) ^ 2 + (Δ / 2) ^ 2)) with hr2
  have r1p : 0 < r1 := Real.sqrt_pos.mpr (by positivity)
  have r2p : 0 < r2 := Real.sqrt_pos.mpr (by positivity)
  have hpair := pair_identity m (Δ / 2 - ε) ε A ((1 - m) ^ 2) r1 r2 hA0 hc.le (by linarith) hε.le hr1
    (by rw [hr2, show Δ / 2 - ε + ε = Δ / 2 by ring]) (by linarith)
  rw [show Δ / 2 - ε + ε = Δ / 2 by ring] at hpair
  set Pt := r1 - (m ^ 2 - (Δ / 2) ^ 2) * A / (r1 + r2) with hPt
  have hPt0 : 0 < Pt := by
    rw [hPt, sub_pos, div_lt_iff₀ (by linarith)]
    have hr1sq : r1 ^ 2 = A * ((1 - m) ^ 2 + (Δ / 2 - ε) ^ 2) := Real.sq_sqrt (by positivity)
    have hm12 : m ≤ 1 / 2 := by rw [hm]; linarith
    have hm0 : 0 ≤ m := by rw [hm]; linarith
    have : m ^ 2 ≤ (1 - m) ^ 2 := by nlinarith
    have s1 : (m ^ 2 - (Δ / 2) ^ 2) * A ≤ m ^ 2 * A := by
      have := mul_nonneg (sq_nonneg (Δ / 2)) hA0.le
      linarith only [this]
    have s2 : m ^ 2 * A ≤ (1 - m) ^ 2 * A := mul_le_mul_of_nonneg_right this hA0.le
    have s3 : (1 - m) ^ 2 * A ≤ r1 ^ 2 := by
      rw [hr1sq]
      have := mul_nonneg hA0.le (sq_nonneg (Δ / 2 - ε))
      linarith only [this]
    have s4 := mul_pos r1p r2p
    calc (m ^ 2 - (Δ / 2) ^ 2) * A < r1 ^ 2 + r1 * r2 := by linarith only [s1, s2, s3, s4]
      _ = r1 * (r1 + r2) := by ring
  have key : (n * (β + Δ) - 1) * (n * β + 1) * (Real.sqrt n * r1) - n * (β + Δ) * (n * β) * (Real.sqrt n * r2)
      = Real.sqrt n * (n * Δ - 1) * Pt := by
    rw [hm] at hpair
    linear_combination n ^ 2 * Real.sqrt n * hpair - Real.sqrt n * (-Pt + r1) * (Δ * n - ε * n - 1) * hne
  rw [key]
  have h1 : 0 < n * Δ - 1 := by
    have : n * Δ = a - b := by rw [hΔ]; field_simp
    rw [this]; linarith only [hab]
  have h2 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  exact mul_pos (mul_pos h2 h1) hPt0

/-! ### The loss and gain bounds of Lemma M -/

/-- The per-edge loss bound `λ(X) = 1/√(2(3X+1))`. -/
def lam (X : ℝ) : ℝ := 1 / Real.sqrt (2 * (3 * X + 1))

lemma lam_nonneg (X : ℝ) : 0 ≤ lam X := by unfold lam; positivity

lemma loss_core (X p q : ℝ) (hX : 0 ≤ X) (hp : p - q ≤ 1) (hq : (3 * X + 1) / 2 ≤ q) (hqp : q < p) :
    Real.sqrt p - Real.sqrt q ≤ lam X := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have sq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have sqp : Real.sqrt q < Real.sqrt p := Real.sqrt_lt_sqrt hq0.le hqp
  rw [sqrt_sub_sqrt hp0.le hq0.le (by linarith)]
  have hw : 0 < 2 * (3 * X + 1) := by linarith
  have hsw : Real.sqrt (2 * (3 * X + 1)) ≤ 2 * Real.sqrt q := by
    rw [show 2 * Real.sqrt q = Real.sqrt (4 * q) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsw0 : 0 < Real.sqrt (2 * (3 * X + 1)) := Real.sqrt_pos.mpr hw
  unfold lam
  calc (p - q) / (Real.sqrt p + Real.sqrt q) ≤ 1 / (Real.sqrt p + Real.sqrt q) := by
        apply div_le_div_of_nonneg_right hp (by linarith)
    _ ≤ 1 / (2 * Real.sqrt q) := by
        apply one_div_le_one_div_of_le (by linarith); linarith
    _ ≤ 1 / Real.sqrt (2 * (3 * X + 1)) := one_div_le_one_div_of_le hsw0 hsw

/-- **Loss bound.** If `X ≥ 1`, `z ≥ 1` and `X + z ≥ 3`, then `f(X, z) − f(X+1, z) ≤ λ(X)`. -/
theorem loss_le (X z : ℕ) (hX : 1 ≤ X) (hz : 1 ≤ z) (hXz : 3 ≤ X + z) :
    fA X z - fA (X + 1) z ≤ lam X := by
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hXzr : (3 : ℝ) ≤ X + z := by exact_mod_cast hXz
  set p := ((X : ℝ) ^ 2 + (z : ℝ) ^ 2) / ((X : ℝ) + z - 2) with hpdef
  set q := (((X : ℝ) + 1) ^ 2 + (z : ℝ) ^ 2) / ((X : ℝ) + 1 + z - 2) with hqdef
  have hS : (0 : ℝ) < (X : ℝ) + z - 2 := by linarith
  have hS1 : (0 : ℝ) < (X : ℝ) + 1 + z - 2 := by linarith
  have hfX : fA X z = Real.sqrt p := rfl
  have hfX1 : fA ((X : ℝ) + 1) z = Real.sqrt q := rfl
  push_cast
  rw [hfX, hfX1]
  by_cases hpq : p ≤ q
  · have := Real.sqrt_le_sqrt hpq
    have := lam_nonneg (X : ℝ)
    linarith
  push Not at hpq
  -- in the loss case, z ≥ 2X
  have hz2 : 2 * (X : ℝ) ≤ z := by
    rcases Nat.lt_or_ge X 2 with h | h
    · have hX1 : X = 1 := by omega
      subst hX1; push_cast at hXzr ⊢; linarith
    · by_contra hcon
      push Not at hcon
      have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast h
      apply absurd hpq; push Not
      rw [hpdef, hqdef, div_le_div_iff₀ hS hS1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hzr) (sub_nonneg.mpr hcon.le), mul_nonneg (sub_nonneg.mpr hX2)
        (show (0 : ℝ) ≤ X + 1 by linarith)]
  apply loss_core (X : ℝ) p q (by linarith) _ _ hpq
  · rw [hpdef, hqdef, div_sub_div _ _ hS.ne' hS1.ne', div_le_one (by positivity)]
    rcases Nat.lt_or_ge X 3 with h | h
    · interval_cases X <;> push_cast at hzr hXzr ⊢ <;> nlinarith
    · have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast h
      nlinarith
  · have := fA_ge ((X : ℝ) + 1) z (by linarith)
    rw [hqdef, le_div_iff₀ hS1]
    have h2 : (X : ℝ) + 1 + z - 2 ≤ (X : ℝ) + 1 + z := by linarith
    nlinarith [sq_nonneg ((X : ℝ) + 1 - z)]

lemma mul_lam_le (X : ℝ) (hX : 0 ≤ X) : X * lam X ≤ Real.sqrt (X / 6) := by
  unfold lam
  have hw : 0 < 2 * (3 * X + 1) := by linarith
  have hsw := Real.sqrt_pos.mpr hw
  rw [mul_one_div]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, Real.sq_sqrt hw.le, div_le_div_iff₀ hw (by norm_num)]
  nlinarith

/-- **Gain bound.** For `X + Y ≥ 1`: `X λ(X) + Y λ(Y) < f(X+1, Y+1)`. -/
theorem gain_gt (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : 1 ≤ X + Y) :
    X * lam X + Y * lam Y < fA (X + 1) (Y + 1) := by
  have h1 := mul_lam_le X hX
  have h2 := mul_lam_le Y hY
  have h3 : Real.sqrt (X / 6) + Real.sqrt (Y / 6) ≤ Real.sqrt ((X + Y) / 3) := by
    apply Real.le_sqrt_of_sq_le
    have a := Real.sq_sqrt (show 0 ≤ X / 6 by positivity)
    have b := Real.sq_sqrt (show 0 ≤ Y / 6 by positivity)
    nlinarith [sq_nonneg (Real.sqrt (X / 6) - Real.sqrt (Y / 6))]
  have h4 : Real.sqrt ((X + Y) / 3) < Real.sqrt ((X + 1 + (Y + 1)) / 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h5 := fA_ge (X + 1) (Y + 1) (by linarith)
  linarith

end AsoTuran
