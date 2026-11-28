import AsoTuran.Psi

/-!
# The exchange quantity `E*` equals `√n · (a − b − 1) · Ψ`

With `f(x, y) = √((x² + y²)/(x + y − 2))`, moving one vertex from a part of size `a` to a part of size `b` of a
complete multipartite graph, in the presence of a third part of size `t` and `R = n − a − b` vertices outside the
two parts, gives (see `Turan.lean`) the quantity

  `E*(n, a, b, t) = R · cross + pair`,
  `cross = (a−1) f(n−a+1, n−t) + (b+1) f(n−b−1, n−t) − a f(n−a, n−t) − b f(n−b, n−t)`,
  `pair  = (a−1)(b+1) f(n−a+1, n−b−1) − a b f(n−a, n−b)`.

We prove the exact identity `E* = √n · (a − b − 1) · Ψ(b/n, (a−b)/n, t/n, 1/n)` by divided differences, and hence
`E* > 0` from `psi_pos`.
-/

noncomputable section

namespace AsoTuran

open Real

/-- `f(x, y) = √((x² + y²)/(x + y − 2))`. -/
def fA (x y : ℝ) : ℝ := Real.sqrt ((x ^ 2 + y ^ 2) / (x + y - 2))

/-- The exchange quantity. -/
def Estar (n a b t : ℝ) : ℝ :=
  (n - a - b) * ((a - 1) * fA (n - (a - 1)) (n - t) + (b + 1) * fA (n - (b + 1)) (n - t)
      - a * fA (n - a) (n - t) - b * fA (n - b) (n - t))
    + ((a - 1) * (b + 1) * fA (n - (a - 1)) (n - (b + 1)) - a * b * fA (n - a) (n - b))

namespace PsiR

variable (Y ε : ℝ)

def e : ℝ := Y - (ε + ε)
def K : ℝ := e Y ε ^ 2 + Y ^ 2
def U (X : ℝ) : ℝ := X + e Y ε
def s (X : ℝ) : ℝ := Real.sqrt ((X ^ 2 + Y ^ 2) / U Y ε X)
def hd (X₁ X₂ : ℝ) : ℝ := 1 - K Y ε / (U Y ε X₁ * U Y ε X₂)

end PsiR

open PsiR IA

/-- Unfolding the expression `PsiE.psi`. -/
lemma evalR_psi (v : Fin 4 → ℝ) :
    Ex.evalR PsiE.psi v =
      let β := v 0; let Δ := v 1; let τ := v 2; let ε := v 3
      let Y := 1 - τ
      let P1 := 1 - β - ε; let P2 := 1 - β; let Q1 := 1 - (β + Δ); let Q2 := Q1 + ε
      let sP := s Y ε P1 + s Y ε P2; let sQ := s Y ε Q1 + s Y ε Q2
      let sdPQ1 := hd Y ε P1 Q1 / (s Y ε P1 + s Y ε Q1)
      let sdPQ2 := hd Y ε P2 Q2 / (s Y ε P2 + s Y ε Q2)
      let hdQ := hd Y ε Q1 Q2
      let hdd := K Y ε * (U Y ε Q1 + U Y ε Q2 + (Δ - ε)) / (U Y ε P1 * U Y ε P2 * (U Y ε Q1 * U Y ε Q2))
      let C2 := sdPQ1 + hdQ / sQ - β * (hdd / sP - hdQ * (sdPQ1 + sdPQ2) / (sP * sQ))
      let m := β + Δ / 2
      let A := 1 / (1 - m - ε)
      let r1 := Real.sqrt (A * ((1 - m) ^ 2 + (Δ / 2 - ε) ^ 2))
      let r2 := Real.sqrt (A * ((1 - m) ^ 2 + (Δ / 2) ^ 2))
      (1 - (β + β) - Δ) * C2 + (r1 - (m ^ 2 - (Δ / 2) ^ 2) * A / (r1 + r2)) := by
  simp only [PsiE.psi, PsiE.R, PsiE.C2, PsiE.Pt, PsiE.sdPQ1, PsiE.sdPQ2, PsiE.sdQ, PsiE.hdQ, PsiE.hdd,
    PsiE.sP, PsiE.sQ, PsiE.s, PsiE.hd, PsiE.U, PsiE.K, PsiE.e, PsiE.Y, PsiE.P1, PsiE.P2, PsiE.Q1, PsiE.Q2,
    PsiE.al, PsiE.de, PsiE.r1, PsiE.r2, PsiE.A, PsiE.c, PsiE.W1, PsiE.W2, PsiE.m, PsiE.hD, PsiE.one,
    PsiE.two, PsiE.be, PsiE.De, PsiE.ta, PsiE.ep, Ex.evalR, s, hd, U, K, e, Int.cast_one, Int.cast_ofNat]

/-! ### Divided differences of square roots -/

lemma sqrt_sub_sqrt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < Real.sqrt p + Real.sqrt q) :
    Real.sqrt p - Real.sqrt q = (p - q) / (Real.sqrt p + Real.sqrt q) := by
  rw [eq_div_iff hpq.ne']
  have h1 := Real.mul_self_sqrt hp
  have h2 := Real.mul_self_sqrt hq
  nlinarith

lemma frac_sub (X₁ X₂ Y ε : ℝ) (h₁ : X₁ + (Y - (ε + ε)) ≠ 0) (h₂ : X₂ + (Y - (ε + ε)) ≠ 0) :
    (X₁ ^ 2 + Y ^ 2) / (X₁ + (Y - (ε + ε))) - (X₂ ^ 2 + Y ^ 2) / (X₂ + (Y - (ε + ε))) =
      (X₁ - X₂) * (1 - ((Y - (ε + ε)) ^ 2 + Y ^ 2) / ((X₁ + (Y - (ε + ε))) * (X₂ + (Y - (ε + ε))))) := by
  rw [div_sub_div _ _ h₁ h₂, one_sub_div (mul_ne_zero h₁ h₂), mul_div_assoc']
  congr 1
  ring

lemma s_sub (Y ε X₁ X₂ : ℝ) (h₁ : 0 < U Y ε X₁) (h₂ : 0 < U Y ε X₂)
    (hs : 0 < s Y ε X₁ + s Y ε X₂) :
    s Y ε X₁ - s Y ε X₂ = (X₁ - X₂) * (hd Y ε X₁ X₂ / (s Y ε X₁ + s Y ε X₂)) := by
  have hn₁ : 0 ≤ (X₁ ^ 2 + Y ^ 2) / U Y ε X₁ := by positivity
  have hn₂ : 0 ≤ (X₂ ^ 2 + Y ^ 2) / U Y ε X₂ := by positivity
  have := sqrt_sub_sqrt hn₁ hn₂ hs
  simp only [s] at this hs ⊢
  rw [this, ← mul_div_assoc]
  congr 1
  simp only [hd, K, U, e] at h₁ h₂ ⊢
  exact frac_sub X₁ X₂ Y ε h₁.ne' h₂.ne'

lemma s_pos (Y ε X : ℝ) (hU : 0 < U Y ε X) (hN : 0 < X ^ 2 + Y ^ 2) : 0 < s Y ε X := by
  simp only [s]; apply Real.sqrt_pos.mpr; positivity

/-- The cross part: an exact divided-difference identity. -/
lemma cross_identity (β δ ε sP1 sP2 sQ1 sQ2 hdP hdQ hdPQ1 hdPQ2 hdd : ℝ)
    (hP : 0 < sP1 + sP2) (hQ : 0 < sQ1 + sQ2) (hPQ1 : 0 < sP1 + sQ1) (hPQ2 : 0 < sP2 + sQ2)
    (e12 : sP1 - sP2 = -ε * (hdP / (sP1 + sP2)))
    (eQ : sQ1 - sQ2 = -ε * (hdQ / (sQ1 + sQ2)))
    (e1 : sP1 - sQ1 = δ * (hdPQ1 / (sP1 + sQ1)))
    (e2 : sP2 - sQ2 = δ * (hdPQ2 / (sP2 + sQ2)))
    (ehd : hdP - hdQ = δ * hdd) :
    (β + δ) * sQ2 + (β + ε) * sP1 - (β + δ + ε) * sQ1 - β * sP2 =
      ε * δ * (hdPQ1 / (sP1 + sQ1) + hdQ / (sQ1 + sQ2) -
        β * (hdd / (sP1 + sP2) - hdQ * (hdPQ1 / (sP1 + sQ1) + hdPQ2 / (sP2 + sQ2)) /
          ((sP1 + sP2) * (sQ1 + sQ2)))) := by
  have hsd : hdP / (sP1 + sP2) - hdQ / (sQ1 + sQ2) =
      δ * (hdd / (sP1 + sP2) - hdQ * (hdPQ1 / (sP1 + sQ1) + hdPQ2 / (sP2 + sQ2)) /
        ((sP1 + sP2) * (sQ1 + sQ2))) := by
    have hsQ : sQ1 + sQ2 = (sP1 + sP2) - δ * (hdPQ1 / (sP1 + sQ1) + hdPQ2 / (sP2 + sQ2)) := by
      linear_combination -e1 - e2
    have hdP' : hdP = hdQ + δ * hdd := by linear_combination ehd
    clear e12 eQ e1 e2 ehd
    generalize hdPQ1 / (sP1 + sQ1) = a1 at *
    generalize hdPQ2 / (sP2 + sQ2) = a2 at *
    generalize sP1 + sP2 = SP at *
    generalize sQ1 + sQ2 = SQ at *
    subst hsQ hdP'
    field_simp
    ring
  linear_combination β * e12 - (β + δ) * eQ + ε * e1 - β * ε * hsd

/-- The pair part. -/
lemma pair_identity (m d0 ε A c r1 r2 : ℝ) (hA : 0 < A) (hc : 0 ≤ c) (hd0 : 0 ≤ d0) (hε : 0 ≤ ε)
    (hr1 : r1 = Real.sqrt (A * (c + d0 ^ 2))) (hr2 : r2 = Real.sqrt (A * (c + (d0 + ε) ^ 2)))
    (hpos : 0 < r1 + r2) :
    (m ^ 2 - d0 ^ 2) * r1 - (m ^ 2 - (d0 + ε) ^ 2) * r2 =
      ε * (2 * d0 + ε) * (r1 - (m ^ 2 - (d0 + ε) ^ 2) * A / (r1 + r2)) := by
  have h := sqrt_sub_sqrt (p := A * (c + d0 ^ 2)) (q := A * (c + (d0 + ε) ^ 2)) (by positivity)
    (by positivity) (by rw [← hr1, ← hr2]; exact hpos)
  rw [← hr1, ← hr2] at h
  linear_combination (m ^ 2 - (d0 + ε) ^ 2) * h

end AsoTuran
