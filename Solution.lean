module

public import Mathlib

/-!
# Solution: Xu–Das–Bera Conjecture 4.1 (ASO is maximised by the Turán graph)

Self-contained proof, assembled from the development files `AsoTuran/*.lean` (concatenated in import
order). See `README.md` for the structure of the proof.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace AsoTuran

open SimpleGraph

open Classical in
/-- The augmented Sombor index `ASO(G) = ∑_{uv ∈ E(G)} √((d_u² + d_v²) / (d_u + d_v − 2))`. -/
noncomputable def aso {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun u v => Real.sqrt (((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
        ((G.degree u : ℝ) + (G.degree v : ℝ) - 2)),
      fun u v => by simp only [add_comm]⟩ e

end AsoTuran

-- ===== AsoTuran/Interval.lean =====
/-!
# Kernel-checkable fixed-point interval arithmetic

An interval `⟨lo, hi⟩ : Iv` with integer endpoints stands for the real interval `[lo / S, hi / S]`, where
`S = 2 ^ 30`. Every operation rounds outward, and each comes with a soundness lemma. An expression language `Ex`
over four real variables is evaluated both in `ℝ` (`Ex.evalR`) and in intervals (`Ex.evalI`), and `Ex.evalI_sound`
says the interval result encloses the real value.
-/

namespace AsoTuran.IA

/-- The scale `2 ^ 30`. -/
def S : ℤ := 1073741824

lemma S_pos : (0 : ℤ) < S := by decide

lemma S_real_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos

/-- Integer interval `[lo/S, hi/S]`. -/
structure Iv where
  lo : ℤ
  hi : ℤ
deriving Inhabited

/-- Membership of a real number in an interval: `lo ≤ x * S ≤ hi`. -/
def Iv.Mem (x : ℝ) (I : Iv) : Prop := (I.lo : ℝ) ≤ x * S ∧ x * S ≤ (I.hi : ℝ)

/-- Floor division. -/
def fl (z d : ℤ) : ℤ := z / d
/-- Ceiling division. -/
def cl (z d : ℤ) : ℤ := -((-z) / d)

lemma fl_le_div (z d : ℤ) (hd : 0 < d) : ((fl z d : ℤ) : ℝ) ≤ (z : ℝ) / d := by
  have h := Int.ediv_mul_le z hd.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast h

lemma div_le_cl (z d : ℤ) (hd : 0 < d) : (z : ℝ) / d ≤ ((cl z d : ℤ) : ℝ) := by
  have h := Int.ediv_mul_le (-z) hd.ne'
  have h2 : z ≤ cl z d * d := by unfold cl; rw [Int.neg_mul]; linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  exact_mod_cast h2

lemma fl_le_of {z : ℤ} {w : ℝ} (h : (z : ℝ) ≤ w * S) : ((fl z S : ℤ) : ℝ) ≤ w := by
  have := fl_le_div z S S_pos
  have hS := S_real_pos
  calc ((fl z S : ℤ) : ℝ) ≤ (z : ℝ) / S := this
    _ ≤ w := by rw [div_le_iff₀ hS]; exact h

lemma le_cl_of {z : ℤ} {w : ℝ} (h : w * S ≤ (z : ℝ)) : w ≤ ((cl z S : ℤ) : ℝ) := by
  have := div_le_cl z S S_pos
  have hS := S_real_pos
  calc w ≤ (z : ℝ) / S := by rw [le_div_iff₀ hS]; exact h
    _ ≤ _ := this

/-! ### Operations -/

def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩

def min4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
def max4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)

def mul (I J : Iv) : Iv :=
  ⟨fl (min4 (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi)) S,
   cl (max4 (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi)) S⟩

def sq (I : Iv) : Iv :=
  if 0 ≤ I.lo then ⟨fl (I.lo * I.lo) S, cl (I.hi * I.hi) S⟩
  else if I.hi ≤ 0 then ⟨fl (I.hi * I.hi) S, cl (I.lo * I.lo) S⟩
  else ⟨0, cl (max (I.lo * I.lo) (I.hi * I.hi)) S⟩

/-- Reciprocal of an interval with positive lower end. -/
def recip (J : Iv) : Iv := ⟨fl (S * S) J.hi, cl (S * S) J.lo⟩

/-- Newton iteration with fuel for the integer square root. -/
def iterF : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, n, g => if (g + n / g) / 2 < g then iterF f n ((g + n / g) / 2) else g

/-- A guess for `⌊√n⌋`. Its correctness is checked where it is used, never assumed. -/
def isqrtGuess (n : ℕ) : ℕ := iterF 100 n (1 <<< (n.log2 / 2 + 1))

/-- A lower bound for `√(m / S)`, scaled by `S`. -/
def sqrtLo (m : ℤ) : ℤ :=
  let N := m.toNat * S.toNat
  let r := isqrtGuess N
  if r * r ≤ N then (r : ℤ) else 0

/-- An upper bound for `√(m / S)`, scaled by `S`. -/
def sqrtHi (m : ℤ) : ℤ :=
  let N := m.toNat * S.toNat
  let r := isqrtGuess N
  let r' := if r * r < N then r + 1 else r
  if N ≤ r' * r' then (r' : ℤ) else max S m

def sqrt (I : Iv) : Iv := ⟨sqrtLo I.lo, sqrtHi I.hi⟩

/-! ### Soundness of the operations -/

section Sound

variable {x y : ℝ} {I J : Iv}

lemma mem_add (hx : Iv.Mem x I) (hy : Iv.Mem y J) : Iv.Mem (x + y) (add I J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [add] <;> push_cast <;> nlinarith

lemma mem_sub (hx : Iv.Mem x I) (hy : Iv.Mem y J) : Iv.Mem (x - y) (sub I J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [sub] <;> push_cast <;> nlinarith

lemma corner_lo {a1 a2 b1 b2 x y : ℝ} (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y := by
  have hA : min (a1 * y) (a2 * y) ≤ x * y := by
    rcases le_total 0 y with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hB : min (a1 * b1) (a1 * b2) ≤ a1 * y := by
    rcases le_total 0 a1 with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hC : min (a2 * b1) (a2 * b2) ≤ a2 * y := by
    rcases le_total 0 a2 with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  rcases min_choice (a1 * y) (a2 * y) with h | h <;> rw [h] at hA
  · exact (min_le_left _ _).trans (hB.trans hA)
  · exact (min_le_right _ _).trans (hC.trans hA)

lemma corner_hi {a1 a2 b1 b2 x y : ℝ} (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have := corner_lo (a1 := -a2) (a2 := -a1) (x := -x) (b1 := b1) (b2 := b2) (y := y)
    (by linarith) (by linarith) hy1 hy2
  have e : ∀ p q : ℝ, -max p q = min (-p) (-q) := fun p q => by
    rcases le_total p q with h | h <;> simp [h]
  have key : -max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) ≤ -(x * y) := by
    rw [e, e, e]
    have h2 : min (min (-(a2 * b1)) (-(a2 * b2))) (min (-(a1 * b1)) (-(a1 * b2))) ≤ -(x * y) := by
      simpa [neg_mul] using this
    rw [min_comm] at h2
    exact h2
  linarith

lemma mem_mul (hx : Iv.Mem x I) (hy : Iv.Mem y J) : Iv.Mem (x * y) (mul I J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hS := S_real_pos
  have e : x * y * S * S = (x * S) * (y * S) := by ring
  constructor
  · apply fl_le_of
    have := corner_lo h1 h2 h3 h4
    simp only [min4]; push_cast
    rw [e]; exact this
  · apply le_cl_of
    have := corner_hi h1 h2 h3 h4
    simp only [max4]; push_cast
    rw [e]; exact this

lemma mem_sq (hx : Iv.Mem x I) : Iv.Mem (x ^ 2) (sq I) := by
  obtain ⟨h1, h2⟩ := hx
  have hS := S_real_pos
  have e : x ^ 2 * S * S = (x * S) * (x * S) := by ring
  unfold sq
  split_ifs with ha hb
  · have ha' : (0 : ℝ) ≤ I.lo := by exact_mod_cast ha
    constructor
    · apply fl_le_of; push_cast; rw [e]; nlinarith
    · apply le_cl_of; push_cast; rw [e]; nlinarith
  · have hb' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hb
    constructor
    · apply fl_le_of; push_cast; rw [e]; nlinarith
    · apply le_cl_of; push_cast; rw [e]; nlinarith
  · constructor
    · simp only [Int.cast_zero]; positivity
    · apply le_cl_of; push_cast; rw [e]
      rcases le_total 0 (x * S) with h | h
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)

lemma mem_recip (hy : Iv.Mem y J) (hJ : 0 < J.lo) : Iv.Mem (y⁻¹) (recip J) := by
  obtain ⟨h3, h4⟩ := hy
  have hS := S_real_pos
  have hJ' : (0 : ℝ) < J.lo := by exact_mod_cast hJ
  have hyS : 0 < y * S := lt_of_lt_of_le hJ' h3
  have hy0 : 0 < y := by
    by_contra h; push Not at h; nlinarith
  have hhi : (0 : ℤ) < J.hi := by
    have : (0 : ℝ) < J.hi := by linarith
    exact_mod_cast this
  have hhi' : (0 : ℝ) < J.hi := by exact_mod_cast hhi
  have e : y⁻¹ * S = (S * S : ℝ) / (y * S) := by field_simp
  constructor
  · refine le_trans (fl_le_div _ _ hhi) ?_
    rw [e]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) hyS h4
  · refine le_trans ?_ (div_le_cl _ _ hJ)
    rw [e]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) hJ' h3

lemma toNat_cast (m : ℤ) : ((m.toNat : ℕ) : ℝ) = max (m : ℝ) 0 := by
  rcases le_total 0 m with h | h
  · have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h
    have h' : (0 : ℝ) ≤ m := by exact_mod_cast h
    rw [max_eq_left h']; exact_mod_cast this
  · have : m.toNat = 0 := Int.toNat_eq_zero.mpr h
    have h' : (m : ℝ) ≤ 0 := by exact_mod_cast h
    rw [this, max_eq_right h']; simp

lemma S_toNat : ((S.toNat : ℕ) : ℝ) = (S : ℝ) := by
  rw [toNat_cast]; exact max_eq_left S_real_pos.le

lemma sqrt_mul_S (x : ℝ) : Real.sqrt x * S = Real.sqrt (x * S * S) := by
  have hS := S_real_pos
  rw [mul_assoc, Real.sqrt_mul' x (by positivity), Real.sqrt_mul_self hS.le]

lemma sqrt_hi_of {x : ℝ} {m : ℤ} (r : ℕ) (h : m.toNat * S.toNat ≤ r * r) (h2 : x * S ≤ m) :
    Real.sqrt x * S ≤ (r : ℝ) := by
  have hS := S_real_pos
  rw [sqrt_mul_S]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hN : ((m.toNat * S.toNat : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hN
  rw [toNat_cast, S_toNat] at hN
  rw [pow_two]
  refine le_trans ?_ hN
  have : x * S ≤ max (m : ℝ) 0 := h2.trans (le_max_left _ _)
  nlinarith

lemma sqrt_hi_fb {x : ℝ} {m : ℤ} (h2 : x * S ≤ m) : Real.sqrt x * S ≤ max (S : ℝ) m := by
  have hS := S_real_pos
  rcases le_total x 1 with hx1 | hx1
  · have : Real.sqrt x ≤ 1 := by
      rcases le_total x 0 with h0 | h0
      · rw [Real.sqrt_eq_zero'.mpr h0]; norm_num
      · exact Real.sqrt_le_one.mpr hx1
    exact le_trans (by nlinarith) (le_max_left _ _)
  · have : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact le_trans (by nlinarith) (le_max_right _ _)

lemma sqrt_lo_of {x : ℝ} {m : ℤ} (r : ℕ) (h : r * r ≤ m.toNat * S.toNat) (h1 : (m : ℝ) ≤ x * S) :
    (r : ℝ) ≤ Real.sqrt x * S := by
  have hS := S_real_pos
  have hN : ((r * r : ℕ) : ℝ) ≤ ((m.toNat * S.toNat : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hN
  rw [toNat_cast, S_toNat] at hN
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  rcases le_total (m : ℝ) 0 with h0 | h0
  · rw [max_eq_right h0, zero_mul] at hN
    have : (r : ℝ) = 0 := by nlinarith
    rw [this]; positivity
  · rw [max_eq_left h0] at hN
    rw [sqrt_mul_S]
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]; nlinarith

lemma mem_sqrt (hx : Iv.Mem x I) : Iv.Mem (Real.sqrt x) (sqrt I) := by
  obtain ⟨h1, h2⟩ := hx
  have hS := S_real_pos
  constructor
  · unfold sqrt sqrtLo
    dsimp only
    generalize isqrtGuess (I.lo.toNat * S.toNat) = r0
    by_cases h : r0 * r0 ≤ I.lo.toNat * S.toNat
    · rw [if_pos h]; exact_mod_cast sqrt_lo_of r0 h h1
    · rw [if_neg h]; simp only [Int.cast_zero]; positivity
  · unfold sqrt sqrtHi
    dsimp only
    generalize isqrtGuess (I.hi.toNat * S.toNat) = r
    generalize hr' : (if r * r < I.hi.toNat * S.toNat then r + 1 else r) = r'
    by_cases h : I.hi.toNat * S.toNat ≤ r' * r'
    · rw [if_pos h]; exact_mod_cast sqrt_hi_of r' h h2
    · rw [if_neg h]
      have := sqrt_hi_fb h2
      have e : (((max S I.hi : ℤ)) : ℝ) = max (S : ℝ) (I.hi : ℝ) := Int.cast_max
      rw [e]; exact this

end Sound

/-! ### Expressions in four variables -/

/-- Arithmetic expressions over the variables `var 0, …, var 3`. -/
inductive Ex
  | var (i : Fin 4)
  | cst (z : ℤ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | sq (a : Ex)
  | sqrt (a : Ex)

namespace Ex

/-- Real semantics. -/
noncomputable def evalR : Ex → (Fin 4 → ℝ) → ℝ
  | var i, v => v i
  | cst z, _ => (z : ℝ)
  | add a b, v => evalR a v + evalR b v
  | sub a b, v => evalR a v - evalR b v
  | mul a b, v => evalR a v * evalR b v
  | div a b, v => evalR a v / evalR b v
  | sq a, v => evalR a v ^ 2
  | sqrt a, v => Real.sqrt (evalR a v)

/-- Interval semantics (`none` on a division by an interval that is not positive). -/
def evalI : Ex → (Fin 4 → Iv) → Option Iv
  | var i, E => some (E i)
  | cst z, _ => some ⟨z * S, z * S⟩
  | add a b, E => match evalI a E, evalI b E with
    | some I, some J => some (IA.add I J)
    | _, _ => none
  | sub a b, E => match evalI a E, evalI b E with
    | some I, some J => some (IA.sub I J)
    | _, _ => none
  | mul a b, E => match evalI a E, evalI b E with
    | some I, some J => some (IA.mul I J)
    | _, _ => none
  | div a b, E => match evalI a E, evalI b E with
    | some I, some J => if 0 < J.lo then some (IA.mul I (recip J)) else none
    | _, _ => none
  | sq a, E => match evalI a E with
    | some I => some (IA.sq I)
    | none => none
  | sqrt a, E => match evalI a E with
    | some I => some (IA.sqrt I)
    | none => none

theorem evalI_sound (e : Ex) (v : Fin 4 → ℝ) (E : Fin 4 → Iv) (hv : ∀ i, Iv.Mem (v i) (E i)) :
    ∀ I, evalI e E = some I → Iv.Mem (evalR e v) I := by
  induction e with
  | var i => intro I h; simp only [evalI, Option.some.injEq] at h; subst h; exact hv i
  | cst z => intro I h; simp only [evalI, Option.some.injEq] at h; subst h
             simp only [evalR]; constructor <;> push_cast <;> rfl
  | add a b iha ihb =>
    intro I h; simp only [evalI] at h
    split at h
    · rename_i I' J' h1 h2
      simp only [Option.some.injEq] at h; subst h
      exact mem_add (iha _ h1) (ihb _ h2)
    · simp at h
  | sub a b iha ihb =>
    intro I h; simp only [evalI] at h
    split at h
    · rename_i I' J' h1 h2
      simp only [Option.some.injEq] at h; subst h
      exact mem_sub (iha _ h1) (ihb _ h2)
    · simp at h
  | mul a b iha ihb =>
    intro I h; simp only [evalI] at h
    split at h
    · rename_i I' J' h1 h2
      simp only [Option.some.injEq] at h; subst h
      exact mem_mul (iha _ h1) (ihb _ h2)
    · simp at h
  | div a b iha ihb =>
    intro I h; simp only [evalI] at h
    split at h
    · rename_i I' J' h1 h2
      split_ifs at h with hJ
      simp only [Option.some.injEq] at h; subst h
      simp only [evalR, div_eq_mul_inv]
      exact mem_mul (iha _ h1) (mem_recip (ihb _ h2) hJ)
    · simp at h
  | sq a iha =>
    intro I h; simp only [evalI] at h
    split at h
    · rename_i I' h1
      simp only [Option.some.injEq] at h; subst h
      exact mem_sq (iha _ h1)
    · simp at h
  | sqrt a iha =>
    intro I h; simp only [evalI] at h
    split at h
    · rename_i I' h1
      simp only [Option.some.injEq] at h; subst h
      exact mem_sqrt (iha _ h1)
    · simp at h

end Ex

end AsoTuran.IA

-- ===== AsoTuran/Psi.lean =====
/-!
# The scaled exchange quantity `Ψ` and its positivity

`Ψ(β, Δ, τ, ε)` is an explicit algebraic function (six square roots). For integers `n ≥ 3`, `b ≥ 0`, `a ≥ b + 2`,
`1 ≤ t ≤ n − a − b` it satisfies `E*(n, a, b, t) = √n · (a − b − 1) · Ψ(b/n, (a−b)/n, t/n, 1/n)` (proved elsewhere).
Here we prove `Ψ > 0` on the whole region

  `β ≥ 0, ε ≥ 0, Δ ≥ 2ε, τ ≥ ε, 2β + Δ + τ ≤ 1`

by a branch-and-bound over boxes, each box checked by the interval evaluator of `AsoTuran.Interval`. The whole
search runs inside the kernel (`decide +kernel`).
-/

namespace AsoTuran.IA

open Ex

namespace PsiE

/-! ### `Ψ` as an expression -/

def one : Ex := Ex.cst 1
def two : Ex := Ex.cst 2
def be : Ex := Ex.var 0
def De : Ex := Ex.var 1
def ta : Ex := Ex.var 2
def ep : Ex := Ex.var 3

def Y : Ex := Ex.sub one ta
def e : Ex := Ex.sub Y (Ex.add ep ep)
def K : Ex := Ex.add (Ex.sq e) (Ex.sq Y)
def U (X : Ex) : Ex := Ex.add X e
def s (X : Ex) : Ex := Ex.sqrt (Ex.div (Ex.add (Ex.sq X) (Ex.sq Y)) (U X))
def hd (X₁ X₂ : Ex) : Ex := Ex.sub one (Ex.div K (Ex.mul (U X₁) (U X₂)))

def al : Ex := Ex.add be De
def de : Ex := Ex.sub De ep
def P1 : Ex := Ex.sub (Ex.sub one be) ep
def P2 : Ex := Ex.sub one be
def Q1 : Ex := Ex.sub one al
def Q2 : Ex := Ex.add Q1 ep

def sP : Ex := Ex.add (s P1) (s P2)
def sQ : Ex := Ex.add (s Q1) (s Q2)
def sdPQ1 : Ex := Ex.div (hd P1 Q1) (Ex.add (s P1) (s Q1))
def sdPQ2 : Ex := Ex.div (hd P2 Q2) (Ex.add (s P2) (s Q2))
def hdQ : Ex := hd Q1 Q2
def sdQ : Ex := Ex.div hdQ sQ
def hdd : Ex := Ex.div (Ex.mul K (Ex.add (Ex.add (U Q1) (U Q2)) de)) (Ex.mul (Ex.mul (U P1) (U P2)) (Ex.mul (U Q1) (U Q2)))
def C2 : Ex := Ex.sub (Ex.add sdPQ1 sdQ) (Ex.mul be (Ex.sub (Ex.div hdd sP) (Ex.div (Ex.mul hdQ (Ex.add sdPQ1 sdPQ2)) (Ex.mul sP sQ))))

def hD : Ex := Ex.div De two
def m : Ex := Ex.add be hD
def c : Ex := Ex.sq (Ex.sub one m)
def A : Ex := Ex.div one (Ex.sub (Ex.sub one m) ep)
def W1 : Ex := Ex.sq (Ex.sub hD ep)
def W2 : Ex := Ex.sq hD
def r1 : Ex := Ex.sqrt (Ex.mul A (Ex.add c W1))
def r2 : Ex := Ex.sqrt (Ex.mul A (Ex.add c W2))
def Pt : Ex := Ex.sub r1 (Ex.div (Ex.mul (Ex.sub (Ex.sq m) W2) A) (Ex.add r1 r2))

def R : Ex := Ex.sub (Ex.sub one (Ex.add be be)) De

/-- `Ψ = R · C₂ + P₂`. -/
def psi : Ex := Ex.add (Ex.mul R C2) Pt

end PsiE

/-- The region where `Ψ` is claimed positive, in coordinates `v = (β, Δ, τ, ε)`. -/
def Dom (v : Fin 4 → ℝ) : Prop :=
  0 ≤ v 0 ∧ 0 ≤ v 3 ∧ 2 * v 3 ≤ v 1 ∧ v 3 ≤ v 2 ∧ 2 * v 0 + v 1 + v 2 ≤ 1

/-- A box of four intervals. -/
abbrev Box := Fin 4 → Iv

def Box.Mem (v : Fin 4 → ℝ) (B : Box) : Prop := ∀ i, Iv.Mem (v i) (B i)

/-- Shrink a box using the linear constraints of `Dom`. -/
def tighten (B : Box) : Box :=
  let D0 := max (B 1).lo (2 * (B 3).lo)
  let t0 := max (B 2).lo (B 3).lo
  let t1 := min (B 2).hi (S - 2 * (B 0).lo - D0)
  let D1 := min (B 1).hi (S - 2 * (B 0).lo - t0)
  fun i => match i with
    | 0 => B 0
    | 1 => ⟨D0, D1⟩
    | 2 => ⟨t0, t1⟩
    | 3 => B 3

def isEmpty (B : Box) : Bool := decide ((B 1).hi < (B 1).lo) || decide ((B 2).hi < (B 2).lo)

/-- One box is certified: either it misses `Dom`, or `Ψ` has a positive lower bound on it. -/
def ok (B : Box) : Bool :=
  let T := tighten B
  isEmpty T || (match Ex.evalI PsiE.psi T with
    | some I => decide (0 < I.lo)
    | none => false)

def widest (B : Box) : Fin 4 :=
  let w0 := (B 0).hi - (B 0).lo
  let w1 := (B 1).hi - (B 1).lo
  let w2 := (B 2).hi - (B 2).lo
  let w3 := 4 * ((B 3).hi - (B 3).lo)
  if w1 ≤ w0 ∧ w2 ≤ w0 ∧ w3 ≤ w0 then 0 else if w2 ≤ w1 ∧ w3 ≤ w1 then 1 else if w3 ≤ w2 then 2 else 3

def split (B : Box) : Box × Box :=
  let j := widest B
  let I := B j
  let mid := (I.lo + I.hi) / 2
  (Function.update B j ⟨I.lo, mid⟩, Function.update B j ⟨mid, I.hi⟩)

/-- Branch and bound with a depth limit. -/
def bnb : ℕ → Box → Bool
  | 0, B => ok B
  | f + 1, B => ok B || (let p := split B; bnb f p.1 && bnb f p.2)

/-- The root box `[0, 1/2] × [0, 1] × [0, 1] × [0, 1]`. -/
def root : Box := fun i => match i with
  | 0 => ⟨0, 536870912⟩
  | 1 => ⟨0, S⟩
  | 2 => ⟨0, S⟩
  | 3 => ⟨0, S⟩

/-! ### Soundness of the branch and bound -/

lemma Iv.Mem.le {x : ℝ} {I : Iv} (h : Iv.Mem x I) : I.lo ≤ I.hi := by
  have h' : (I.lo : ℝ) ≤ I.hi := h.1.trans h.2
  exact_mod_cast h'

lemma tighten_mem {v : Fin 4 → ℝ} {B : Box} (hD : Dom v) (hB : Box.Mem v B) :
    Box.Mem v (tighten B) := by
  obtain ⟨h0, h3, h31, h32, hsum⟩ := hD
  have hS := S_real_pos
  have b0 := hB 0; have b1 := hB 1; have b2 := hB 2; have b3 := hB 3
  obtain ⟨b0l, b0h⟩ := b0; obtain ⟨b1l, b1h⟩ := b1; obtain ⟨b2l, b2h⟩ := b2; obtain ⟨b3l, b3h⟩ := b3
  have hsS : 2 * (v 0 * S) + v 1 * S + v 2 * S ≤ S := by nlinarith
  have e1 : 2 * ((B 3).lo : ℝ) ≤ v 1 * S := by nlinarith
  have e2 : ((B 3).lo : ℝ) ≤ v 2 * S := by nlinarith
  have mD : max ((B 1).lo : ℝ) (2 * (B 3).lo) ≤ v 1 * S := max_le b1l e1
  have mt : max ((B 2).lo : ℝ) ((B 3).lo) ≤ v 2 * S := max_le b2l e2
  intro i
  fin_cases i
  · exact hB 0
  · simp only [tighten, Fin.isValue, Fin.mk_one]
    constructor
    · push_cast; exact mD
    · push_cast; rw [le_min_iff]; constructor <;> linarith
  · simp only [tighten, Fin.reduceFinMk, Fin.isValue]
    constructor
    · push_cast; exact mt
    · push_cast; rw [le_min_iff]; constructor <;> linarith
  · exact hB 3

lemma isEmpty_false {v : Fin 4 → ℝ} {B : Box} (hB : Box.Mem v B) : isEmpty B = false := by
  have h1 := (hB 1).le; have h2 := (hB 2).le
  simp only [isEmpty, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  exact ⟨h1, h2⟩

lemma ok_sound {v : Fin 4 → ℝ} {B : Box} (h : ok B = true) (hB : Box.Mem v B) (hD : Dom v) :
    0 < Ex.evalR PsiE.psi v := by
  have hT := tighten_mem hD hB
  simp only [ok, isEmpty_false hT, Bool.false_or] at h
  split at h
  · rename_i I hI
    have hm := Ex.evalI_sound PsiE.psi v (tighten B) hT I hI
    have hlo : (0 : ℝ) < I.lo := by
      have : (0 : ℤ) < I.lo := of_decide_eq_true h
      exact_mod_cast this
    have hS := S_real_pos
    have := hm.1
    by_contra hneg; push Not at hneg
    nlinarith
  · exact absurd h (by simp)

lemma split_mem {v : Fin 4 → ℝ} {B : Box} (hB : Box.Mem v B) :
    Box.Mem v (split B).1 ∨ Box.Mem v (split B).2 := by
  simp only [split]
  set j := widest B
  obtain ⟨hl, hh⟩ := hB j
  rcases le_total (v j * S) ((((B j).lo + (B j).hi) / 2 : ℤ) : ℝ) with hm | hm
  · left
    intro i
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]; exact ⟨hl, hm⟩
    · rw [Function.update_of_ne hij]; exact hB i
  · right
    intro i
    by_cases hij : i = j
    · subst hij; rw [Function.update_self]; exact ⟨hm, hh⟩
    · rw [Function.update_of_ne hij]; exact hB i

theorem bnb_sound : ∀ (f : ℕ) (B : Box), bnb f B = true →
    ∀ v, Box.Mem v B → Dom v → 0 < Ex.evalR PsiE.psi v := by
  intro f
  induction f with
  | zero => intro B h v hB hD; exact ok_sound h hB hD
  | succ f ih =>
    intro B h v hB hD
    simp only [bnb, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ok_sound h hB hD
    · rcases split_mem hB with hm | hm
      · exact ih _ h1 v hm hD
      · exact ih _ h2 v hm hD

lemma root_mem {v : Fin 4 → ℝ} (hD : Dom v) : Box.Mem v root := by
  obtain ⟨h0, h3, h31, h32, hsum⟩ := hD
  have hS : (S : ℝ) = 1073741824 := by simp [S]
  intro i
  fin_cases i <;> simp only [root, Iv.Mem, hS] <;> push_cast <;> constructor <;> nlinarith

set_option maxRecDepth 100000 in
/-- The kernel-checked branch and bound: 1,503 box evaluations. -/
theorem bnb_root : bnb 30 root = true := by decide +kernel

/-- **`Ψ > 0` on the whole region `Dom`.** -/
theorem psi_pos {v : Fin 4 → ℝ} (hD : Dom v) : 0 < Ex.evalR PsiE.psi v :=
  bnb_sound 30 root bnb_root v (root_mem hD) hD

end AsoTuran.IA

-- ===== AsoTuran/Exchange.lean =====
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

end

-- ===== AsoTuran/ExchangeMain.lean =====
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

end

-- ===== AsoTuran/RealFacts.lean =====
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

end

-- ===== AsoTuran/Graph.lean =====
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

end

-- ===== AsoTuran/Multi.lean =====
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

end

-- ===== AsoTuran/Parts.lean =====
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

end

-- ===== AsoTuran/Main.lean =====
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

end

-- ===== The two Challenge theorems =====

namespace AsoTuran

open SimpleGraph

open Classical in
/-- **Xu–Das–Bera, Conjecture 4.1.** Let `G` be a `k`-partite graph of order `n ≥ 3` with no component isomorphic
to `P₂`. Then `ASO(G) ≤ ASO(Tₙ(k))`, with equality if and only if `G ≅ Tₙ(k)`. -/
theorem conjecture_4_1 {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hk : G.Colorable k)
    (hP₂ : ∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) :
    aso G ≤ aso (turanGraph (Fintype.card V) k) ∧
      (aso G = aso (turanGraph (Fintype.card V) k) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) k)) :=
  main k G hn hk hP₂

/-- Conjecture 4.1 for connected graphs, the setting in which the paper's abstract defines `ASO`. -/
theorem conjecture_4_1_connected {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hk : G.Colorable k) (hc : G.Connected) :
    aso G ≤ aso (turanGraph (Fintype.card V) k) ∧
      (aso G = aso (turanGraph (Fintype.card V) k) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) k)) :=
  main k G hn hk (connected_noP2 G hn hc)

end AsoTuran

end
