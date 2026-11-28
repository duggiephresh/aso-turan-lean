import Mathlib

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
