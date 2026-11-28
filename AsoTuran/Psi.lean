import AsoTuran.Interval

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
