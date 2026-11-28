# ASO Turán formalisation: progress log

## M1 (done): Challenge.lean
Statement reviewed against the paper text (independent agent review: faithful, not weaker).

## M3 + M4 (done, in a new form): Psi > 0, kernel-checked
Design change from the informal proof: instead of the NEAR/FAR integral bounds and the separate small-n
check, E* is rewritten EXACTLY (divided differences, no calculus) as
  E*(n,a,b,t) = sqrt(n) * (a-b-1) * Psi(b/n, (a-b)/n, t/n, 1/n),
with Psi an explicit algebraic expression (six square roots, no division by eps or delta).
Psi > 0 on the whole compact region {beta>=0, eps>=0, Delta>=2eps, tau>=eps, 2beta+Delta+tau<=1}
covers ALL n >= 3 at once (no small-case split).
- AsoTuran/Interval.lean: fixed-point (2^-30) integer interval arithmetic, outward rounding,
  soundness proofs for + - * / sq sqrt and for an expression evaluator.
- AsoTuran/Psi.lean: Psi as an expression, tighten/split/branch-and-bound, soundness proof,
  `bnb_root : bnb 30 root = true := by decide +kernel` (1,503 box evaluations, ~55 s kernel),
  `psi_pos`.
Numerical identity check: scripts/psi_check.py (rel. error 6e-47 on 2000 random instances).

## Theorem E* (done)
- AsoTuran/Exchange.lean, AsoTuran/ExchangeMain.lean: exact identity
  E*(n, n(β+Δ), nβ, nτ) = √n (nΔ − 1) Ψ(β,Δ,τ,1/n) (`Estar_scaled`, divided differences, no calculus) and
  `Estar_pos`: 0 < E*(n,a,b,t) for real b ≥ 0, a ≥ b+2, t ≥ 1, a+b+t ≤ n.
