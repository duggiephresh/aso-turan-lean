import AsoTuran.Psi
open AsoTuran.IA
def cnt : ℕ → Box → ℕ × Bool
  | 0, B => (1, ok B)
  | f + 1, B => if ok B then (1, true) else
      let p := split B; let a := cnt f p.1; let b := cnt f p.2; (1 + a.1 + b.1, a.2 && b.2)
#eval cnt 30 root
