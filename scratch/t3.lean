import AsoTuran.Psi
open AsoTuran.IA
set_option maxRecDepth 100000 in
theorem bnb_root : bnb 30 root = true := by decide +kernel
