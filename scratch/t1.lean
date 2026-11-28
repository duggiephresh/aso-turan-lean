def iterF : Nat → Nat → Nat → Nat
  | 0, _, g => g
  | f+1, n, g => let nx := (g + n / g) / 2; if nx < g then iterF f n nx else g
def isq (n : Nat) : Nat := iterF 100 n (1 <<< (n.log2 / 2 + 1))
theorem t : isq (12345678901234567890123 * 1073741824) = 3640888872504888 := by decide +kernel
example : Nat.log2 (2^200+5) = 200 := by decide +kernel
