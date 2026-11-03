import Mathlib

/-!
# Apéry numbers (A005258) and their moments (A357559 family)

`F M k = (-1)^(M+k) * C(M,k) * C(M+k,k)^2`, `A M = ∑_{k ≤ M} F M k` (Apéry numbers for ζ(2)),
`S m M = ∑_{k ≤ M} k^m F M k` (Bala's moments; `S 0 = A`, `S 3` is OEIS A357559).
Shared definitions for the Bala357559 modules. Do not modify without rebuilding dependants.
-/

namespace Apery

/-- Apéry summand. -/
def F (M k : ℕ) : ℤ := (-1) ^ (M + k) * (M.choose k : ℤ) * ((M + k).choose k : ℤ) ^ 2

/-- Apéry numbers A005258: 1, 3, 19, 147, 1251, … -/
def A (M : ℕ) : ℤ := ∑ k ∈ Finset.range (M + 1), F M k

/-- Bala's moments `S m M = ∑_k k^m F M k`. -/
def S (m M : ℕ) : ℤ := ∑ k ∈ Finset.range (M + 1), (k : ℤ) ^ m * F M k

theorem S_zero (M : ℕ) : S 0 M = A M := by
  simp [S, A]

example : A 0 = 1 := by decide
example : A 1 = 3 := by decide
example : A 2 = 19 := by decide
example : A 3 = 147 := by decide
example : A 4 = 1251 := by decide
example : S 1 1 = 4 := by decide
example : S 2 2 = 126 := by decide
example : S 3 2 = 8 * 36 - 18 := by decide

end Apery
