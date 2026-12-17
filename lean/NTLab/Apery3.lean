import Mathlib

/-!
# Apéry numbers for ζ(3) (A005259) and their moments (A357512 family)

`G M k = C(M,k)^2 * C(M+k,k)^2`, `B M = ∑_{k ≤ M} G M k` (Apéry numbers for ζ(3): 1, 5, 73, 1445, …),
`U w M = ∑_{k ≤ M} k^w G M k` (Bala's moments; `U 0 = B`, `U 1` is OEIS A357510, `U 5` is OEIS A357512).
Shared definitions for the Bala357512 modules. Do not modify without rebuilding dependants.
-/

namespace Apery3

/-- Apéry summand for ζ(3). -/
def G (M k : ℕ) : ℤ := (M.choose k : ℤ) ^ 2 * ((M + k).choose k : ℤ) ^ 2

/-- Apéry numbers A005259: 1, 5, 73, 1445, 33001, … -/
def B (M : ℕ) : ℤ := ∑ k ∈ Finset.range (M + 1), G M k

/-- Bala's moments `U w M = ∑_k k^w G M k`. -/
def U (w M : ℕ) : ℤ := ∑ k ∈ Finset.range (M + 1), (k : ℤ) ^ w * G M k

theorem U_zero (M : ℕ) : U 0 M = B M := by
  simp [U, B]

example : B 0 = 1 := by decide
example : B 1 = 5 := by decide
example : B 2 = 73 := by decide
example : B 3 = 1445 := by decide
example : B 4 = 33001 := by decide
example : U 1 2 = 108 := by decide
example : U 5 1 = 4 := by decide
example : U 5 2 = 1188 := by decide
example : U 5 3 = 126144 := by decide

end Apery3
