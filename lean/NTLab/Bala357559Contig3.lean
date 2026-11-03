import NTLab.Bala357559Contig

/-!
# Contiguity relation for Bala's third moment `S 3 M`

We prove, for `M ≥ 1`,

  `5 (M+2)(M+3) S₃(M) = M² (M+1) (3 (7M² + 5M + 1) A(M) + (2M² + 1) A(M-1))`

where `A` are the Apéry numbers for ζ(2) and `S₃(M) = ∑ k³ F M k`.

The proof is a Gosper/Zeilberger style telescoping argument over `ℚ`, exactly as in
`NTLab.Bala357559Contig`: with `g M k = k³ P(M,k) / (M+k)² · F M k` for an explicit
polynomial `P`, one has
`g M (k+1) - g M k = 5(M+2)(M+3) k³ F M k - 3M²(M+1)(7M²+5M+1) F M k - M²(M+1)(2M²+1) F (M-1) k`
for every `k`, and both boundary terms `g M 0`, `g M (M+1)` vanish.
-/

open Apery
open Bala357559Contig

namespace Bala357559Contig3

/-! ### The Gosper certificate over `ℚ` -/

/-- Polynomial part of the certificate. -/
noncomputable def P (M k : ℕ) : ℚ :=
  19 * (M : ℚ) ^ 4 + 25 * (M : ℚ) ^ 3 * k + 9 * (M : ℚ) ^ 3 + 15 * (M : ℚ) ^ 2 * (k : ℚ) ^ 2
    + 10 * (M : ℚ) ^ 2 * k - 8 * (M : ℚ) ^ 2 + 5 * (M : ℚ) * (k : ℚ) ^ 3
    + 15 * (M : ℚ) * (k : ℚ) ^ 2 - 25 * (M : ℚ) * k + 7 * M
    + 10 * (k : ℚ) ^ 3 - 15 * (k : ℚ) ^ 2 + 5 * k

/-- Certificate term. -/
noncomputable def g (M k : ℕ) : ℚ :=
  (k : ℚ) ^ 3 * P M k / ((M : ℚ) + k) ^ 2 * (F M k : ℚ)

/-- Summand of the contiguity relation. -/
noncomputable def r (M k : ℕ) : ℚ :=
  5 * ((M : ℚ) + 2) * ((M : ℚ) + 3) * (k : ℚ) ^ 3 * (F M k : ℚ)
    - 3 * (M : ℚ) ^ 2 * ((M : ℚ) + 1) * (7 * (M : ℚ) ^ 2 + 5 * M + 1) * (F M k : ℚ)
    - (M : ℚ) ^ 2 * ((M : ℚ) + 1) * (2 * (M : ℚ) ^ 2 + 1) * (F (M - 1) k : ℚ)

lemma g_succ_sub (M k : ℕ) (hM : 1 ≤ M) : g M (k + 1) - g M k = r M k := by
  have hMpos : (0 : ℚ) < M := by exact_mod_cast hM
  have hk : ((k : ℚ) + 1) ^ 3 ≠ 0 := by positivity
  have hMk : ((M : ℚ) + k) ^ 2 ≠ 0 := by positivity
  have hMk1 : ((M : ℚ) + k + 1) ^ 2 ≠ 0 := by positivity
  have e1 : (F M (k + 1) : ℚ)
      = -((M : ℚ) - k) * ((M : ℚ) + k + 1) ^ 2 * (F M k : ℚ) / ((k : ℚ) + 1) ^ 3 := by
    rw [eq_div_iff hk]
    have h := congrArg (Int.cast : ℤ → ℚ) (F_succ_k M k)
    push_cast at h
    linear_combination h
  have e2 : (F (M - 1) k : ℚ) = (M : ℚ) * ((k : ℚ) - M) * (F M k : ℚ) / ((M : ℚ) + k) ^ 2 := by
    rw [eq_div_iff hMk]
    have h := congrArg (Int.cast : ℤ → ℚ) (F_pred_M M k hM)
    push_cast at h
    linear_combination h
  unfold g r P
  rw [e1, e2]
  push_cast
  field_simp
  ring

lemma g_zero (M : ℕ) : g M 0 = 0 := by
  simp [g]

lemma g_top (M : ℕ) : g M (M + 1) = 0 := by
  simp [g, F_succ_self]

lemma sum_r (M : ℕ) (hM : 1 ≤ M) : ∑ k ∈ Finset.range (M + 1), r M k = 0 := by
  have h := Finset.sum_range_sub (fun k => g M k) (M + 1)
  simp only [g_top, g_zero, sub_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  exact (g_succ_sub M k hM).symm

/-! ### Main theorem -/

theorem contig3 (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)) := by
  have hsum := sum_r M hM
  have hsplit : ∑ k ∈ Finset.range (M + 1), r M k
      = 5 * ((M : ℚ) + 2) * ((M : ℚ) + 3)
            * ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 3 * (F M k : ℚ))
        - 3 * (M : ℚ) ^ 2 * ((M : ℚ) + 1) * (7 * (M : ℚ) ^ 2 + 5 * M + 1)
            * ∑ k ∈ Finset.range (M + 1), (F M k : ℚ)
        - (M : ℚ) ^ 2 * ((M : ℚ) + 1) * (2 * (M : ℚ) ^ 2 + 1)
            * ∑ k ∈ Finset.range (M + 1), (F (M - 1) k : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold r
    ring
  have hS : (S 3 M : ℚ) = ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 3 * (F M k : ℚ)) := by
    unfold S
    push_cast
    rfl
  have hA : (A M : ℚ) = ∑ k ∈ Finset.range (M + 1), (F M k : ℚ) := by
    unfold A
    push_cast
    rfl
  rw [hsplit, ← hS, ← hA, sum_F_pred M hM] at hsum
  have h : ((5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M : ℤ) : ℚ)
      = (((M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)) : ℤ) : ℚ) := by
    push_cast
    linear_combination hsum
  exact_mod_cast h

end Bala357559Contig3

/-- Top-level restatement of the target theorem. -/
theorem contig3 (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)) :=
  Bala357559Contig3.contig3 M hM

-- Sanity check (M = 2): 5·4·5·270 = 27000 = 4·3·(3·39·19 + 9·3).
example : 5 * ((2 : ℤ) + 2) * ((2 : ℤ) + 3) * Apery.S 3 2
    = 2 ^ 2 * (2 + 1) * (3 * (7 * 2 ^ 2 + 5 * 2 + 1) * Apery.A 2 + (2 * 2 ^ 2 + 1) * Apery.A 1) := by
  decide

