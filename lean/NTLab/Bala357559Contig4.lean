import NTLab.Bala357559Contig

/-!
# Contiguity relation for Bala's fourth moment `S 4 M`

We prove, for `M ≥ 1`,

  `5 (M+2)(M+3)(M+4) S₄(M)
     = M³ (M+1) ((34M³ + 74M² + 70M + 21) A(M) + 3 (M³ + M² − 1) A(M-1))`

where `A` are the Apéry numbers for ζ(2) and `S₄(M) = ∑ k⁴ F M k`.

The proof is a Gosper/Zeilberger style telescoping argument over `ℚ`, exactly as in
`NTLab.Bala357559Contig` and `NTLab.Bala357559Contig3`: with
`g M k = k³ P(M,k) / (M+k)² · F M k` for an explicit polynomial `P`, one has
`g M (k+1) - g M k = r M k` for every `k`, and both boundary terms `g M 0`, `g M (M+1)` vanish.
-/

open Apery
open Bala357559Contig

namespace Bala357559Contig4

/-! ### The Gosper certificate over `ℚ` -/

/-- Polynomial part of the certificate. -/
noncomputable def P (M k : ℕ) : ℚ :=
  31 * (M : ℚ) ^ 6 + 40 * (M : ℚ) ^ 5 * k + 62 * (M : ℚ) ^ 5
    + 25 * (M : ℚ) ^ 4 * (k : ℚ) ^ 2 + 70 * (M : ℚ) ^ 4 * k + 46 * (M : ℚ) ^ 4
    + 15 * (M : ℚ) ^ 3 * (k : ℚ) ^ 3 + 45 * (M : ℚ) ^ 3 * (k : ℚ) ^ 2
    + 15 * (M : ℚ) ^ 3 * k + 19 * (M : ℚ) ^ 3
    + 5 * (M : ℚ) ^ 2 * (k : ℚ) ^ 4 + 50 * (M : ℚ) ^ 2 * (k : ℚ) ^ 3
    - 45 * (M : ℚ) ^ 2 * (k : ℚ) ^ 2 + 5 * (M : ℚ) ^ 2 * k + 9 * (M : ℚ) ^ 2
    + 25 * (M : ℚ) * (k : ℚ) ^ 4 + 10 * (M : ℚ) * (k : ℚ) ^ 3
    - 80 * (M : ℚ) * (k : ℚ) ^ 2 + 45 * (M : ℚ) * k
    + 30 * (k : ℚ) ^ 4 - 60 * (k : ℚ) ^ 3 + 30 * (k : ℚ) ^ 2

/-- Certificate term. -/
noncomputable def g (M k : ℕ) : ℚ :=
  (k : ℚ) ^ 3 * P M k / ((M : ℚ) + k) ^ 2 * (F M k : ℚ)

/-- Summand of the contiguity relation. -/
noncomputable def r (M k : ℕ) : ℚ :=
  5 * ((M : ℚ) + 2) * ((M : ℚ) + 3) * ((M : ℚ) + 4) * (k : ℚ) ^ 4 * (F M k : ℚ)
    - (M : ℚ) ^ 3 * ((M : ℚ) + 1)
        * (34 * (M : ℚ) ^ 3 + 74 * (M : ℚ) ^ 2 + 70 * M + 21) * (F M k : ℚ)
    - (M : ℚ) ^ 3 * ((M : ℚ) + 1) * (3 * ((M : ℚ) ^ 3 + (M : ℚ) ^ 2 - 1)) * (F (M - 1) k : ℚ)

set_option maxHeartbeats 1000000 in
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

theorem contig4 (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * Apery.S 4 M
      = (M : ℤ) ^ 3 * ((M : ℤ) + 1) * ((34 * (M : ℤ) ^ 3 + 74 * (M : ℤ) ^ 2 + 70 * M + 21) * Apery.A M
          + 3 * ((M : ℤ) ^ 3 + (M : ℤ) ^ 2 - 1) * Apery.A (M - 1)) := by
  have hsum := sum_r M hM
  have hsplit : ∑ k ∈ Finset.range (M + 1), r M k
      = 5 * ((M : ℚ) + 2) * ((M : ℚ) + 3) * ((M : ℚ) + 4)
            * ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 4 * (F M k : ℚ))
        - (M : ℚ) ^ 3 * ((M : ℚ) + 1) * (34 * (M : ℚ) ^ 3 + 74 * (M : ℚ) ^ 2 + 70 * M + 21)
            * ∑ k ∈ Finset.range (M + 1), (F M k : ℚ)
        - (M : ℚ) ^ 3 * ((M : ℚ) + 1) * (3 * ((M : ℚ) ^ 3 + (M : ℚ) ^ 2 - 1))
            * ∑ k ∈ Finset.range (M + 1), (F (M - 1) k : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold r
    ring
  have hS : (S 4 M : ℚ) = ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 4 * (F M k : ℚ)) := by
    unfold S
    push_cast
    rfl
  have hA : (A M : ℚ) = ∑ k ∈ Finset.range (M + 1), (F M k : ℚ) := by
    unfold A
    push_cast
    rfl
  rw [hsplit, ← hS, ← hA, sum_F_pred M hM] at hsum
  have h : ((5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * Apery.S 4 M : ℤ) : ℚ)
      = (((M : ℤ) ^ 3 * ((M : ℤ) + 1) * ((34 * (M : ℤ) ^ 3 + 74 * (M : ℤ) ^ 2 + 70 * M + 21) * Apery.A M
          + 3 * ((M : ℤ) ^ 3 + (M : ℤ) ^ 2 - 1) * Apery.A (M - 1)) : ℤ) : ℚ) := by
    push_cast
    linear_combination hsum
  exact_mod_cast h

end Bala357559Contig4

/-- Top-level restatement of the target theorem. -/
theorem contig4 (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * Apery.S 4 M
      = (M : ℤ) ^ 3 * ((M : ℤ) + 1) * ((34 * (M : ℤ) ^ 3 + 74 * (M : ℤ) ^ 2 + 70 * M + 21) * Apery.A M
          + 3 * ((M : ℤ) ^ 3 + (M : ℤ) ^ 2 - 1) * Apery.A (M - 1)) :=
  Bala357559Contig4.contig4 M hM

#print axioms contig4

-- Sanity check (M = 2).
example : 5 * ((2 : ℤ) + 2) * ((2 : ℤ) + 3) * ((2 : ℤ) + 4) * Apery.S 4 2
    = 2 ^ 3 * (2 + 1) * ((34 * 2 ^ 3 + 74 * 2 ^ 2 + 70 * 2 + 21) * Apery.A 2
        + 3 * (2 ^ 3 + 2 ^ 2 - 1) * Apery.A 1) := by
  decide
