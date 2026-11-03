import NTLab.Bala357559Contig

/-!
# Contiguity relation for Bala's fifth moment `S 5 M`

We prove, for `M ≥ 1`,

  `5 (M+2)(M+3)(M+4)(M+5) S₅(M)
     = M² (M+1)² ((55M⁵ + 160M⁴ + 260M³ + 125M² + 3M − 12) A(M)
                  + (5M⁵ + 10M⁴ + 15M³ + M − 4) A(M-1))`

where `A` are the Apéry numbers for ζ(2) and `S₅(M) = ∑ k⁵ F M k`.

The proof is a Gosper/Zeilberger style telescoping argument over `ℚ`, exactly as in
`NTLab.Bala357559Contig`, `NTLab.Bala357559Contig3` and `NTLab.Bala357559Contig4`: with
`g M k = k³ P(M,k) / (M+k)² · F M k` for an explicit polynomial `P`, one has
`g M (k+1) - g M k = r M k` for every `k`, and both boundary terms `g M 0`, `g M (M+1)` vanish.
-/

open Apery
open Bala357559Contig

namespace Bala357559Contig5

/-! ### The Gosper certificate over `ℚ` -/

/-- Polynomial part of the certificate. -/
noncomputable def P (M k : ℕ) : ℚ :=
  50 * (M : ℚ) ^ 8 + 65 * (M : ℚ) ^ 7 * k + 185 * (M : ℚ) ^ 7
    + 40 * (M : ℚ) ^ 6 * (k : ℚ) ^ 2 + 230 * (M : ℚ) ^ 6 * k + 325 * (M : ℚ) ^ 6
    + 25 * (M : ℚ) ^ 5 * (k : ℚ) ^ 3 + 135 * (M : ℚ) ^ 5 * (k : ℚ) ^ 2
    + 370 * (M : ℚ) ^ 5 * k + 235 * (M : ℚ) ^ 5
    + 15 * (M : ℚ) ^ 4 * (k : ℚ) ^ 4 + 105 * (M : ℚ) ^ 4 * (k : ℚ) ^ 3
    + 110 * (M : ℚ) ^ 4 * (k : ℚ) ^ 2 + 290 * (M : ℚ) ^ 4 * k - 23 * (M : ℚ) ^ 4
    + 5 * (M : ℚ) ^ 3 * (k : ℚ) ^ 5 + 100 * (M : ℚ) ^ 3 * (k : ℚ) ^ 4
    + 20 * (M : ℚ) ^ 3 * (k : ℚ) ^ 3 - 25 * (M : ℚ) ^ 3 * (k : ℚ) ^ 2
    + 110 * (M : ℚ) ^ 3 * k - 89 * (M : ℚ) ^ 3
    + 45 * (M : ℚ) ^ 2 * (k : ℚ) ^ 5 + 165 * (M : ℚ) ^ 2 * (k : ℚ) ^ 4
    - 380 * (M : ℚ) ^ 2 * (k : ℚ) ^ 3 + 165 * (M : ℚ) ^ 2 * (k : ℚ) ^ 2
    + 40 * (M : ℚ) ^ 2 * k - 49 * (M : ℚ) ^ 2
    + 130 * (M : ℚ) * (k : ℚ) ^ 5 - 100 * (M : ℚ) * (k : ℚ) ^ 4
    - 300 * (M : ℚ) * (k : ℚ) ^ 3 + 325 * (M : ℚ) * (k : ℚ) ^ 2
    - 35 * (M : ℚ) * k - 28 * (M : ℚ)
    + 120 * (k : ℚ) ^ 5 - 300 * (k : ℚ) ^ 4 + 200 * (k : ℚ) ^ 3 - 20 * (k : ℚ)

/-- Certificate term. -/
noncomputable def g (M k : ℕ) : ℚ :=
  (k : ℚ) ^ 3 * P M k / ((M : ℚ) + k) ^ 2 * (F M k : ℚ)

/-- Summand of the contiguity relation. -/
noncomputable def r (M k : ℕ) : ℚ :=
  5 * ((M : ℚ) + 2) * ((M : ℚ) + 3) * ((M : ℚ) + 4) * ((M : ℚ) + 5) * (k : ℚ) ^ 5 * (F M k : ℚ)
    - (M : ℚ) ^ 2 * ((M : ℚ) + 1) ^ 2
        * (55 * (M : ℚ) ^ 5 + 160 * (M : ℚ) ^ 4 + 260 * (M : ℚ) ^ 3 + 125 * (M : ℚ) ^ 2 + 3 * M - 12)
        * (F M k : ℚ)
    - (M : ℚ) ^ 2 * ((M : ℚ) + 1) ^ 2
        * (5 * (M : ℚ) ^ 5 + 10 * (M : ℚ) ^ 4 + 15 * (M : ℚ) ^ 3 + M - 4)
        * (F (M - 1) k : ℚ)

set_option maxHeartbeats 2000000 in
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

theorem contig5 (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * ((M : ℤ) + 5) * Apery.S 5 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((55 * (M : ℤ) ^ 5 + 160 * (M : ℤ) ^ 4 + 260 * (M : ℤ) ^ 3 + 125 * (M : ℤ) ^ 2 + 3 * M - 12) * Apery.A M
          + (5 * (M : ℤ) ^ 5 + 10 * (M : ℤ) ^ 4 + 15 * (M : ℤ) ^ 3 + M - 4) * Apery.A (M - 1)) := by
  have hsum := sum_r M hM
  have hsplit : ∑ k ∈ Finset.range (M + 1), r M k
      = 5 * ((M : ℚ) + 2) * ((M : ℚ) + 3) * ((M : ℚ) + 4) * ((M : ℚ) + 5)
            * ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 5 * (F M k : ℚ))
        - (M : ℚ) ^ 2 * ((M : ℚ) + 1) ^ 2
            * (55 * (M : ℚ) ^ 5 + 160 * (M : ℚ) ^ 4 + 260 * (M : ℚ) ^ 3 + 125 * (M : ℚ) ^ 2 + 3 * M - 12)
            * ∑ k ∈ Finset.range (M + 1), (F M k : ℚ)
        - (M : ℚ) ^ 2 * ((M : ℚ) + 1) ^ 2
            * (5 * (M : ℚ) ^ 5 + 10 * (M : ℚ) ^ 4 + 15 * (M : ℚ) ^ 3 + M - 4)
            * ∑ k ∈ Finset.range (M + 1), (F (M - 1) k : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold r
    ring
  have hS : (S 5 M : ℚ) = ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 5 * (F M k : ℚ)) := by
    unfold S
    push_cast
    rfl
  have hA : (A M : ℚ) = ∑ k ∈ Finset.range (M + 1), (F M k : ℚ) := by
    unfold A
    push_cast
    rfl
  rw [hsplit, ← hS, ← hA, sum_F_pred M hM] at hsum
  have h : ((5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * ((M : ℤ) + 5) * Apery.S 5 M : ℤ) : ℚ)
      = (((M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((55 * (M : ℤ) ^ 5 + 160 * (M : ℤ) ^ 4 + 260 * (M : ℤ) ^ 3 + 125 * (M : ℤ) ^ 2 + 3 * M - 12) * Apery.A M
          + (5 * (M : ℤ) ^ 5 + 10 * (M : ℤ) ^ 4 + 15 * (M : ℤ) ^ 3 + M - 4) * Apery.A (M - 1)) : ℤ) : ℚ) := by
    push_cast
    linear_combination hsum
  exact_mod_cast h

end Bala357559Contig5

/-- Top-level restatement of the target theorem. -/
theorem contig5 (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * ((M : ℤ) + 5) * Apery.S 5 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((55 * (M : ℤ) ^ 5 + 160 * (M : ℤ) ^ 4 + 260 * (M : ℤ) ^ 3 + 125 * (M : ℤ) ^ 2 + 3 * M - 12) * Apery.A M
          + (5 * (M : ℤ) ^ 5 + 10 * (M : ℤ) ^ 4 + 15 * (M : ℤ) ^ 3 + M - 4) * Apery.A (M - 1)) :=
  Bala357559Contig5.contig5 M hM

#print axioms contig5

-- Sanity check (M = 2).
example : 5 * ((2 : ℤ) + 2) * ((2 : ℤ) + 3) * ((2 : ℤ) + 4) * ((2 : ℤ) + 5) * Apery.S 5 2
    = 2 ^ 2 * (2 + 1) ^ 2 * ((55 * 2 ^ 5 + 160 * 2 ^ 4 + 260 * 2 ^ 3 + 125 * 2 ^ 2 + 3 * 2 - 12) * Apery.A 2
        + (5 * 2 ^ 5 + 10 * 2 ^ 4 + 15 * 2 ^ 3 + 2 - 4) * Apery.A 1) := by
  decide
