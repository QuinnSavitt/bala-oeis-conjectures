import NTLab.Apery

/-!
# Contiguity relation for Bala's second moment `S 2 M`

We prove, for `M ≥ 1`,

  `5 (M+2) S₂(M) = M² ((13 M + 7) A(M) + (M - 1) A(M-1))`

where `A` are the Apéry numbers for ζ(2) and `S₂(M) = ∑ k² F M k`.

The proof is a Gosper/Zeilberger style telescoping argument over `ℚ`:
with `g M k = k³ (12M² + 15Mk - 7M + 5k² - 5k) / (M+k)² · F M k` one has
`g M (k+1) - g M k = 5(M+2) k² F M k - M²(13M+7) F M k - M²(M-1) F (M-1) k`
for every `k`, and both boundary terms `g M 0`, `g M (M+1)` vanish.
-/

open Apery

namespace Bala357559Contig

/-! ### Ratio lemmas (valid for all `k`, as integer identities) -/

/-- Forward shift in `k`. -/
lemma F_succ_k (M k : ℕ) :
    ((k : ℤ) + 1) ^ 3 * F M (k + 1) = -((M : ℤ) - k) * ((M : ℤ) + k + 1) ^ 2 * F M k := by
  have h1 : (M.choose (k + 1) : ℤ) * ((k : ℤ) + 1) = (M.choose k : ℤ) * ((M : ℤ) - k) := by
    rcases le_or_gt k M with hk | hk
    · have h := Nat.choose_succ_right_eq M k
      have e : ((M - k : ℕ) : ℤ) = (M : ℤ) - k := Nat.cast_sub hk
      rw [← e]
      exact_mod_cast h
    · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have h2 : ((M + (k + 1)).choose (k + 1) : ℤ) * ((k : ℤ) + 1)
      = ((M : ℤ) + k + 1) * ((M + k).choose k : ℤ) := by
    -- `(n+1).choose (k+1) * (k+1) = n.choose k * (n+1)` with `n = M + k`
    have h : (M + k + 1).choose (k + 1) * (k + 1) = (M + k).choose k * (M + k + 1) :=
      (Nat.choose_succ_right_eq (M + k + 1) k).trans (Nat.choose_mul_succ_eq (M + k) k).symm
    have e : M + (k + 1) = M + k + 1 := by ring
    rw [e]
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    linear_combination h'
  unfold F
  linear_combination
    (-(-1 : ℤ) ^ (M + k)) *
      (((((M + (k + 1)).choose (k + 1) : ℤ)) * ((k : ℤ) + 1)) ^ 2 * h1
        + (M.choose k : ℤ) * ((M : ℤ) - k)
            * ((((M + (k + 1)).choose (k + 1) : ℤ)) * ((k : ℤ) + 1)
                + ((M : ℤ) + k + 1) * ((M + k).choose k : ℤ)) * h2)

/-- Backward shift in `M`. -/
lemma F_pred_M (M k : ℕ) (hM : 1 ≤ M) :
    ((M : ℤ) + k) ^ 2 * F (M - 1) k = (M : ℤ) * ((k : ℤ) - M) * F M k := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (N.choose k : ℤ) * ((N : ℤ) + 1) = ((N + 1).choose k : ℤ) * ((N : ℤ) + 1 - k) := by
    rcases le_or_gt k (N + 1) with hk | hk
    · have h := Nat.choose_mul_succ_eq N k
      have e : ((N + 1 - k : ℕ) : ℤ) = (N : ℤ) + 1 - k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [← e]
      exact_mod_cast h
    · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have h2 : ((N + k).choose k : ℤ) * ((N : ℤ) + k + 1)
      = ((N + 1 + k).choose k : ℤ) * ((N : ℤ) + 1) := by
    have h := Nat.choose_mul_succ_eq (N + k) k
    have e1 : N + k + 1 = N + 1 + k := by ring
    have e2 : N + 1 + k - k = N + 1 := by omega
    rw [e1, e2] at h
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    linear_combination h'
  unfold F
  push_cast
  linear_combination
    ((-1 : ℤ) ^ (N + k)) *
      ((N.choose k : ℤ)
          * ((((N + k).choose k : ℤ) * ((N : ℤ) + k + 1))
              + ((N + 1 + k).choose k : ℤ) * ((N : ℤ) + 1)) * h2
        + ((N : ℤ) + 1) * ((N + 1 + k).choose k : ℤ) ^ 2 * h1)

/-- `F M (M+1) = 0`. -/
lemma F_succ_self (M : ℕ) : F M (M + 1) = 0 := by
  simp [F, Nat.choose_succ_self]

/-! ### The Gosper certificate over `ℚ` -/

/-- Certificate term. -/
noncomputable def g (M k : ℕ) : ℚ :=
  (k : ℚ) ^ 3 * (12 * (M : ℚ) ^ 2 + 15 * (M : ℚ) * k - 7 * M + 5 * (k : ℚ) ^ 2 - 5 * k)
    / ((M : ℚ) + k) ^ 2 * (F M k : ℚ)

/-- Summand of the contiguity relation. -/
noncomputable def r (M k : ℕ) : ℚ :=
  5 * ((M : ℚ) + 2) * (k : ℚ) ^ 2 * (F M k : ℚ)
    - (M : ℚ) ^ 2 * (13 * (M : ℚ) + 7) * (F M k : ℚ)
    - (M : ℚ) ^ 2 * ((M : ℚ) - 1) * (F (M - 1) k : ℚ)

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
  unfold g r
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

/-- The sum of `F (M-1) k` over `k ≤ M` is `A (M-1)` (the `k = M` term vanishes). -/
lemma sum_F_pred (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range (M + 1), (F (M - 1) k : ℚ) = (A (M - 1) : ℚ) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, F_succ_self]
  simp [A]

/-! ### Main theorem -/

theorem contig2 (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * Apery.S 2 M
      = (M : ℤ) ^ 2 * ((13 * (M : ℤ) + 7) * Apery.A M + ((M : ℤ) - 1) * Apery.A (M - 1)) := by
  have hsum := sum_r M hM
  have hsplit : ∑ k ∈ Finset.range (M + 1), r M k
      = 5 * ((M : ℚ) + 2) * ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 2 * (F M k : ℚ))
        - (M : ℚ) ^ 2 * (13 * (M : ℚ) + 7) * ∑ k ∈ Finset.range (M + 1), (F M k : ℚ)
        - (M : ℚ) ^ 2 * ((M : ℚ) - 1) * ∑ k ∈ Finset.range (M + 1), (F (M - 1) k : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold r
    ring
  have hS : (S 2 M : ℚ) = ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 2 * (F M k : ℚ)) := by
    unfold S
    push_cast
    rfl
  have hA : (A M : ℚ) = ∑ k ∈ Finset.range (M + 1), (F M k : ℚ) := by
    unfold A
    push_cast
    rfl
  rw [hsplit, ← hS, ← hA, sum_F_pred M hM] at hsum
  have h : ((5 * ((M : ℤ) + 2) * Apery.S 2 M : ℤ) : ℚ)
      = (((M : ℤ) ^ 2 * ((13 * (M : ℤ) + 7) * Apery.A M + ((M : ℤ) - 1) * Apery.A (M - 1)) : ℤ) : ℚ) := by
    push_cast
    linear_combination hsum
  exact_mod_cast h

end Bala357559Contig

/-- Top-level restatement of the target theorem. -/
theorem contig2 (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * Apery.S 2 M
      = (M : ℤ) ^ 2 * ((13 * (M : ℤ) + 7) * Apery.A M + ((M : ℤ) - 1) * Apery.A (M - 1)) :=
  Bala357559Contig.contig2 M hM

-- Sanity checks.
example : 5 * ((2 : ℤ) + 2) * Apery.S 2 2 = 2 ^ 2 * ((13 * 2 + 7) * Apery.A 2 + (2 - 1) * Apery.A 1) := by
  decide

