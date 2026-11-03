import NTLab.Apery

/-!
# Apéry's recurrence for A005258

`(n+1)^2 A(n+1) = (11n^2 + 11n + 3) A(n) + n^2 A(n-1)` for `n ≥ 1`, where
`A M = ∑_{k ≤ M} (-1)^(M+k) C(M,k) C(M+k,k)^2`.

Proof: Zeilberger certificate / telescoping.  Over `ℚ`, with `n = m + 1`,
`g m (k+1) - g m k = T m k` where `T m k` is the recurrence applied to the summands
and `g m k = R(m,k) * F (m+2) k` with an explicit rational function `R`.
Summing over `k = 0, …, m+2` the left side telescopes to `0`.
-/

open Finset

namespace Apery

/-- Ratio in `k`: `(k+1)^3 F N (k+1) = -(N-k)(N+k+1)^2 F N k`, valid for all `k`. -/
lemma R1 (N k : ℕ) :
    ((k : ℤ) + 1) ^ 3 * F N (k + 1) = -((N : ℤ) - k) * ((N : ℤ) + k + 1) ^ 2 * F N k := by
  unfold F
  rcases le_or_gt k N with hk | hk
  · have h1 : (N.choose (k + 1) : ℤ) * ((k : ℤ) + 1) = (N.choose k : ℤ) * ((N : ℤ) - k) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq N k)
      push_cast [Nat.cast_sub hk] at h
      exact h
    have h2 : ((N + k + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)
        = ((N : ℤ) + k + 1) * ((N + k).choose k : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (N + k) k).symm
      push_cast at h
      exact h
    rw [show N + (k + 1) = N + k + 1 by ring, pow_succ (-1 : ℤ) (N + k)]
    linear_combination
      (-(-1 : ℤ) ^ (N + k) * (((N + k + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)) ^ 2) * h1
      + (-(-1 : ℤ) ^ (N + k) * (N.choose k : ℤ) * ((N : ℤ) - k)
          * (((N + k + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)
              + ((N : ℤ) + k + 1) * ((N + k).choose k : ℤ))) * h2
  · have h0 : N.choose k = 0 := Nat.choose_eq_zero_of_lt hk
    have h0' : N.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0, h0']

/-- Ratio in `M`: `(m+1+k)^2 F m k = (m+1)(k-m-1) F (m+1) k`, valid for all `k`. -/
lemma R2 (m k : ℕ) :
    ((m : ℤ) + 1 + k) ^ 2 * F m k = ((m : ℤ) + 1) * ((k : ℤ) - m - 1) * F (m + 1) k := by
  unfold F
  rcases le_or_gt k (m + 1) with hk | hk
  · have h1 : ((m + 1).choose k : ℤ) * ((m : ℤ) + 1 - k) = (m.choose k : ℤ) * ((m : ℤ) + 1) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq m k).symm
      push_cast [Nat.cast_sub hk] at h
      exact h
    have h2 : ((m + k + 1).choose k : ℤ) * ((m : ℤ) + 1)
        = ((m + k).choose k : ℤ) * ((m : ℤ) + k + 1) := by
      have h := Nat.choose_mul_succ_eq (m + k) k
      rw [show m + k + 1 - k = m + 1 by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℤ) h.symm
      push_cast at h'
      exact h'
    rw [show m + 1 + k = m + k + 1 by ring, pow_succ (-1 : ℤ) (m + k)]
    linear_combination
      (-(-1 : ℤ) ^ (m + k) * ((m : ℤ) + 1) * ((m + k + 1).choose k : ℤ) ^ 2) * h1
      + (-(-1 : ℤ) ^ (m + k) * (m.choose k : ℤ)
          * (((m : ℤ) + k + 1) * ((m + k).choose k : ℤ)
              + ((m + k + 1).choose k : ℤ) * ((m : ℤ) + 1))) * h2
  · have h0 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h0' : (m + 1).choose k = 0 := Nat.choose_eq_zero_of_lt hk
    simp [h0, h0']

/-- Gosper certificate term (with `n = m + 1`). -/
noncomputable def g (m k : ℕ) : ℚ :=
  ((m : ℚ) + 2) * (k : ℚ) ^ 3
    * ((k : ℚ) ^ 2 - 6 * k * ((m : ℚ) + 1) - 5 * k - 11 * ((m : ℚ) + 1) ^ 2 - 7 * ((m : ℚ) + 1))
    / (((m : ℚ) + k + 1) ^ 2 * ((m : ℚ) + k + 2) ^ 2) * (F (m + 2) k : ℚ)

/-- The recurrence applied to the summands (with `n = m + 1`). -/
noncomputable def T (m k : ℕ) : ℚ :=
  ((m : ℚ) + 2) ^ 2 * (F (m + 2) k : ℚ)
    - (11 * ((m : ℚ) + 1) ^ 2 + 11 * ((m : ℚ) + 1) + 3) * (F (m + 1) k : ℚ)
    - ((m : ℚ) + 1) ^ 2 * (F m k : ℚ)

/-- Key telescoping identity. -/
lemma key (m k : ℕ) : g m (k + 1) - g m k = T m k := by
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hmk1 : (m : ℚ) + k + 1 ≠ 0 := by positivity
  have hmk2 : (m : ℚ) + k + 2 ≠ 0 := by positivity
  have hmk3 : (m : ℚ) + k + 3 ≠ 0 := by positivity
  have e1 : (F (m + 2) (k + 1) : ℚ)
      = -((m : ℚ) + 2 - k) * ((m : ℚ) + k + 3) ^ 2 * (F (m + 2) k : ℚ) / ((k : ℚ) + 1) ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hk1)]
    have h := congrArg (Int.cast : ℤ → ℚ) (R1 (m + 2) k)
    push_cast at h
    linear_combination h
  have e2 : (F (m + 1) k : ℚ)
      = ((m : ℚ) + 2) * ((k : ℚ) - m - 2) * (F (m + 2) k : ℚ) / ((m : ℚ) + k + 2) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hmk2)]
    have h := R2 (m + 1) k
    rw [show m + 1 + 1 = m + 2 by rfl] at h
    have h' := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at h'
    linear_combination h'
  have e3 : (F m k : ℚ)
      = ((m : ℚ) + 1) * ((k : ℚ) - m - 1) * (F (m + 1) k : ℚ) / ((m : ℚ) + k + 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hmk1)]
    have h := congrArg (Int.cast : ℤ → ℚ) (R2 m k)
    push_cast at h
    linear_combination h
  unfold g T
  rw [e1, e3, e2]
  push_cast
  field_simp
  ring

/-- The recurrence over `ℚ`, with `n = m + 1`. -/
lemma main_q (m : ℕ) :
    ((m : ℚ) + 2) ^ 2 * (A (m + 2) : ℚ)
      = (11 * ((m : ℚ) + 1) ^ 2 + 11 * ((m : ℚ) + 1) + 3) * (A (m + 1) : ℚ)
          + ((m : ℚ) + 1) ^ 2 * (A m : ℚ) := by
  have htel : ∑ k ∈ range (m + 3), T m k = 0 := by
    have hc : ∑ k ∈ range (m + 3), T m k = ∑ k ∈ range (m + 3), (g m (k + 1) - g m k) :=
      Finset.sum_congr rfl (fun k _ => (key m k).symm)
    rw [hc, Finset.sum_range_sub]
    have h0 : g m 0 = 0 := by simp [g]
    have htop : g m (m + 3) = 0 := by
      simp [g, F]
    rw [h0, htop]; ring
  have hA2 : ∑ k ∈ range (m + 3), (F (m + 2) k : ℚ) = A (m + 2) := by
    rw [A]; push_cast; rfl
  have hA1 : ∑ k ∈ range (m + 3), (F (m + 1) k : ℚ) = A (m + 1) := by
    have hz : F (m + 1) (m + 2) = 0 := by
      simp [F]
    rw [Finset.sum_range_succ, hz, A]; push_cast; simp
  have hA0 : ∑ k ∈ range (m + 3), (F m k : ℚ) = A m := by
    have hz1 : F m (m + 2) = 0 := by
      simp [F, Nat.choose_eq_zero_of_lt (show m < m + 2 by omega)]
    have hz2 : F m (m + 1) = 0 := by
      simp [F]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hz1, hz2, A]; push_cast; simp
  have hsum : ∑ k ∈ range (m + 3), T m k
      = ((m : ℚ) + 2) ^ 2 * (A (m + 2) : ℚ)
        - (11 * ((m : ℚ) + 1) ^ 2 + 11 * ((m : ℚ) + 1) + 3) * (A (m + 1) : ℚ)
        - ((m : ℚ) + 1) ^ 2 * (A m : ℚ) := by
    unfold T
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hA2, hA1, hA0]
  linear_combination hsum.symm.trans htel

end Apery

/-- Apéry's recurrence for A005258. -/
theorem apery_rec (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) + 1) ^ 2 * Apery.A (n + 1)
      = (11 * (n : ℤ) ^ 2 + 11 * n + 3) * Apery.A n + (n : ℤ) ^ 2 * Apery.A (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by rfl]
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination Apery.main_q m

