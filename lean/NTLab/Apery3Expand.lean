import NTLab.Apery3

/-!
# Lemma E: expansion of the Apéry moments `U w (n-1)` as a polynomial in `N = n(n-1)`

For `n ≥ 1`, `N = n(n-1)` and `1 ≤ k ≤ n-1`,
`C(n-1,k) C(n-1+k,k) = N (-1)^(k-1) / k ∏_{j=2}^k (1 - N/(j(j-1)))` in `ℚ`, and consequently for `w ≥ 2`
`U w (n-1) = N^2 ∑_{k=1}^{n-1} k^(w-2) (∏_{j=2}^k (1 - N/(j(j-1))))^2`.
-/

namespace Apery3

open Finset

/-- Termwise Lemma E, written with `m = n - 1` and `k = i + 1` to avoid natural subtraction. -/
theorem choose_mul_choose_eq_prod (m i : ℕ) (hi : i + 1 ≤ m) :
    (m.choose (i + 1) : ℚ) * ((m + (i + 1)).choose (i + 1) : ℚ)
      = ((m : ℚ) + 1) * (m : ℚ) * (-1) ^ i / ((i : ℚ) + 1)
        * ∏ j ∈ Finset.Icc 2 (i + 1),
            (1 - ((m : ℚ) + 1) * (m : ℚ) / ((j : ℚ) * ((j : ℚ) - 1))) := by
  induction i with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    simp [Nat.choose_one_right]
    ring
  | succ i ih =>
    have hi' : i + 1 ≤ m := by omega
    specialize ih hi'
    have h1 : m.choose (i + 1 + 1) * (i + 1 + 1) = m.choose (i + 1) * (m - (i + 1)) :=
      Nat.choose_succ_right_eq m (i + 1)
    have h2 : (m + (i + 1) + 1) * (m + (i + 1)).choose (i + 1)
        = (m + (i + 1) + 1).choose (i + 1 + 1) * (i + 1 + 1) :=
      Nat.add_one_mul_choose_eq (m + (i + 1)) (i + 1)
    have h1q : (m.choose (i + 1 + 1) : ℚ) * ((i : ℚ) + 1 + 1)
        = (m.choose (i + 1) : ℚ) * ((m : ℚ) - ((i : ℚ) + 1)) := by
      have := congrArg (Nat.cast (R := ℚ)) h1
      push_cast [Nat.cast_sub hi'] at this
      exact this
    have h2q : ((m : ℚ) + (i + 1) + 1) * ((m + (i + 1)).choose (i + 1) : ℚ)
        = ((m + (i + 1) + 1).choose (i + 1 + 1) : ℚ) * ((i : ℚ) + 1 + 1) := by
      have := congrArg (Nat.cast (R := ℚ)) h2
      push_cast at this
      exact this
    have hadd : m + (i + 1 + 1) = m + (i + 1) + 1 := rfl
    rw [hadd, Finset.prod_Icc_succ_top (by omega)]
    have key : (m.choose (i + 1 + 1) : ℚ) * ((m + (i + 1) + 1).choose (i + 1 + 1) : ℚ)
          * ((i : ℚ) + 1 + 1) ^ 2
        = ((m.choose (i + 1) : ℚ) * ((m + (i + 1)).choose (i + 1) : ℚ))
          * (((m : ℚ) - ((i : ℚ) + 1)) * ((m : ℚ) + (i + 1) + 1)) := by
      calc (m.choose (i + 1 + 1) : ℚ) * ((m + (i + 1) + 1).choose (i + 1 + 1) : ℚ)
            * ((i : ℚ) + 1 + 1) ^ 2
          = ((m.choose (i + 1 + 1) : ℚ) * ((i : ℚ) + 1 + 1))
            * (((m + (i + 1) + 1).choose (i + 1 + 1) : ℚ) * ((i : ℚ) + 1 + 1)) := by ring
        _ = ((m.choose (i + 1) : ℚ) * ((m : ℚ) - ((i : ℚ) + 1)))
            * (((m : ℚ) + (i + 1) + 1) * ((m + (i + 1)).choose (i + 1) : ℚ)) := by
          rw [h1q, h2q]
        _ = _ := by ring
    have hne2 : ((i : ℚ) + 1 + 1) ≠ 0 := by positivity
    have hne1 : ((i : ℚ) + 1) ≠ 0 := by positivity
    have hsolve : (m.choose (i + 1 + 1) : ℚ) * ((m + (i + 1) + 1).choose (i + 1 + 1) : ℚ)
        = ((m.choose (i + 1) : ℚ) * ((m + (i + 1)).choose (i + 1) : ℚ))
          * (((m : ℚ) - ((i : ℚ) + 1)) * ((m : ℚ) + (i + 1) + 1)) / ((i : ℚ) + 1 + 1) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hne2)]
      exact key
    rw [hsolve, ih]
    push_cast
    field_simp
    ring

/-- Reindexing `∑_{k=1}^{m} f k = ∑_{i<m} f (i+1)`. -/
theorem sum_Icc_one_eq_sum_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Lemma E for the moments: `U w (n-1) = N^2 ∑_{k=1}^{n-1} k^(w-2) (∏_{j=2}^k (1 - N/(j(j-1))))^2`
with `N = n(n-1)`. -/
theorem U_expand (n w : ℕ) (hn : 1 ≤ n) (hw : 2 ≤ w) :
    (U w (n - 1) : ℚ)
      = ((n : ℚ) * ((n : ℚ) - 1)) ^ 2
        * ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) ^ (w - 2)
            * (∏ j ∈ Finset.Icc 2 k, (1 - ((n : ℚ) * ((n : ℚ) - 1)) / ((j : ℚ) * ((j : ℚ) - 1)))) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 2 := ⟨w - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
  unfold U G
  push_cast
  simp only [add_sub_cancel_right]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (by omega : v + 2 ≠ 0), zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h := choose_mul_choose_eq_prod m i (by omega)
  have hsq : (m.choose (i + 1) : ℚ) ^ 2 * ((m + (i + 1)).choose (i + 1) : ℚ) ^ 2
      = ((m.choose (i + 1) : ℚ) * ((m + (i + 1)).choose (i + 1) : ℚ)) ^ 2 := by ring
  rw [hsq, h]
  have hne : ((i : ℚ) + 1) ≠ 0 := by positivity
  have hneg : ((-1 : ℚ) ^ i) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set P := ∏ j ∈ Finset.Icc 2 (i + 1),
    (1 - ((m : ℚ) + 1) * (m : ℚ) / ((j : ℚ) * ((j : ℚ) - 1))) with hP
  push_cast
  simp only [mul_pow, div_pow, hneg, pow_add]
  field_simp

#print axioms choose_mul_choose_eq_prod
#print axioms U_expand

end Apery3
