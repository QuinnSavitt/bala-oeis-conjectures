import NTLab.Bala357512Contig5

/-!
# Recursion in the moment order `w` for the Apéry moments `U w M`

With `N := M² + M` and `U w M = ∑_{k ≤ M} k^w G M k`, we prove for all `j`

  `(j + 2) U_{j+3} = ∑_{i=0}^{j-2} (-1)^{j-i} C(j,i) U_{i+4} + (2N - 1) U_{j+2} + 2N U_{j+1} - N² U_j`.

The proof sums the first-order contiguity relation `G_succ_k` against `k^j` and reindexes.
The main theorem `U_rec` is the case `j ↦ j + 2`; the two small cases are `U_rec_zero`
and `U_rec_one`.
-/

open Apery3 Bala357512Contig5

namespace Apery3WRec

/-- Summing `G_succ_k` against `k^j` and reindexing `k ↦ k + 1`. -/
lemma sum_shift (M j : ℕ) :
    ∑ k ∈ Finset.range (M + 1), ((k : ℤ) - 1) ^ j * (k : ℤ) ^ 4 * G M k
      = ∑ k ∈ Finset.range (M + 1),
          (k : ℤ) ^ j * ((M : ℤ) - k) ^ 2 * ((M : ℤ) + k + 1) ^ 2 * G M k := by
  have h1 : ∑ k ∈ Finset.range (M + 1), (k : ℤ) ^ j * ((k : ℤ) + 1) ^ 4 * G M (k + 1)
      = ∑ k ∈ Finset.range (M + 1),
          (k : ℤ) ^ j * ((M : ℤ) - k) ^ 2 * ((M : ℤ) + k + 1) ^ 2 * G M k := by
    apply Finset.sum_congr rfl
    intro k _
    linear_combination (k : ℤ) ^ j * G_succ_k M k
  have h2 : ∑ k ∈ Finset.range (M + 1 + 1), ((k : ℤ) - 1) ^ j * (k : ℤ) ^ 4 * G M k
      = ∑ k ∈ Finset.range (M + 1), (k : ℤ) ^ j * ((k : ℤ) + 1) ^ 4 * G M (k + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have h3 : ∑ k ∈ Finset.range (M + 1 + 1), ((k : ℤ) - 1) ^ j * (k : ℤ) ^ 4 * G M k
      = ∑ k ∈ Finset.range (M + 1), ((k : ℤ) - 1) ^ j * (k : ℤ) ^ 4 * G M k := by
    rw [Finset.sum_range_succ, G_succ_self]
    simp
  rw [← h3, h2, h1]

/-- Expand the left side via the binomial theorem and exchange the sums. -/
lemma lhs_expand (M j : ℕ) :
    ∑ k ∈ Finset.range (M + 1), ((k : ℤ) - 1) ^ (j + 2) * (k : ℤ) ^ 4 * G M k
      = ∑ i ∈ Finset.range (j + 2 + 1),
          (-1 : ℤ) ^ (j + 2 - i) * ((j + 2).choose i : ℤ) * U (i + 4) M := by
  calc ∑ k ∈ Finset.range (M + 1), ((k : ℤ) - 1) ^ (j + 2) * (k : ℤ) ^ 4 * G M k
      = ∑ k ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (j + 2 + 1),
          (-1 : ℤ) ^ (j + 2 - i) * ((j + 2).choose i : ℤ) * ((k : ℤ) ^ (i + 4) * G M k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [sub_eq_add_neg, add_pow, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ i ∈ Finset.range (j + 2 + 1),
          (-1 : ℤ) ^ (j + 2 - i) * ((j + 2).choose i : ℤ) * U (i + 4) M := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [U, Finset.mul_sum]

/-- Expand the right side into moments. -/
lemma rhs_expand (M j : ℕ) :
    ∑ k ∈ Finset.range (M + 1),
        (k : ℤ) ^ j * ((M : ℤ) - k) ^ 2 * ((M : ℤ) + k + 1) ^ 2 * G M k
      = ((M : ℤ) ^ 2 + M) ^ 2 * U j M - 2 * ((M : ℤ) ^ 2 + M) * U (j + 2) M
        - 2 * ((M : ℤ) ^ 2 + M) * U (j + 1) M + U (j + 4) M + 2 * U (j + 3) M
        + U (j + 2) M := by
  simp only [U, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The moment recursion, shifted by two (`j ↦ j + 2`) to avoid natural subtraction. -/
theorem U_rec (j M : ℕ) :
    ((j : ℤ) + 4) * U (j + 5) M
      = ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j + 2 - i) * ((j + 2).choose i : ℤ) * U (i + 4) M
        + (2 * ((M : ℤ) ^ 2 + M) - 1) * U (j + 4) M
        + 2 * ((M : ℤ) ^ 2 + M) * U (j + 3) M
        - ((M : ℤ) ^ 2 + M) ^ 2 * U (j + 2) M := by
  have h := sum_shift M (j + 2)
  rw [lhs_expand, rhs_expand, Finset.sum_range_succ, Finset.sum_range_succ] at h
  have e1 : j + 2 - (j + 1) = 1 := by omega
  have e2 : (j + 2).choose (j + 1) = j + 2 := Nat.choose_succ_self_right (j + 1)
  simp only [e1, e2, Nat.sub_self, Nat.choose_self, pow_one, pow_zero, Nat.cast_one, one_mul,
    Nat.cast_add, Nat.cast_ofNat,
    show j + 1 + 4 = j + 5 from rfl, show j + 2 + 4 = j + 6 from rfl,
    show j + 2 + 2 = j + 4 from rfl, show j + 2 + 1 = j + 3 from rfl] at h
  linear_combination -h

/-- The case `j = 0`. -/
theorem U_rec_zero (M : ℕ) :
    2 * U 3 M = (2 * ((M : ℤ) ^ 2 + M) - 1) * U 2 M + 2 * ((M : ℤ) ^ 2 + M) * U 1 M
      - ((M : ℤ) ^ 2 + M) ^ 2 * U 0 M := by
  have h := sum_shift M 0
  rw [rhs_expand] at h
  have hl : ∑ k ∈ Finset.range (M + 1), ((k : ℤ) - 1) ^ 0 * (k : ℤ) ^ 4 * G M k = U 4 M := by
    simp only [U, pow_zero, one_mul]
  rw [hl] at h
  linear_combination -h

/-- The case `j = 1`. -/
theorem U_rec_one (M : ℕ) :
    3 * U 4 M = (2 * ((M : ℤ) ^ 2 + M) - 1) * U 3 M + 2 * ((M : ℤ) ^ 2 + M) * U 2 M
      - ((M : ℤ) ^ 2 + M) ^ 2 * U 1 M := by
  have h := sum_shift M 1
  rw [rhs_expand] at h
  have hl : ∑ k ∈ Finset.range (M + 1), ((k : ℤ) - 1) ^ 1 * (k : ℤ) ^ 4 * G M k
      = U 5 M - U 4 M := by
    simp only [U, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hl] at h
  linear_combination -h

/-- The unshifted form for `j ≥ 2` (with `Finset.range (j - 1)`). -/
theorem U_rec_general (j M : ℕ) (hj : 2 ≤ j) :
    ((j : ℤ) + 2) * U (j + 3) M
      = ∑ i ∈ Finset.range (j - 1), (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * U (i + 4) M
        + (2 * ((M : ℤ) ^ 2 + M) - 1) * U (j + 2) M
        + 2 * ((M : ℤ) ^ 2 + M) * U (j + 1) M
        - ((M : ℤ) ^ 2 + M) ^ 2 * U j M := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  have h := U_rec j' M
  have e : j' + 2 - 1 = j' + 1 := by omega
  rw [e]
  push_cast at h ⊢
  linear_combination h

end Apery3WRec

#print axioms Apery3WRec.U_rec
#print axioms Apery3WRec.U_rec_zero
#print axioms Apery3WRec.U_rec_one
#print axioms Apery3WRec.U_rec_general
