import NTLab.Apery

/-!
# Parity of the Apéry numbers

Every Apéry number `A n = ∑_{k ≤ n} (-1)^(n+k) C(n,k) C(n+k,k)^2` is odd.

For `1 ≤ k ≤ M` the summand `F M k` is even: by `Nat.choose_mul`,
`C(M+k,k) · C(M,k) = C(M+k,2k) · C(2k,k)`, and `C(2k,k) = centralBinom k` is even for `k ≥ 1`.
The `k = 0` summand is `(-1)^M = ±1`, so `A M` is odd, and hence `A n ≡ A (n+1) [ZMOD 2]`.
-/

namespace Apery

/-- `C(M+k,k) · C(M,k)` is even for `k ≥ 1` (it equals `C(M+k,2k) · C(2k,k)`). -/
theorem two_dvd_choose_mul (M k : ℕ) (hk : 1 ≤ k) :
    2 ∣ (M + k).choose k * M.choose k := by
  have h := Nat.choose_mul (n := M + k) (k := 2 * k) (s := k) (by omega)
  have h2 : 2 ∣ (2 * k).choose k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.two_dvd_centralBinom_succ j
  have h3 : M + k - k = M := by omega
  have h4 : 2 * k - k = k := by omega
  rw [h3, h4] at h
  rw [← h]
  exact Dvd.dvd.mul_left h2 _

/-- Every Apéry summand with `k ≥ 1` is even. -/
theorem F_even (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M) : (2 : ℤ) ∣ F M k := by
  have h' : (2 : ℤ) ∣ ((M + k).choose k : ℤ) * (M.choose k : ℤ) := by
    exact_mod_cast two_dvd_choose_mul M k hk
  unfold F
  have hre : (-1 : ℤ) ^ (M + k) * (M.choose k : ℤ) * ((M + k).choose k : ℤ) ^ 2
      = ((-1 : ℤ) ^ (M + k) * ((M + k).choose k : ℤ))
        * (((M + k).choose k : ℤ) * (M.choose k : ℤ)) := by ring
  rw [hre]
  exact Dvd.dvd.mul_left h' _

/-- The Apéry numbers are odd. -/
theorem A_odd (n : ℕ) : A n % 2 = 1 := by
  unfold A
  rw [Finset.sum_range_succ']
  have hsum : (2 : ℤ) ∣ ∑ k ∈ Finset.range n, F n (k + 1) := by
    apply Finset.dvd_sum
    intro k hk
    rw [Finset.mem_range] at hk
    exact F_even n (k + 1) (by omega) (by omega)
  have h0 : F n 0 = (-1) ^ n := by
    simp [F]
  rw [h0]
  obtain ⟨c, hc⟩ := hsum
  rw [hc]
  rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> omega

/-- Consecutive Apéry numbers are congruent mod 2 (both are odd). -/
theorem A_modEq_two (n : ℕ) : A n ≡ A (n + 1) [ZMOD 2] := by
  unfold Int.ModEq
  rw [A_odd, A_odd]

end Apery

#print axioms Apery.A_odd
#print axioms Apery.A_modEq_two
