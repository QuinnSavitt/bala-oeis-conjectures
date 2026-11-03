import NTLab.Apery

/-!
# Bala A357559 family: arithmetic glue for `n^2 (2n+1)^2 ∣ S 2 (2n)`

Taking as hypotheses the three identities
* `hC : 5 (M+2) S 2 M = M^2 ((13M+7) A M + (M-1) A (M-1))`  (M ≥ 1),
* `hR : (n+1)^2 A (n+1) = (11n^2+11n+3) A n + n^2 A (n-1)`  (Apéry recurrence, n ≥ 1),
* `hL : 2 A n ≡ A (n-1) [ZMOD 5]`  (n ≥ 1),

we prove `M^2 ∣ 2 S 2 M`, `(M+1)^2 ∣ S 2 M` (unconditionally) and finally
`n^2 (2n+1)^2 ∣ S 2 (2n)`.
-/

open Apery

namespace Bala357559Glue

/-- `B M = (13M+7) A M + (M-1) A (M-1)`, so that `hC` reads `5 (M+2) S 2 M = M^2 B M`. -/
def B (M : ℕ) : ℤ := (13 * (M : ℤ) + 7) * Apery.A M + ((M : ℤ) - 1) * Apery.A (M - 1)

/-! ### Step 1: `(M+1)^2 ∣ S 2 M`, termwise -/

/-- `(j+1) C(M+j+1, j+1) = (M+1) C(M+j+1, j)`. -/
lemma succ_mul_choose (M j : ℕ) :
    (j + 1) * (M + (j + 1)).choose (j + 1) = (M + 1) * (M + (j + 1)).choose j := by
  have h := Nat.choose_succ_right_eq (M + (j + 1)) j
  have h2 : M + (j + 1) - j = M + 1 := by omega
  rw [h2] at h
  linarith

theorem Msucc_sq_dvd_S2 (M : ℕ) : (((M : ℤ) + 1) ^ 2) ∣ Apery.S 2 M := by
  unfold Apery.S
  apply Finset.dvd_sum
  intro k _
  rcases k with _ | j
  · simp
  · have h : ((j : ℤ) + 1) * ((M + (j + 1)).choose (j + 1) : ℤ)
        = ((M : ℤ) + 1) * ((M + (j + 1)).choose j : ℤ) := by
      exact_mod_cast succ_mul_choose M j
    refine ⟨(-1) ^ (M + (j + 1)) * (M.choose (j + 1) : ℤ)
      * ((M + (j + 1)).choose j : ℤ) ^ 2, ?_⟩
    unfold Apery.F
    push_cast
    linear_combination ((-1 : ℤ) ^ (M + (j + 1)) * (M.choose (j + 1) : ℤ)
      * (((j : ℤ) + 1) * ((M + (j + 1)).choose (j + 1) : ℤ)
        + ((M : ℤ) + 1) * ((M + (j + 1)).choose j : ℤ))) * h

/-! ### Step 3: the exact identity `M^2 B M = (M+2) * (...)` from the recurrence -/

theorem Msq_B_eq
    (hR : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) + 1) ^ 2 * Apery.A (n + 1)
        = (11 * (n : ℤ) ^ 2 + 11 * n + 3) * Apery.A n + (n : ℤ) ^ 2 * Apery.A (n - 1))
    (M : ℕ) (hM : 1 ≤ M) :
    (M : ℤ) ^ 2 * B M = ((M : ℤ) + 2) * ((2 * (M : ℤ) + 3) * ((M : ℤ) + 2) * Apery.A (M + 2)
      - (21 * (M : ℤ) ^ 2 + 56 * M + 38) * Apery.A (M + 1)) := by
  have h1 := hR M hM
  have h2 := hR (M + 1) (by omega)
  have e2 : M + 1 + 1 = M + 2 := rfl
  rw [e2, Nat.add_sub_cancel] at h2
  push_cast at h2
  unfold B
  linear_combination (1 - (M : ℤ)) * h1 - (2 * (M : ℤ) + 3) * h2

/-! ### Step 4: `(M+2) ∣ 2 B M` -/

theorem Msucc2_dvd_two_B
    (hR : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) + 1) ^ 2 * Apery.A (n + 1)
        = (11 * (n : ℤ) ^ 2 + 11 * n + 3) * Apery.A n + (n : ℤ) ^ 2 * Apery.A (n - 1))
    (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) + 2) ∣ 2 * B M := by
  have key := Msq_B_eq hR M hM
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' M
  · -- even case `M = 2m`
    have hMm : (M : ℤ) = 2 * m := by exact_mod_cast hm
    rw [hMm] at key ⊢
    have h4 : (4 : ℤ) * ((m : ℤ) ^ 2 * B M)
        = 4 * (((m : ℤ) + 1) * ((2 * (2 * (m : ℤ)) + 3) * ((m : ℤ) + 1) * Apery.A (M + 2)
          - (42 * (m : ℤ) ^ 2 + 56 * m + 19) * Apery.A (M + 1))) := by
      linear_combination key
    have h5 : (m : ℤ) ^ 2 * B M
        = ((m : ℤ) + 1) * ((2 * (2 * (m : ℤ)) + 3) * ((m : ℤ) + 1) * Apery.A (M + 2)
          - (42 * (m : ℤ) ^ 2 + 56 * m + 19) * Apery.A (M + 1)) :=
      mul_left_cancel₀ (by norm_num) h4
    have hcop : IsCoprime ((m : ℤ) + 1) ((m : ℤ) ^ 2) :=
      (show IsCoprime ((m : ℤ) + 1) (m : ℤ) from ⟨1, -1, by ring⟩).pow_right
    have hdvd : ((m : ℤ) + 1) ∣ (m : ℤ) ^ 2 * B M := ⟨_, h5⟩
    have hB : ((m : ℤ) + 1) ∣ B M := hcop.dvd_of_dvd_mul_left hdvd
    have h6 : (2 : ℤ) * (m : ℤ) + 2 = 2 * ((m : ℤ) + 1) := by ring
    rw [h6]
    exact mul_dvd_mul_left 2 hB
  · -- odd case `M = 2m+1`
    have hMm : (M : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    rw [hMm] at key ⊢
    have hcop : IsCoprime (2 * (m : ℤ) + 1 + 2) ((2 * (m : ℤ) + 1) ^ 2) :=
      (show IsCoprime (2 * (m : ℤ) + 1 + 2) (2 * (m : ℤ) + 1) from
        ⟨-(m : ℤ), 1 + m, by ring⟩).pow_right
    have hdvd : (2 * (m : ℤ) + 1 + 2) ∣ (2 * (m : ℤ) + 1) ^ 2 * B M := ⟨_, key⟩
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hdvd) 2

/-! ### Step 5: `5 ∣ B M` -/

theorem prime_five_int : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem five_dvd_B
    (hC : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * Apery.S 2 M
        = (M : ℤ) ^ 2 * ((13 * (M : ℤ) + 7) * Apery.A M + ((M : ℤ) - 1) * Apery.A (M - 1)))
    (hL : ∀ n : ℕ, 1 ≤ n → 2 * Apery.A n ≡ Apery.A (n - 1) [ZMOD 5])
    (M : ℕ) (hM : 1 ≤ M) : (5 : ℤ) ∣ B M := by
  have hp := prime_five_int
  by_cases h5 : (5 : ℤ) ∣ (M : ℤ)
  · obtain ⟨t, ht⟩ := h5
    obtain ⟨u, hu⟩ := (hL M hM).dvd
    refine ⟨13 * t * Apery.A M + t * Apery.A (M - 1) + Apery.A M - u, ?_⟩
    unfold B
    linear_combination (13 * Apery.A M + Apery.A (M - 1)) * ht - hu
  · have h : (5 : ℤ) ∣ (M : ℤ) ^ 2 * B M :=
      ⟨((M : ℤ) + 2) * Apery.S 2 M, by unfold B; linear_combination (-1 : ℤ) * hC M hM⟩
    rcases hp.dvd_or_dvd h with h1 | h1
    · exact absurd (hp.dvd_of_dvd_pow h1) h5
    · exact h1

/-! ### Step 6: `5 (M+2) ∣ 2 B M`, hence `M^2 ∣ 2 S 2 M` -/

theorem five_Msucc2_dvd_two_B
    (hC : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * Apery.S 2 M
        = (M : ℤ) ^ 2 * ((13 * (M : ℤ) + 7) * Apery.A M + ((M : ℤ) - 1) * Apery.A (M - 1)))
    (hR : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) + 1) ^ 2 * Apery.A (n + 1)
        = (11 * (n : ℤ) ^ 2 + 11 * n + 3) * Apery.A n + (n : ℤ) ^ 2 * Apery.A (n - 1))
    (hL : ∀ n : ℕ, 1 ≤ n → 2 * Apery.A n ≡ Apery.A (n - 1) [ZMOD 5])
    (M : ℕ) (hM : 1 ≤ M) : 5 * ((M : ℤ) + 2) ∣ 2 * B M := by
  have hp := prime_five_int
  have h2B := Msucc2_dvd_two_B hR M hM
  by_cases h5 : (5 : ℤ) ∣ (M : ℤ)
  · obtain ⟨t, ht⟩ := h5
    have hcop : IsCoprime (5 : ℤ) ((M : ℤ) + 2) := ⟨-3 * t - 1, 3, by rw [ht]; ring⟩
    exact hcop.mul_dvd (dvd_mul_of_dvd_right (five_dvd_B hC hL M hM) 2) h2B
  · obtain ⟨D, hD⟩ := h2B
    have hid : 5 * ((M : ℤ) + 2) * (2 * Apery.S 2 M) = (M : ℤ) ^ 2 * (2 * B M) := by
      unfold B; linear_combination 2 * hC M hM
    have h1 : 5 * ((M : ℤ) + 2) ∣ ((M : ℤ) ^ 2 * D) * ((M : ℤ) + 2) :=
      ⟨2 * Apery.S 2 M, by linear_combination (-1 : ℤ) * hid - (M : ℤ) ^ 2 * hD⟩
    have h2 : (5 : ℤ) ∣ (M : ℤ) ^ 2 * D := (mul_dvd_mul_iff_right (by positivity)).mp h1
    rcases hp.dvd_or_dvd h2 with h3 | h3
    · exact absurd (hp.dvd_of_dvd_pow h3) h5
    · obtain ⟨E, hE⟩ := h3
      exact ⟨E, by rw [hD, hE]; ring⟩

theorem Msq_dvd_two_S2
    (hC : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * Apery.S 2 M
        = (M : ℤ) ^ 2 * ((13 * (M : ℤ) + 7) * Apery.A M + ((M : ℤ) - 1) * Apery.A (M - 1)))
    (hR : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) + 1) ^ 2 * Apery.A (n + 1)
        = (11 * (n : ℤ) ^ 2 + 11 * n + 3) * Apery.A n + (n : ℤ) ^ 2 * Apery.A (n - 1))
    (hL : ∀ n : ℕ, 1 ≤ n → 2 * Apery.A n ≡ Apery.A (n - 1) [ZMOD 5])
    (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 2) ∣ 2 * Apery.S 2 M := by
  obtain ⟨D, hD⟩ := five_Msucc2_dvd_two_B hC hR hL M hM
  have hid : 5 * ((M : ℤ) + 2) * (2 * Apery.S 2 M)
      = 5 * ((M : ℤ) + 2) * ((M : ℤ) ^ 2 * D) := by
    unfold B at hD
    linear_combination 2 * hC M hM + (M : ℤ) ^ 2 * hD
  exact ⟨D, mul_left_cancel₀ (by positivity) hid⟩

/-! ### Main target -/

theorem conj1
    (hC : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * Apery.S 2 M
        = (M : ℤ) ^ 2 * ((13 * (M : ℤ) + 7) * Apery.A M + ((M : ℤ) - 1) * Apery.A (M - 1)))
    (hR : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) + 1) ^ 2 * Apery.A (n + 1)
        = (11 * (n : ℤ) ^ 2 + 11 * n + 3) * Apery.A n + (n : ℤ) ^ 2 * Apery.A (n - 1))
    (hL : ∀ n : ℕ, 1 ≤ n → 2 * Apery.A n ≡ Apery.A (n - 1) [ZMOD 5])
    (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 2) ∣ Apery.S 2 (2 * n) := by
  have h1 := Msq_dvd_two_S2 hC hR hL (2 * n) (by omega)
  have h2 := Msucc_sq_dvd_S2 (2 * n)
  push_cast at h1 h2
  obtain ⟨E, hE⟩ := h1
  have h3 : (n : ℤ) ^ 2 ∣ Apery.S 2 (2 * n) :=
    ⟨2 * E, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by linear_combination hE)⟩
  have hcop : IsCoprime ((n : ℤ) ^ 2) ((2 * (n : ℤ) + 1) ^ 2) :=
    (show IsCoprime (n : ℤ) (2 * (n : ℤ) + 1) from ⟨-2, 1, by ring⟩).pow
  exact hcop.mul_dvd h3 h2

end Bala357559Glue

