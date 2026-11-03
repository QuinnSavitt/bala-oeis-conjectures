import NTLab.Apery
import NTLab.Bala357559Rec
import NTLab.Bala357559Lucas
import NTLab.Bala357559Glue

/-!
# Bala A357559 family: arithmetic glue for the cubic moment (`m = 3`)

Assuming the identity (`hC3`, proved elsewhere)
`5 (M+2) (M+3) S 3 M = M^2 (M+1) (3 (7M^2+5M+1) A M + (2M^2+1) A (M-1))`  (M ≥ 1),
together with the Apéry recurrence `apery_rec` and the congruence `two_A_modEq`,
we prove

* `(M+1)^3 ∣ 2 S 3 M`,
* `M^2 (M+1) ∣ 6 S 3 M`,
* `M^2 (M+1)^3 ∣ 6 S 3 M`,
* `n^2 (2n+1)^3 ∣ 3 S 3 (2n)`.
-/

open Apery

namespace Bala357559Glue3

/-- `B3 M = 3 (7M^2+5M+1) A M + (2M^2+1) A (M-1)`. -/
def B3 (M : ℕ) : ℤ :=
  3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)

/-- `C3 M = (2M^2+1) A (M+1) - (M^2+5M+3) A M`. -/
def C3 (M : ℕ) : ℤ :=
  (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M + 1) - ((M : ℤ) ^ 2 + 5 * M + 3) * Apery.A M

def Q (M : ℕ) : ℤ := 13 * (M : ℤ) ^ 3 + 66 * (M : ℤ) ^ 2 + 94 * M + 38

def R (M : ℕ) : ℤ :=
  72 * (M : ℤ) ^ 4 + 510 * (M : ℤ) ^ 3 + 1273 * (M : ℤ) ^ 2 + 1295 * M + 441

def E (M : ℕ) : ℤ :=
  Q M * Apery.A (M + 1) - ((M : ℤ) + 2) * ((M : ℤ) ^ 2 + 5 * M + 3) * Apery.A (M + 2)

def G (M : ℕ) : ℤ := ((M : ℤ) + 3) * Q M * Apery.A (M + 3) - 2 * R M * Apery.A (M + 2)

theorem prime_three_int : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-! ### Step 2: exact identities from the recurrence -/

theorem I1 (M : ℕ) (hM : 1 ≤ M) : (M : ℤ) ^ 2 * B3 M = ((M : ℤ) + 1) ^ 2 * C3 M := by
  have h := apery_rec M hM
  unfold B3 C3
  linear_combination (-(2 * (M : ℤ) ^ 2 + 1)) * h

theorem I2 (M : ℕ) : ((M : ℤ) + 1) ^ 2 * C3 M = ((M : ℤ) + 2) * E M := by
  have h2 := apery_rec (M + 1) (by omega)
  have e2 : M + 1 + 1 = M + 2 := by omega
  have e2' : M + 1 - 1 = M := by omega
  rw [e2, e2'] at h2
  push_cast at h2
  unfold C3 E Q
  linear_combination ((M : ℤ) ^ 2 + 5 * M + 3) * h2

theorem I3 (M : ℕ) : ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) * C3 M = ((M : ℤ) + 3) * G M := by
  have h2 := apery_rec (M + 1) (by omega)
  have e2 : M + 1 + 1 = M + 2 := by omega
  have e2' : M + 1 - 1 = M := by omega
  rw [e2, e2'] at h2
  push_cast at h2
  have h3 := apery_rec (M + 2) (by omega)
  have e3 : M + 2 + 1 = M + 3 := by omega
  have e3' : M + 2 - 1 = M + 1 := by omega
  rw [e3, e3'] at h3
  push_cast at h3
  unfold C3 G Q R
  linear_combination ((M : ℤ) ^ 3 + 7 * (M : ℤ) ^ 2 + 13 * M + 6) * h2
    - (13 * (M : ℤ) ^ 3 + 66 * (M : ℤ) ^ 2 + 94 * M + 38) * h3

theorem I2' (M : ℕ) (hM : 1 ≤ M) : (M : ℤ) ^ 2 * B3 M = ((M : ℤ) + 2) * E M := by
  rw [I1 M hM]; exact I2 M

theorem I3' (M : ℕ) (hM : 1 ≤ M) :
    (M : ℤ) ^ 2 * ((M : ℤ) + 2) * B3 M = ((M : ℤ) + 3) * G M := by
  linear_combination ((M : ℤ) + 2) * I1 M hM + I3 M

theorem star
    (hC3 : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)))
    (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M = ((M : ℤ) + 1) ^ 3 * C3 M := by
  have h1 := I1 M hM
  unfold B3 at h1
  linear_combination hC3 M hM + ((M : ℤ) + 1) * h1

/-! ### Step 3: divisibility of `C3` -/

theorem Msucc2_dvd_C3 (M : ℕ) : ((M : ℤ) + 2) ∣ C3 M := by
  have hcop : IsCoprime ((M : ℤ) + 2) (((M : ℤ) + 1) ^ 2) :=
    (show IsCoprime ((M : ℤ) + 2) ((M : ℤ) + 1) from ⟨1, -1, by ring⟩).pow_right
  have hdvd : ((M : ℤ) + 2) ∣ ((M : ℤ) + 1) ^ 2 * C3 M := ⟨E M, I2 M⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem Msucc3_dvd_two_C3 (M : ℕ) : ((M : ℤ) + 3) ∣ 2 * C3 M := by
  have key := I3 M
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' M
  · -- even case `M = 2m`
    have hMm : (M : ℤ) = 2 * m := by exact_mod_cast hm
    have h1 : IsCoprime ((M : ℤ) + 3) ((M : ℤ) + 1) :=
      ⟨(m : ℤ) + 1, -((m : ℤ) + 2), by rw [hMm]; ring⟩
    have h2 : IsCoprime ((M : ℤ) + 3) ((M : ℤ) + 2) := ⟨1, -1, by ring⟩
    have hcop : IsCoprime ((M : ℤ) + 3) (((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2)) :=
      h1.pow_right.mul_right h2
    have hdvd : ((M : ℤ) + 3) ∣ ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) * C3 M := ⟨G M, key⟩
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hdvd) 2
  · -- odd case `M = 2m+1`
    have hMm : (M : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    unfold G at key
    rw [hMm] at key ⊢
    have h4 : (4 : ℤ) * (((m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 3) * C3 M)
        = 4 * (((m : ℤ) + 2) * (((m : ℤ) + 2) * Q M * Apery.A (M + 3)
            - R M * Apery.A (M + 2))) := by
      linear_combination key
    have h5 : ((m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 3) * C3 M
        = ((m : ℤ) + 2) * (((m : ℤ) + 2) * Q M * Apery.A (M + 3)
            - R M * Apery.A (M + 2)) :=
      mul_left_cancel₀ (by norm_num) h4
    have hcop : IsCoprime ((m : ℤ) + 2) (((m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 3)) :=
      (show IsCoprime ((m : ℤ) + 2) ((m : ℤ) + 1) from ⟨1, -1, by ring⟩).pow_right.mul_right
        ⟨2, -1, by ring⟩
    have hdvd : ((m : ℤ) + 2) ∣ ((m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 3) * C3 M := ⟨_, h5⟩
    have hB : ((m : ℤ) + 2) ∣ C3 M := hcop.dvd_of_dvd_mul_left hdvd
    have h6 : (2 : ℤ) * (m : ℤ) + 1 + 3 = 2 * ((m : ℤ) + 2) := by ring
    rw [h6]
    exact mul_dvd_mul_left 2 hB

theorem five_dvd_C3 (M : ℕ) : (5 : ℤ) ∣ C3 M := by
  have h := Apery.two_A_modEq apery_rec (M + 1) (by omega)
  rw [Nat.add_sub_cancel] at h
  obtain ⟨u, hu⟩ := h.dvd
  refine ⟨-(2 * (M : ℤ) + 1) * Apery.A (M + 1) - ((M : ℤ) ^ 2 + 5 * M + 3) * u, ?_⟩
  unfold C3
  linear_combination (-((M : ℤ) ^ 2 + 5 * M + 3)) * hu

/-! ### Step 4: `(M+1)^3 ∣ 2 S 3 M` -/

theorem Msucc_cube_dvd_two_S3
    (hC3 : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)))
    (M : ℕ) (hM : 1 ≤ M) : (((M : ℤ) + 1) ^ 3) ∣ 2 * Apery.S 3 M := by
  have hp := Bala357559Glue.prime_five_int
  have hcop23 : IsCoprime ((M : ℤ) + 2) ((M : ℤ) + 3) := ⟨-1, 1, by ring⟩
  have h23 : ((M : ℤ) + 2) * ((M : ℤ) + 3) ∣ 2 * C3 M :=
    hcop23.mul_dvd (dvd_mul_of_dvd_right (Msucc2_dvd_C3 M) 2) (Msucc3_dvd_two_C3 M)
  obtain ⟨D, hD⟩ := h23
  have hst := star hC3 M hM
  have h10' : ((M : ℤ) + 2) * ((M : ℤ) + 3) * (10 * Apery.S 3 M)
      = ((M : ℤ) + 2) * ((M : ℤ) + 3) * (((M : ℤ) + 1) ^ 3 * D) := by
    linear_combination 2 * hst + ((M : ℤ) + 1) ^ 3 * hD
  have h10 : 10 * Apery.S 3 M = ((M : ℤ) + 1) ^ 3 * D :=
    mul_left_cancel₀ (by positivity) h10'
  by_cases h5 : (5 : ℤ) ∣ (M : ℤ) + 1
  · obtain ⟨t, ht⟩ := h5
    have h5C : (5 : ℤ) ∣ ((M : ℤ) + 2) * ((M : ℤ) + 3) * D := by
      rw [← hD]; exact dvd_mul_of_dvd_right (five_dvd_C3 M) 2
    rcases hp.dvd_or_dvd h5C with h | h
    · exfalso
      rcases hp.dvd_or_dvd h with ⟨s, hs⟩ | ⟨s, hs⟩ <;> omega
    · obtain ⟨D', hD'⟩ := h
      refine ⟨D', mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) ?_⟩
      linear_combination h10 + ((M : ℤ) + 1) ^ 3 * hD'
  · have hcop : IsCoprime (((M : ℤ) + 1) ^ 3) 5 :=
      (hp.coprime_iff_not_dvd.mpr h5).symm.pow_left
    have hdvd : (((M : ℤ) + 1) ^ 3) ∣ 5 * (2 * Apery.S 3 M) := ⟨D, by linear_combination h10⟩
    exact hcop.dvd_of_dvd_mul_left hdvd

/-! ### Step 5: divisibility of `B3` -/

theorem Msucc2_dvd_two_B3 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) + 2) ∣ 2 * B3 M := by
  have key := I2' M hM
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' M
  · -- even case `M = 2m`
    have hMm : (M : ℤ) = 2 * m := by exact_mod_cast hm
    unfold E Q at key
    rw [hMm] at key ⊢
    have h4 : (4 : ℤ) * ((m : ℤ) ^ 2 * B3 M)
        = 4 * (((m : ℤ) + 1) * ((52 * (m : ℤ) ^ 3 + 132 * (m : ℤ) ^ 2 + 94 * m + 19)
            * Apery.A (M + 1)
            - ((m : ℤ) + 1) * ((2 * (m : ℤ)) ^ 2 + 5 * (2 * (m : ℤ)) + 3) * Apery.A (M + 2))) := by
      linear_combination key
    have h5 : (m : ℤ) ^ 2 * B3 M
        = ((m : ℤ) + 1) * ((52 * (m : ℤ) ^ 3 + 132 * (m : ℤ) ^ 2 + 94 * m + 19)
            * Apery.A (M + 1)
            - ((m : ℤ) + 1) * ((2 * (m : ℤ)) ^ 2 + 5 * (2 * (m : ℤ)) + 3) * Apery.A (M + 2)) :=
      mul_left_cancel₀ (by norm_num) h4
    have hcop : IsCoprime ((m : ℤ) + 1) ((m : ℤ) ^ 2) :=
      (show IsCoprime ((m : ℤ) + 1) (m : ℤ) from ⟨1, -1, by ring⟩).pow_right
    have hdvd : ((m : ℤ) + 1) ∣ (m : ℤ) ^ 2 * B3 M := ⟨_, h5⟩
    have hB : ((m : ℤ) + 1) ∣ B3 M := hcop.dvd_of_dvd_mul_left hdvd
    have h6 : (2 : ℤ) * (m : ℤ) + 2 = 2 * ((m : ℤ) + 1) := by ring
    rw [h6]
    exact mul_dvd_mul_left 2 hB
  · -- odd case `M = 2m+1`
    have hMm : (M : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    have hcop : IsCoprime ((M : ℤ) + 2) ((M : ℤ) ^ 2) :=
      (show IsCoprime ((M : ℤ) + 2) (M : ℤ) from
        ⟨(m : ℤ) + 1, -((m : ℤ) + 2), by rw [hMm]; ring⟩).pow_right
    have hdvd : ((M : ℤ) + 2) ∣ (M : ℤ) ^ 2 * B3 M := ⟨E M, key⟩
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hdvd) 2

theorem Msucc3_dvd_three_B3 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) + 3) ∣ 3 * B3 M := by
  have key := I3' M hM
  by_cases h3 : (3 : ℤ) ∣ (M : ℤ)
  · obtain ⟨u, hu⟩ := h3
    unfold G R at key
    rw [hu] at key ⊢
    have h9 : (9 : ℤ) * (u ^ 2 * (3 * u + 2) * B3 M)
        = 9 * ((u + 1) * ((u + 1) * Q M * Apery.A (M + 3)
            - 2 * (1944 * u ^ 4 + 4590 * u ^ 3 + 3819 * u ^ 2 + 1295 * u + 147)
              * Apery.A (M + 2))) := by
      linear_combination key
    have h5 : u ^ 2 * (3 * u + 2) * B3 M
        = (u + 1) * ((u + 1) * Q M * Apery.A (M + 3)
            - 2 * (1944 * u ^ 4 + 4590 * u ^ 3 + 3819 * u ^ 2 + 1295 * u + 147)
              * Apery.A (M + 2)) :=
      mul_left_cancel₀ (by norm_num) h9
    have hcop : IsCoprime (u + 1) (u ^ 2 * (3 * u + 2)) :=
      (show IsCoprime (u + 1) u from ⟨1, -1, by ring⟩).pow_right.mul_right ⟨3, -1, by ring⟩
    have hdvd : (u + 1) ∣ u ^ 2 * (3 * u + 2) * B3 M := ⟨_, h5⟩
    have hB : (u + 1) ∣ B3 M := hcop.dvd_of_dvd_mul_left hdvd
    have h6 : (3 : ℤ) * u + 3 = 3 * (u + 1) := by ring
    rw [h6]
    exact mul_dvd_mul_left 3 hB
  · have hc3 : IsCoprime (3 : ℤ) (M : ℤ) := prime_three_int.coprime_iff_not_dvd.mpr h3
    obtain ⟨a, b, hab⟩ := hc3
    have h1 : IsCoprime ((M : ℤ) + 3) (M : ℤ) := ⟨a, b - a, by linear_combination hab⟩
    have h2 : IsCoprime ((M : ℤ) + 3) ((M : ℤ) + 2) := ⟨1, -1, by ring⟩
    have hcop : IsCoprime ((M : ℤ) + 3) ((M : ℤ) ^ 2 * ((M : ℤ) + 2)) :=
      h1.pow_right.mul_right h2
    have hdvd : ((M : ℤ) + 3) ∣ (M : ℤ) ^ 2 * ((M : ℤ) + 2) * B3 M := ⟨G M, key⟩
    exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hdvd) 3

theorem five_dvd_B3 (M : ℕ) (hM : 1 ≤ M) : (5 : ℤ) ∣ B3 M := by
  have h := Apery.two_A_modEq apery_rec M hM
  obtain ⟨u, hu⟩ := h.dvd
  refine ⟨(5 * (M : ℤ) ^ 2 + 3 * M + 1) * Apery.A M + (2 * (M : ℤ) ^ 2 + 1) * u, ?_⟩
  unfold B3
  linear_combination (2 * (M : ℤ) ^ 2 + 1) * hu

theorem five_Msucc2_Msucc3_dvd_six_B3
    (hC3 : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)))
    (M : ℕ) (hM : 1 ≤ M) : 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) ∣ 6 * B3 M := by
  have hp := Bala357559Glue.prime_five_int
  have hcop23 : IsCoprime ((M : ℤ) + 2) ((M : ℤ) + 3) := ⟨-1, 1, by ring⟩
  have h2 : ((M : ℤ) + 2) ∣ 6 * B3 M := (Msucc2_dvd_two_B3 M hM).trans ⟨3, by ring⟩
  have h3 : ((M : ℤ) + 3) ∣ 6 * B3 M := (Msucc3_dvd_three_B3 M hM).trans ⟨2, by ring⟩
  obtain ⟨H, hH⟩ := hcop23.mul_dvd h2 h3
  by_cases h5 : (5 : ℤ) ∣ ((M : ℤ) + 2) * ((M : ℤ) + 3)
  · -- then `5 ∤ M` and `5 ∤ M + 1`; use `hC3` to get `5 ∣ H`
    have hid : ((M : ℤ) + 2) * ((M : ℤ) + 3) * (30 * Apery.S 3 M)
        = ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) ^ 2 * ((M : ℤ) + 1) * H) := by
      have hc := hC3 M hM
      unfold B3 at hH
      linear_combination 6 * hc + (M : ℤ) ^ 2 * ((M : ℤ) + 1) * hH
    have h30 : 30 * Apery.S 3 M = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * H :=
      mul_left_cancel₀ (by positivity) hid
    have h5H : (5 : ℤ) ∣ (M : ℤ) ^ 2 * ((M : ℤ) + 1) * H :=
      ⟨6 * Apery.S 3 M, by linear_combination -h30⟩
    have hbad : ∃ s : ℤ, (M : ℤ) + 2 = 5 * s ∨ (M : ℤ) + 3 = 5 * s := by
      rcases hp.dvd_or_dvd h5 with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact ⟨s, Or.inl hs⟩
      · exact ⟨s, Or.inr hs⟩
    obtain ⟨s, hs⟩ := hbad
    rcases hp.dvd_or_dvd h5H with h | ⟨H', hH'⟩
    · exfalso
      rcases hp.dvd_or_dvd h with h | ⟨t, ht⟩
      · obtain ⟨t, ht⟩ := hp.dvd_of_dvd_pow h
        omega
      · omega
    · exact ⟨H', by rw [hH, hH']; ring⟩
  · have h5B : (5 : ℤ) ∣ ((M : ℤ) + 2) * ((M : ℤ) + 3) * H := by
      rw [← hH]; exact dvd_mul_of_dvd_right (five_dvd_B3 M hM) 6
    rcases hp.dvd_or_dvd h5B with h | ⟨H', hH'⟩
    · exact absurd h h5
    · exact ⟨H', by rw [hH, hH']; ring⟩

/-! ### Step 6: `M^2 (M+1) ∣ 6 S 3 M` -/

theorem Msq_Msucc_dvd_six_S3
    (hC3 : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)))
    (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 2 * ((M : ℤ) + 1)) ∣ 6 * Apery.S 3 M := by
  obtain ⟨H', hH'⟩ := five_Msucc2_Msucc3_dvd_six_B3 hC3 M hM
  have hid : 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * (6 * Apery.S 3 M)
      = 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) ^ 2 * ((M : ℤ) + 1) * H') := by
    have hc := hC3 M hM
    unfold B3 at hH'
    linear_combination 6 * hc + (M : ℤ) ^ 2 * ((M : ℤ) + 1) * hH'
  exact ⟨H', mul_left_cancel₀ (by positivity) hid⟩

/-! ### Main targets -/

theorem main3
    (hC3 : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)))
    (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 3) ∣ 6 * Apery.S 3 M := by
  have h1 : (((M : ℤ) + 1) ^ 3) ∣ 6 * Apery.S 3 M :=
    (Msucc_cube_dvd_two_S3 hC3 M hM).trans ⟨3, by ring⟩
  have h2 : ((M : ℤ) ^ 2) ∣ 6 * Apery.S 3 M :=
    (dvd_mul_right ((M : ℤ) ^ 2) ((M : ℤ) + 1)).trans (Msq_Msucc_dvd_six_S3 hC3 M hM)
  have hcop : IsCoprime ((M : ℤ) ^ 2) (((M : ℤ) + 1) ^ 3) :=
    (show IsCoprime (M : ℤ) ((M : ℤ) + 1) from ⟨-1, 1, by ring⟩).pow
  exact hcop.mul_dvd h2 h1

theorem bala_conj4
    (hC3 : ∀ M : ℕ, 1 ≤ M → 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * Apery.S 3 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) * (3 * (7 * (M : ℤ) ^ 2 + 5 * M + 1) * Apery.A M
          + (2 * (M : ℤ) ^ 2 + 1) * Apery.A (M - 1)))
    (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 3) ∣ 3 * Apery.S 3 (2 * n) := by
  have h := main3 hC3 (2 * n) (by omega)
  push_cast at h
  obtain ⟨E, hE⟩ := h
  refine ⟨2 * E, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) ?_⟩
  linear_combination hE

end Bala357559Glue3
