import NTLab.Apery3

/-!
# The prime `p = 3` case: `u_w(2) = U w 2`

For `w ≥ 1`, `U w 2 = 36 (1 + 2^w)`.  For odd `w` the 3-adic valuation of `U w 2` is
`3 + v_3(w)` (lifting the exponent for `2^w + 1^w`); in particular `3^3 ∣ U w 2` always and
`3^4 ∣ U w 2 ↔ 3 ∣ w`.
-/

namespace Apery3

/-- `U w 2 = 36 (1 + 2^w)` for `w ≥ 1` (the `k = 0` term `0^w · G 2 0` vanishes). -/
theorem U_two (w : ℕ) (hw : 1 ≤ w) : U w 2 = 36 * (1 + 2 ^ w) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp [U, G, Finset.sum_range_succ, Nat.choose]
  ring

theorem three_dvd_two_pow_add_one (w : ℕ) (hodd : Odd w) : (3 : ℤ) ∣ 2 ^ w + 1 := by
  have h : (2 : ℤ) ^ w + 1 = 2 ^ w - (-1) ^ w := by rw [hodd.neg_one_pow]; ring
  rw [h]
  have := sub_dvd_pow_sub_pow (2 : ℤ) (-1) w
  norm_num at this
  exact this

theorem three_pow_three_dvd (w : ℕ) (hodd : Odd w) : (3 : ℤ) ^ 3 ∣ U w 2 := by
  obtain ⟨c, hc⟩ := three_dvd_two_pow_add_one w hodd
  exact ⟨4 * c, by rw [U_two w hodd.pos]; linear_combination 36 * hc⟩

/-- Lifting the exponent: `v_3(2^w + 1) = 1 + v_3(w)` for odd `w`. -/
theorem emultiplicity_three_two_pow_add_one (w : ℕ) (hodd : Odd w) :
    emultiplicity (3 : ℤ) (2 ^ w + 1) = 1 + emultiplicity 3 w := by
  have h := Int.emultiplicity_pow_add_pow (p := 3) Nat.prime_three (by decide)
    (x := 2) (y := 1) (by norm_num) (by norm_num) hodd
  have h3 : emultiplicity (3 : ℤ) (2 + 1) = (1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  simp only [one_pow, Nat.cast_ofNat] at h
  rw [h, h3]
  rfl

/-- Exact 3-adic valuation: `v_3(U w 2) = 3 + v_3(w)` for odd `w`. -/
theorem emultiplicity_three_U_two (w : ℕ) (hodd : Odd w) :
    emultiplicity (3 : ℤ) (U w 2) = 3 + emultiplicity 3 w := by
  rw [U_two w hodd.pos, emultiplicity_mul Int.prime_three, add_comm (1 : ℤ),
    emultiplicity_three_two_pow_add_one w hodd]
  have h36 : emultiplicity (3 : ℤ) 36 = (2 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  rw [h36, ← add_assoc]
  rfl

theorem three_pow_four_dvd_iff (w : ℕ) (hodd : Odd w) : (3 : ℤ) ^ 4 ∣ U w 2 ↔ 3 ∣ w := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_three_U_two w hodd]
  have h3 : 3 ∣ w ↔ (1 : ℕ) ≤ emultiplicity 3 w := by
    rw [← pow_dvd_iff_le_emultiplicity, pow_one]
  rw [h3]
  induction emultiplicity 3 w using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

#print axioms U_two
#print axioms three_pow_three_dvd
#print axioms three_pow_four_dvd_iff
#print axioms emultiplicity_three_U_two

end Apery3
