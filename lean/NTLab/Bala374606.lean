import Mathlib

/-!
# OEIS A374606: termwise `p^3`-divisibility in Bala's companion conjecture (2024)

`b n = ∑_{k=0}^{n} C(n,k)^2 C(n+k,k) C(3n+2k+1,n)`, so `b 0 = 1, b 1 = 16, b 2 = 783, b 3 = 52000,
b 4 = 3984625` (checked below by `decide`).

This is the companion of `NTLab.Bala374605` (A374605, `C(3n+2k,n)` in place of `C(3n+2k+1,n)`),
and the proof follows the same two-step route:

1. Whipple's `₄F₃` transformation gives
   `b n = C(2n,n)^2 C(3n+1,n) · ∑_{k=0}^{⌊n/2⌋} C(n,k)^2 C(n,2k) C(n+k+1,k) / (C(2n,k)^2 C(2n+2k+2,2k))`
   (checked below for `n ≤ 6` over `ℚ`; not formalized in general).
2. Every summand (prefactor included) has `p`-adic valuation `≥ 3`.

This file formalizes half 2. Writing `n = p - s` with `1 ≤ s`, `3 s ≤ p + 1` and `2 k ≤ n`,
Kummer's theorem (`padicValNat_choose'`) gives, since every top index is `≤ 3p + 1 < p^2`,
* `v_p C(2n,n) = 1`, `v_p C(3n+1,n) = 1`, `v_p C(2n,k) = 0`, `v_p C(n,k) = 0`, `v_p C(n,2k) = 0`,
* `v_p C(2n+2k+2,2k) = v_p C(n+k+1,k) = [2 ≤ s ∧ s - 1 ≤ k]`,
so `v_p(numerator) ≥ 3 + v_p(denominator)` (`term_valB`), i.e. the `k`-th summand has
`p`-adic valuation `≥ 3` (`term_padicValRatB`).
-/

set_option autoImplicit false

namespace NTLab.Bala374606

open Finset

/-- A374606: `b n = ∑_{k=0}^{n} C(n,k)^2 C(n+k,k) C(3n+2k+1,n)`. -/
def b (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) * ((3 * n + 2 * k + 1).choose n)

/-! ### Sanity checks: `b 0, …, b 4 = 1, 16, 783, 52000, 3984625` -/

theorem b_zero : b 0 = 1 := by decide
theorem b_one : b 1 = 16 := by decide
theorem b_two : b 2 = 783 := by decide
theorem b_three : b 3 = 52000 := by decide
theorem b_four : b 4 = 3984625 := by decide

/-- The right-hand side of the Whipple-transformed formula for `b n`, over `ℚ`. -/
def rhsB (n : ℕ) : ℚ :=
  ((2 * n).choose n : ℚ) ^ 2 * ((3 * n + 1).choose n) *
    ∑ k ∈ range (n / 2 + 1),
      (((n.choose k : ℚ)) ^ 2 * (n.choose (2 * k)) * ((n + k + 1).choose k)) /
        (((2 * n).choose k : ℚ) ^ 2 * ((2 * n + 2 * k + 2).choose (2 * k)))

/-- Finite check of the Whipple identity `b n = rhsB n` for `n ≤ 6`. -/
theorem b_eq_rhsB_small : ∀ n < 7, (b n : ℚ) = rhsB n := by
  intro n hn
  interval_cases n <;> norm_num [b, rhsB, Finset.sum_range_succ, Nat.choose]

/-! ### Kummer's theorem with a single base-`p` digit -/

/-- Kummer for `m + k < p^2`: `v_p C(m+k, k) = 1` if there is a carry (`p ≤ k % p + m % p`),
otherwise `0`. -/
lemma val_choose_lt_sq (p : ℕ) [hp : Fact p.Prime] (m k : ℕ) (h : m + k < p ^ 2) :
    padicValNat p ((m + k).choose k) = if p ≤ k % p + m % p then 1 else 0 := by
  have hlog : Nat.log p (m + k) < 2 := Nat.log_lt_of_lt_pow' (by norm_num) h
  rw [padicValNat_choose' hlog, Nat.Ico_succ_singleton, filter_singleton, pow_one]
  split_ifs <;> simp

lemma val_choose_eq_one (p : ℕ) [Fact p.Prime] (m k : ℕ) (h : m + k < p ^ 2)
    (hc : p ≤ k % p + m % p) : padicValNat p ((m + k).choose k) = 1 := by
  rw [val_choose_lt_sq p m k h]
  simp [hc]

lemma val_choose_eq_zero (p : ℕ) [Fact p.Prime] (m k : ℕ) (h : m + k < p ^ 2)
    (hc : k % p + m % p < p) : padicValNat p ((m + k).choose k) = 0 := by
  rw [val_choose_lt_sq p m k h]
  simp [Nat.not_le.2 hc]

/-- `x % p = x - p` for `p ≤ x < 2 p`. -/
lemma mod_eq_sub_of_lt_two_mul (p x : ℕ) (h1 : p ≤ x) (h2 : x < 2 * p) : x % p = x - p := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- `3 p + 2 < p^2` for `p ≥ 5` (in fact for `p ≥ 4`). -/
lemma three_mul_add_two_lt_sq (p : ℕ) (hp5 : 5 ≤ p) : 3 * p + 2 < p ^ 2 := by
  rw [pow_two]; nlinarith

/-! ### The seven valuations (with `n = p - s`) -/

section vals

variable (p s k : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hs : 1 ≤ s) (h3s : 3 * s ≤ p + 1)
  (hk : 2 * k ≤ p - s)

include hp5 hs h3s

/-- `v_p C(2n, n) = 1`. -/
lemma val_choose_two_mul : padicValNat p ((2 * (p - s)).choose (p - s)) = 1 := by
  have hsq := three_mul_add_two_lt_sq p hp5
  have e : (2 * (p - s)).choose (p - s) = ((p - s) + (p - s)).choose (p - s) := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_one p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `v_p C(3n + 1, n) = 1`. -/
lemma val_choose_three_mul_add_one :
    padicValNat p ((3 * (p - s) + 1).choose (p - s)) = 1 := by
  have hsq := three_mul_add_two_lt_sq p hp5
  have e : (3 * (p - s) + 1).choose (p - s) = (2 * (p - s) + 1 + (p - s)).choose (p - s) := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_one p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega), mod_eq_sub_of_lt_two_mul p _ (by omega) (by omega)]
  omega

include hk

/-- `v_p C(2n, k) = 0` (uses `k ≤ p - 2 s`, which follows from `2 k ≤ p - s` and `3 s ≤ p + 1`). -/
lemma val_choose_two_mul_k : padicValNat p ((2 * (p - s)).choose k) = 0 := by
  have hsq := three_mul_add_two_lt_sq p hp5
  have hk2 : k ≤ p - 2 * s := by omega
  have e : (2 * (p - s)).choose k = ((2 * (p - s) - k) + k).choose k := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_zero p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega), mod_eq_sub_of_lt_two_mul p _ (by omega) (by omega)]
  omega

/-- `v_p C(2n + 2k + 2, 2k) = [2 ≤ s ∧ s - 1 ≤ k]`. -/
lemma val_choose_two_mul_add_two :
    padicValNat p ((2 * (p - s) + 2 * k + 2).choose (2 * k)) =
      if 2 ≤ s ∧ s - 1 ≤ k then 1 else 0 := by
  have hsq := three_mul_add_two_lt_sq p hp5
  have e : (2 * (p - s) + 2 * k + 2).choose (2 * k) =
      ((2 * (p - s) + 2) + 2 * k).choose (2 * k) := by
    congr 1; omega
  rw [e, val_choose_lt_sq p _ _ (by omega), Nat.mod_eq_of_lt (show 2 * k < p by omega)]
  by_cases hs1 : s = 1
  · subst hs1
    have e2 : 2 * (p - 1) + 2 = 2 * p := by omega
    rw [e2, Nat.mul_mod_left]
    split_ifs <;> omega
  · rw [mod_eq_sub_of_lt_two_mul p _ (by omega) (by omega)]
    split_ifs <;> omega

/-- `v_p C(n + k + 1, k) = [2 ≤ s ∧ s - 1 ≤ k]`. -/
lemma val_choose_add_one :
    padicValNat p ((p - s + k + 1).choose k) = if 2 ≤ s ∧ s - 1 ≤ k then 1 else 0 := by
  have hsq := three_mul_add_two_lt_sq p hp5
  have e : (p - s + k + 1).choose k = ((p - s + 1) + k).choose k := by
    congr 1; omega
  rw [e, val_choose_lt_sq p _ _ (by omega), Nat.mod_eq_of_lt (show k < p by omega)]
  by_cases hs1 : s = 1
  · subst hs1
    have e2 : p - 1 + 1 = p := by omega
    rw [e2, Nat.mod_self]
    split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (show p - s + 1 < p by omega)]
    split_ifs <;> omega

/-- `v_p C(n, k) = 0`. -/
lemma val_choose_k : padicValNat p ((p - s).choose k) = 0 := by
  have hsq := three_mul_add_two_lt_sq p hp5
  have e : (p - s).choose k = ((p - s - k) + k).choose k := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_zero p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `v_p C(n, 2k) = 0`. -/
lemma val_choose_two_k : padicValNat p ((p - s).choose (2 * k)) = 0 := by
  have hsq := three_mul_add_two_lt_sq p hp5
  have e : (p - s).choose (2 * k) = ((p - s - 2 * k) + 2 * k).choose (2 * k) := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_zero p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end vals

/-! ### Main results -/

/-- **Termwise valuation bound.** With `n = p - s`, `1 ≤ s`, `3 s ≤ p + 1`, `2 k ≤ n`:
`v_p(denominator) + 3 ≤ v_p(numerator)` for the `k`-th term of the Whipple-transformed sum. -/
theorem term_valB (p s k : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hs : 1 ≤ s) (h3s : 3 * s ≤ p + 1)
    (hk : 2 * k ≤ p - s) :
    padicValNat p (((2 * (p - s)).choose k) ^ 2 * ((2 * (p - s) + 2 * k + 2).choose (2 * k))) + 3
      ≤ padicValNat p (((2 * (p - s)).choose (p - s)) ^ 2 * ((3 * (p - s) + 1).choose (p - s)) *
          ((p - s).choose k) ^ 2 * ((p - s).choose (2 * k)) * ((p - s + k + 1).choose k)) := by
  have h1 : (2 * (p - s)).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h2 : (2 * (p - s) + 2 * k + 2).choose (2 * k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h3 : (2 * (p - s)).choose (p - s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h4 : (3 * (p - s) + 1).choose (p - s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h5 : (p - s).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h6 : (p - s).choose (2 * k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h7 : (p - s + k + 1).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [padicValNat.mul (pow_ne_zero 2 h1) h2, padicValNat.pow,
    padicValNat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) h4)
      (pow_ne_zero 2 h5)) h6) h7,
    padicValNat.mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) h4) (pow_ne_zero 2 h5)) h6,
    padicValNat.mul (mul_ne_zero (pow_ne_zero 2 h3) h4) (pow_ne_zero 2 h5),
    padicValNat.mul (pow_ne_zero 2 h3) h4, padicValNat.pow, padicValNat.pow,
    val_choose_two_mul p s hp5 hs h3s, val_choose_three_mul_add_one p s hp5 hs h3s,
    val_choose_two_mul_k p s k hp5 hs h3s hk, val_choose_two_mul_add_two p s k hp5 hs h3s hk,
    val_choose_add_one p s k hp5 hs h3s hk, val_choose_k p s k hp5 hs h3s hk,
    val_choose_two_k p s k hp5 hs h3s hk]
  split_ifs <;> omega

/-- **Termwise `p`-adic valuation `≥ 3` over `ℚ`.** The `k`-th summand of the Whipple-transformed
formula for `b n` (prefactor included) has `p`-adic valuation at least `3`. -/
theorem term_padicValRatB (p s k : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hs : 1 ≤ s)
    (h3s : 3 * s ≤ p + 1) (hk : 2 * k ≤ p - s) :
    3 ≤ padicValRat p
      ((((2 * (p - s)).choose (p - s) : ℚ) ^ 2 * ((3 * (p - s) + 1).choose (p - s)) *
          ((p - s).choose k) ^ 2 * ((p - s).choose (2 * k)) * ((p - s + k + 1).choose k)) /
        (((2 * (p - s)).choose k : ℚ) ^ 2 * ((2 * (p - s) + 2 * k + 2).choose (2 * k)))) := by
  have h1 : (2 * (p - s)).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h2 : (2 * (p - s) + 2 * k + 2).choose (2 * k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h3 : (2 * (p - s)).choose (p - s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h4 : (3 * (p - s) + 1).choose (p - s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h5 : (p - s).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h6 : (p - s).choose (2 * k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h7 : (p - s + k + 1).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hN : ((2 * (p - s)).choose (p - s) : ℚ) ^ 2 * ((3 * (p - s) + 1).choose (p - s)) *
      ((p - s).choose k) ^ 2 * ((p - s).choose (2 * k)) * ((p - s + k + 1).choose k) =
      ((((2 * (p - s)).choose (p - s)) ^ 2 * ((3 * (p - s) + 1).choose (p - s)) *
        ((p - s).choose k) ^ 2 * ((p - s).choose (2 * k)) * ((p - s + k + 1).choose k) : ℕ) : ℚ) := by
    push_cast; ring
  have hD : ((2 * (p - s)).choose k : ℚ) ^ 2 * ((2 * (p - s) + 2 * k + 2).choose (2 * k)) =
      ((((2 * (p - s)).choose k) ^ 2 * ((2 * (p - s) + 2 * k + 2).choose (2 * k)) : ℕ) : ℚ) := by
    push_cast; ring
  have hN0 : (((2 * (p - s)).choose (p - s)) ^ 2 * ((3 * (p - s) + 1).choose (p - s)) *
        ((p - s).choose k) ^ 2 * ((p - s).choose (2 * k)) * ((p - s + k + 1).choose k) : ℕ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) h4)
      (pow_ne_zero 2 h5)) h6) h7
  have hD0 : (((2 * (p - s)).choose k) ^ 2 * ((2 * (p - s) + 2 * k + 2).choose (2 * k)) : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h1) h2
  rw [hN, hD, padicValRat.div (Nat.cast_ne_zero.2 hN0) (Nat.cast_ne_zero.2 hD0),
    padicValRat.of_nat, padicValRat.of_nat]
  have := term_valB p s k hp5 hs h3s hk
  omega

end NTLab.Bala374606

#print axioms NTLab.Bala374606.term_valB
#print axioms NTLab.Bala374606.term_padicValRatB
#print axioms NTLab.Bala374606.b_eq_rhsB_small
