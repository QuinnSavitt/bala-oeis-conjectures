import Mathlib

/-!
# OEIS A374605: termwise `p^3`-divisibility in Bala's conjecture (2024)

`a n = ∑_{k=0}^{n} C(n,k)^2 C(n+k,k) C(3n+2k,n)`, so `a 0 = 1, a 1 = 13, a 2 = 621, a 3 = 40864`
(checked below against the OEIS data).

Peter Bala conjectured that for every prime `p ≥ 5` and `⌈(2p+1)/3⌉ ≤ n ≤ p - 1` one has
`p^3 ∣ a n`. The informal proof (`papers/a374606/a374606.tex`) has two halves:

1. Whipple's `₄F₃` transformation gives
   `a n = C(2n,n)^2 C(3n,n) · ∑_{k=0}^{⌊(n+1)/2⌋} C(n,k)^2 C(n+k,k) C(n+1,2k) / (C(2n,k)^2 C(2n+2k,2k))`
   (checked below for `n ≤ 6` over `ℚ`; not formalized in general).
2. Every summand (prefactor included) has `p`-adic valuation `≥ 3`.

This file formalizes half 2. Writing `n = p - s` with `1 ≤ s`, `3 s + 1 ≤ p` (this is exactly
`⌈(2p+1)/3⌉ ≤ n ≤ p - 1`) and `2 k ≤ n + 1`, Kummer's theorem (`padicValNat_choose'`) gives,
since every top index is `< p^2`,
* `v_p C(2n,n) = 1`, `v_p C(3n,n) = 1`, `v_p C(2n,k) = 0`, `v_p C(n,k) = 0`,
* `v_p C(2n+2k,2k) = v_p C(n+k,k) = [s ≤ k]`,
so `v_p(numerator) ≥ 3 + v_p(denominator)` (`term_val`), i.e. the `k`-th summand has
`p`-adic valuation `≥ 3` (`term_padicValRat`).
-/

set_option autoImplicit false

namespace NTLab.Bala374605

open Finset

/-- A374605: `a n = ∑_{k=0}^{n} C(n,k)^2 C(n+k,k) C(3n+2k,n)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) * ((3 * n + 2 * k).choose n)

/-! ### Sanity checks against OEIS A374605: 1, 13, 621, 40864 -/

theorem a_zero : a 0 = 1 := by decide
theorem a_one : a 1 = 13 := by decide
theorem a_two : a 2 = 621 := by decide
theorem a_three : a 3 = 40864 := by decide

/-- The right-hand side of the Whipple-transformed formula for `a n`, over `ℚ`. -/
def rhs (n : ℕ) : ℚ :=
  ((2 * n).choose n : ℚ) ^ 2 * ((3 * n).choose n) *
    ∑ k ∈ range ((n + 1) / 2 + 1),
      (((n.choose k : ℚ)) ^ 2 * ((n + k).choose k) * ((n + 1).choose (2 * k))) /
        (((2 * n).choose k : ℚ) ^ 2 * ((2 * n + 2 * k).choose (2 * k)))

/-- Finite check of the Whipple identity `a n = rhs n` for `n ≤ 6`. -/
theorem a_eq_rhs_small : ∀ n < 7, (a n : ℚ) = rhs n := by
  intro n hn
  interval_cases n <;> norm_num [a, rhs, Finset.sum_range_succ, Nat.choose]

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

/-- `3 p < p^2` for `p ≥ 5` (in fact for `p ≥ 4`). -/
lemma three_mul_lt_sq (p : ℕ) (hp5 : 5 ≤ p) : 3 * p < p ^ 2 := by
  rw [pow_two]; nlinarith

/-! ### The six valuations (with `n = p - s`) -/

section vals

variable (p s k : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hs : 1 ≤ s) (h3s : 3 * s + 1 ≤ p)
  (hk : 2 * k ≤ p - s + 1)

include hp5 hs h3s

/-- `v_p C(2n, n) = 1`. -/
lemma val_choose_two_mul : padicValNat p ((2 * (p - s)).choose (p - s)) = 1 := by
  have hsq := three_mul_lt_sq p hp5
  have e : (2 * (p - s)).choose (p - s) = ((p - s) + (p - s)).choose (p - s) := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_one p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `v_p C(3n, n) = 1`. -/
lemma val_choose_three_mul : padicValNat p ((3 * (p - s)).choose (p - s)) = 1 := by
  have hsq := three_mul_lt_sq p hp5
  have e : (3 * (p - s)).choose (p - s) = (2 * (p - s) + (p - s)).choose (p - s) := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_one p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega), mod_eq_sub_of_lt_two_mul p _ (by omega) (by omega)]
  omega

include hk

/-- `v_p C(2n, k) = 0`. -/
lemma val_choose_two_mul_k : padicValNat p ((2 * (p - s)).choose k) = 0 := by
  have hsq := three_mul_lt_sq p hp5
  have e : (2 * (p - s)).choose k = ((2 * (p - s) - k) + k).choose k := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_zero p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega), mod_eq_sub_of_lt_two_mul p _ (by omega) (by omega)]
  omega

/-- `v_p C(2n + 2k, 2k) = [s ≤ k]`. -/
lemma val_choose_two_mul_add : padicValNat p ((2 * (p - s) + 2 * k).choose (2 * k)) =
    if s ≤ k then 1 else 0 := by
  have hsq := three_mul_lt_sq p hp5
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.out.odd_of_ne_two (by omega))
  rw [val_choose_lt_sq p _ _ (by omega)]
  rw [Nat.mod_eq_of_lt (by omega), mod_eq_sub_of_lt_two_mul p _ (by omega) (by omega)]
  split_ifs <;> omega

/-- `v_p C(n + k, k) = [s ≤ k]`. -/
lemma val_choose_add : padicValNat p ((p - s + k).choose k) = if s ≤ k then 1 else 0 := by
  have hsq := three_mul_lt_sq p hp5
  rw [val_choose_lt_sq p _ _ (by omega)]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

/-- `v_p C(n, k) = 0`. -/
lemma val_choose_k : padicValNat p ((p - s).choose k) = 0 := by
  have hsq := three_mul_lt_sq p hp5
  have e : (p - s).choose k = ((p - s - k) + k).choose k := by
    congr 1; omega
  rw [e]
  refine val_choose_eq_zero p _ _ (by omega) ?_
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end vals

/-! ### Main results -/

/-- **Termwise valuation bound.** With `n = p - s`, `1 ≤ s`, `3 s + 1 ≤ p`, `2 k ≤ n + 1`:
`v_p(denominator) + 3 ≤ v_p(numerator)` for the `k`-th term of the Whipple-transformed sum. -/
theorem term_val (p s k : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hs : 1 ≤ s) (h3s : 3 * s + 1 ≤ p)
    (hk : 2 * k ≤ p - s + 1) :
    padicValNat p (((2 * (p - s)).choose k) ^ 2 * ((2 * (p - s) + 2 * k).choose (2 * k))) + 3
      ≤ padicValNat p (((2 * (p - s)).choose (p - s)) ^ 2 * ((3 * (p - s)).choose (p - s)) *
          ((p - s).choose k) ^ 2 * ((p - s + k).choose k) * ((p - s + 1).choose (2 * k))) := by
  have h1 : (2 * (p - s)).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h2 : (2 * (p - s) + 2 * k).choose (2 * k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h3 : (2 * (p - s)).choose (p - s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h4 : (3 * (p - s)).choose (p - s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h5 : (p - s).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h6 : (p - s + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h7 : (p - s + 1).choose (2 * k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [padicValNat.mul (pow_ne_zero 2 h1) h2, padicValNat.pow,
    padicValNat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) h4)
      (pow_ne_zero 2 h5)) h6) h7,
    padicValNat.mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) h4) (pow_ne_zero 2 h5)) h6,
    padicValNat.mul (mul_ne_zero (pow_ne_zero 2 h3) h4) (pow_ne_zero 2 h5),
    padicValNat.mul (pow_ne_zero 2 h3) h4, padicValNat.pow, padicValNat.pow,
    val_choose_two_mul p s hp5 hs h3s, val_choose_three_mul p s hp5 hs h3s,
    val_choose_two_mul_k p s k hp5 hs h3s hk, val_choose_two_mul_add p s k hp5 hs h3s hk,
    val_choose_add p s k hp5 hs h3s hk, val_choose_k p s k hp5 hs h3s hk]
  split_ifs <;> omega

/-- **Termwise `p`-adic valuation `≥ 3` over `ℚ`.** The `k`-th summand of the Whipple-transformed
formula (prefactor included) has `p`-adic valuation at least `3`. -/
theorem term_padicValRat (p s k : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hs : 1 ≤ s)
    (h3s : 3 * s + 1 ≤ p) (hk : 2 * k ≤ p - s + 1) :
    3 ≤ padicValRat p
      ((((2 * (p - s)).choose (p - s) : ℚ) ^ 2 * ((3 * (p - s)).choose (p - s)) *
          ((p - s).choose k) ^ 2 * ((p - s + k).choose k) * ((p - s + 1).choose (2 * k))) /
        (((2 * (p - s)).choose k : ℚ) ^ 2 * ((2 * (p - s) + 2 * k).choose (2 * k)))) := by
  have h1 : (2 * (p - s)).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h2 : (2 * (p - s) + 2 * k).choose (2 * k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h3 : (2 * (p - s)).choose (p - s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h4 : (3 * (p - s)).choose (p - s) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h5 : (p - s).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h6 : (p - s + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h7 : (p - s + 1).choose (2 * k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hN : ((2 * (p - s)).choose (p - s) : ℚ) ^ 2 * ((3 * (p - s)).choose (p - s)) *
      ((p - s).choose k) ^ 2 * ((p - s + k).choose k) * ((p - s + 1).choose (2 * k)) =
      ((((2 * (p - s)).choose (p - s)) ^ 2 * ((3 * (p - s)).choose (p - s)) *
        ((p - s).choose k) ^ 2 * ((p - s + k).choose k) * ((p - s + 1).choose (2 * k)) : ℕ) : ℚ) := by
    push_cast; ring
  have hD : ((2 * (p - s)).choose k : ℚ) ^ 2 * ((2 * (p - s) + 2 * k).choose (2 * k)) =
      ((((2 * (p - s)).choose k) ^ 2 * ((2 * (p - s) + 2 * k).choose (2 * k)) : ℕ) : ℚ) := by
    push_cast; ring
  have hN0 : (((2 * (p - s)).choose (p - s)) ^ 2 * ((3 * (p - s)).choose (p - s)) *
        ((p - s).choose k) ^ 2 * ((p - s + k).choose k) * ((p - s + 1).choose (2 * k)) : ℕ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) h4)
      (pow_ne_zero 2 h5)) h6) h7
  have hD0 : (((2 * (p - s)).choose k) ^ 2 * ((2 * (p - s) + 2 * k).choose (2 * k)) : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h1) h2
  rw [hN, hD, padicValRat.div (Nat.cast_ne_zero.2 hN0) (Nat.cast_ne_zero.2 hD0),
    padicValRat.of_nat, padicValRat.of_nat]
  have := term_val p s k hp5 hs h3s hk
  omega

end NTLab.Bala374605

#print axioms NTLab.Bala374605.term_val
#print axioms NTLab.Bala374605.term_padicValRat
#print axioms NTLab.Bala374605.a_eq_rhs_small
