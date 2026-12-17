import Mathlib
import NTLab.PInt

/-!
# Faulhaber sums modulo `p^2` and `p`-integrality of `p * B_i`

Elementary consequences of the von Staudt–Clausen theorem (`vonStaudt_clausen`) and
Faulhaber's formula (`sum_range_pow`) for an odd prime `p`, expressed with the
`PInt.IsPInt` / `PInt.ModP` toolkit.

* `pB_pint`                 : `p * B_i` is `p`-integral for every `i` (`p ≠ 2`).
* `bernoulli_pint_of_not_dvd`: `B_i` is `p`-integral when `(p - 1) ∤ i` (`p ≠ 2`).
* `pB_modP_neg_one`         : `p * B_{2k} ≡ -1 (mod p)` when `(p - 1) ∣ 2k`, `k > 0`.
* `faulhaber_modP2`         : for `p ≥ 5`, `a ≥ 1`,
  `∑_{k < p} k^a ≡ p B_a + (a/2) p^2 B_{a-1} (mod p^2)`.

Throughout, `bernoulli` is Mathlib's `bernoulli` with `bernoulli 1 = -1/2`.
-/

open PInt Finset

namespace FaulhaberModP

variable {p : ℕ}

/-! ### von Staudt–Clausen in subtraction form, and small helpers -/

/-- von Staudt–Clausen: `B_{2k} = m - ∑_{q prime, (q-1) ∣ 2k} 1/q` for some integer `m`. -/
theorem bernoulli_even_eq (k : ℕ) :
    ∃ m : ℤ, bernoulli (2 * k) = (m : ℚ) -
      ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q := by
  obtain ⟨m, hm⟩ := Set.mem_range.1 (Bernoulli.vonStaudt_clausen k)
  exact ⟨m, eq_sub_of_add_eq hm.symm⟩

theorem not_dvd_two (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)

theorem isPInt_neg_half (hp : p.Prime) (hp2 : p ≠ 2) : IsPInt p (-1 / 2 : ℚ) :=
  IsPInt.of_mul_natCast_eq (m := -1) (d := 2) (not_dvd_two hp hp2) (by norm_num)

/-- `1 / q` is `p`-integral for a prime `q ≠ p`. -/
theorem isPInt_one_div_prime_of_ne (hp : p.Prime) {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsPInt p (1 / (q : ℚ)) :=
  IsPInt.one_div_natCast fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)

/-- `p * (1 / q)` is `p`-integral for any prime `q`. -/
theorem isPInt_p_mul_one_div_prime (hp : p.Prime) {q : ℕ} (hq : q.Prime) :
    IsPInt p ((p : ℚ) * (1 / q)) := by
  by_cases hpq : p = q
  · subst hpq
    have h0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [mul_one_div_cancel h0]
    exact IsPInt.one hp
  · exact (IsPInt.natCast hp p).mul hp (isPInt_one_div_prime_of_ne hp hq hpq)

/-! ### (A) `p * B_i` is `p`-integral -/

theorem pB_pint (hp : p.Prime) (hp2 : p ≠ 2) (i : ℕ) : IsPInt p ((p : ℚ) * bernoulli i) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · obtain ⟨m, hm⟩ := bernoulli_even_eq k
    rw [hm, mul_sub, mul_sum]
    refine ((IsPInt.natCast hp p).mul hp (IsPInt.intCast hp m)).sub hp (IsPInt.sum hp ?_)
    intro q hq
    exact isPInt_p_mul_one_div_prime hp (mem_filter.1 hq).2.1
  · rcases k with _ | k
    · show IsPInt p ((p : ℚ) * bernoulli 1)
      rw [bernoulli_one]
      exact (IsPInt.natCast hp p).mul hp (isPInt_neg_half hp hp2)
    · rw [bernoulli_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega), mul_zero]
      exact IsPInt.zero hp

/-! ### (B) `B_i` is `p`-integral when `(p - 1) ∤ i` -/

theorem bernoulli_pint_of_not_dvd (hp : p.Prime) (hp2 : p ≠ 2) (i : ℕ) (h : ¬ (p - 1) ∣ i) :
    IsPInt p (bernoulli i) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · obtain ⟨m, hm⟩ := bernoulli_even_eq k
    rw [hm]
    refine (IsPInt.intCast hp m).sub hp (IsPInt.sum hp ?_)
    intro q hq
    obtain ⟨_, hq, hqd⟩ := mem_filter.1 hq
    refine isPInt_one_div_prime_of_ne hp hq ?_
    rintro rfl
    exact h hqd
  · rcases k with _ | k
    · show IsPInt p (bernoulli 1)
      rw [bernoulli_one]
      exact isPInt_neg_half hp hp2
    · rw [bernoulli_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega)]
      exact IsPInt.zero hp

/-! ### (C) `p * B_{2k} ≡ -1 (mod p)` when `(p - 1) ∣ 2k` -/

theorem pB_modP_neg_one (hp : p.Prime) (_hp2 : p ≠ 2) (k : ℕ) (hk : 0 < k)
    (h : (p - 1) ∣ 2 * k) : ModP p 1 ((p : ℚ) * bernoulli (2 * k)) (-1) := by
  obtain ⟨m, hm⟩ := bernoulli_even_eq k
  have hmem : p ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) := by
    have h1 := Nat.le_of_dvd (by omega) h
    have h2 := hp.two_le
    exact mem_filter.2 ⟨mem_range.2 (by omega), hp, h⟩
  have ht : IsPInt p ((m : ℚ) -
      ∑ q ∈ ((range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)).erase p,
        (1 : ℚ) / q) := by
    refine (IsPInt.intCast hp m).sub hp (IsPInt.sum hp ?_)
    intro q hq
    have hqp : q ≠ p := ne_of_mem_erase hq
    have hq' := (mem_filter.1 (mem_of_mem_erase hq)).2.1
    exact isPInt_one_div_prime_of_ne hp hq' (Ne.symm hqp)
  refine ModP.of_eq_add hp ht ?_
  rw [hm, ← add_sum_erase _ _ hmem]
  have h0 : (p : ℚ) * (1 / p) = 1 := mul_one_div_cancel (by exact_mod_cast hp.ne_zero)
  linear_combination -h0

/-! ### (D) Faulhaber sums modulo `p^2` -/

/-- `v + 4 ≤ 5 ^ (v + 1)`. -/
theorem add_four_le_five_pow (v : ℕ) : v + 4 ≤ 5 ^ (v + 1) := by
  induction v with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

/-- For `p ≥ 5` and `s ≥ 3`, `p^(s-3) / s` is `p`-integral. -/
theorem isPInt_pow_div (hp : p.Prime) (hp5 : 5 ≤ p) (s : ℕ) (hs : 3 ≤ s) :
    IsPInt p ((p : ℚ) ^ (s - 3) / s) := by
  obtain ⟨v, t, ht, hst⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : s ≠ 0) p hp.ne_one
  have hvs : v ≤ s - 3 := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · omega
    · have h1 : p ^ v ≤ s := Nat.le_of_dvd (by omega) ⟨t, hst⟩
      have h2 : 5 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp5 v
      have h3 := add_four_le_five_pow (v - 1)
      rw [Nat.sub_add_cancel hv] at h3
      omega
  obtain ⟨w, hw⟩ : ∃ w, s - 3 = w + v := ⟨s - 3 - v, by omega⟩
  have ht0 : (t : ℚ) ≠ 0 := by
    have : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hst
      omega
    exact_mod_cast this
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs' : (s : ℚ) = (p : ℚ) ^ v * t := by exact_mod_cast hst
  have key : (p : ℚ) ^ (s - 3) / s = (p : ℚ) ^ w / t := by
    rw [hs', hw, pow_add, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hp0) ht0) ht0]
    ring
  rw [key]
  exact IsPInt.div_natCast hp ((IsPInt.natCast hp p).pow hp w) ht

/-- The `i`-th term of Faulhaber's formula for `∑_{k<p} k^(b+1)`, rewritten as
`C(b+1, i) * (p * B_i) * p^(b+1-i) / (b+2-i)`. -/
def cterm (p b i : ℕ) : ℚ :=
  ((b + 1).choose i : ℚ) * ((p : ℚ) * bernoulli i) * (p : ℚ) ^ (b + 1 - i)
    / ((b + 1 + 1 - i : ℕ) : ℚ)

/-- Faulhaber's formula in the `cterm` form. -/
theorem faulhaber_clean (b : ℕ) :
    ∑ k ∈ range p, (k : ℚ) ^ (b + 1) = ∑ i ∈ range (b + 1 + 1), cterm p b i := by
  rw [sum_range_pow]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ b + 1 := by rw [mem_range] at hi; omega
  have hq : ((b + 1).choose i : ℚ) * ((b : ℚ) + 1 + 1)
      = ((b + 1 + 1).choose i : ℚ) * ((b + 1 + 1 - i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_mul_succ_eq (b + 1) i
  have hpow : (p : ℚ) ^ (b + 1 + 1 - i) = p * (p : ℚ) ^ (b + 1 - i) := by
    rw [show b + 1 + 1 - i = (b + 1 - i) + 1 by omega, pow_succ]
    ring
  have hD : ((b + 1 + 1 - i : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : b + 1 + 1 - i ≠ 0)
  unfold cterm
  push_cast
  rw [div_eq_div_iff (by positivity) hD, hpow]
  linear_combination (-(p : ℚ) * bernoulli i * (p : ℚ) ^ (b + 1 - i)) * hq

theorem cterm_top (b : ℕ) : cterm p b (b + 1) = (p : ℚ) * bernoulli (b + 1) := by
  unfold cterm
  rw [Nat.choose_self, Nat.sub_self, show b + 1 + 1 - (b + 1) = 1 by omega]
  simp

theorem cterm_second (b : ℕ) :
    cterm p b b = ((b + 1 : ℕ) : ℚ) / 2 * (p : ℚ) ^ 2 * bernoulli b := by
  unfold cterm
  rw [show b + 1 - b = 1 by omega, show b + 1 + 1 - b = 2 by omega, Nat.choose_succ_self_right]
  push_cast
  ring

theorem cterm_modP_zero (hp : p.Prime) (hp5 : 5 ≤ p) (b i : ℕ) (hi : i < b) :
    ModP p 2 (cterm p b i) 0 := by
  have ht := isPInt_pow_div hp hp5 (b + 1 + 1 - i) (by omega)
  rw [show b + 1 + 1 - i - 3 = b - 1 - i by omega] at ht
  have key : cterm p b i = (p : ℚ) ^ 2 * (((b + 1).choose i : ℚ) * ((p : ℚ) * bernoulli i)
      * ((p : ℚ) ^ (b - 1 - i) / ((b + 1 + 1 - i : ℕ) : ℚ))) := by
    unfold cterm
    rw [show b + 1 - i = (b - 1 - i) + 2 by omega, pow_add]
    ring
  rw [key]
  exact ModP.zero_of hp
    (((IsPInt.natCast hp _).mul hp (pB_pint hp (by omega) i)).mul hp ht)

/-- **Lemma F.** For `p ≥ 5` prime and `a ≥ 1`,
`∑_{k<p} k^a ≡ p B_a + (a/2) p^2 B_{a-1} (mod p^2)` in `ℤ_(p)`. -/
theorem faulhaber_modP2 (hp : p.Prime) (hp5 : 5 ≤ p) (a : ℕ) (ha : 1 ≤ a) :
    ModP p 2 (∑ k ∈ Finset.range p, (k : ℚ) ^ a)
      ((p : ℚ) * bernoulli a + ((a : ℚ) / 2) * (p : ℚ) ^ 2 * bernoulli (a - 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, faulhaber_clean, sum_range_succ, sum_range_succ, cterm_top,
    cterm_second]
  have h0 : ModP p 2 (∑ i ∈ range b, cterm p b i) 0 := by
    have := ModP.sum hp (j := 2) (s := range b) (f := fun i => cterm p b i) (g := fun _ => 0)
      fun i hi => cterm_modP_zero hp hp5 b i (mem_range.1 hi)
    rwa [sum_const_zero] at this
  refine ModP.trans hp ((h0.add hp (ModP.refl hp _)).add hp (ModP.refl hp _))
    (ModP.of_eq hp ?_)
  push_cast
  ring

end FaulhaberModP

#print axioms FaulhaberModP.pB_pint
#print axioms FaulhaberModP.bernoulli_pint_of_not_dvd
#print axioms FaulhaberModP.pB_modP_neg_one
#print axioms FaulhaberModP.faulhaber_modP2
