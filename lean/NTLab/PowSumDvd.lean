import Mathlib

/-!
# Divisibility of power sums

Notation: `S(s,k) = ∑ i ∈ range k, (i:ℤ)^s`, `σ_s(k) = ∑ i ∈ range (k+1), (i:ℤ)^s`.

* `sum_range_pow_dvd` (L1): if `(p-1) ∤ s` and `p^b ∣ k` then `p^b ∣ S(s,k)`.
* `sum_range_pow_dvd_mul` (L2): if `p^b ∣ k` then `p^b ∣ p * S(s,k)`.
* `two_sigma_odd` (L3): `2 σ_{2t+1}(k) = k^(2t+1) + (2t+1) k S(2t,k) + k^2 z`.
* consequences `sigma_odd_nonexc`, `sigma_even_nonexc`, `sigma_odd_exc`, `sigma_even_exc`,
  `sigma_odd_two`, `two_sigma_odd_dvd`.
-/

namespace PowSumDvd

open Finset

/-! ### L1 -/

/-- If `(p-1) ∤ s` there is a natural number `g`, prime to `p`, with `g^s ≢ 1 (mod p)`. -/
theorem exists_nat_pow_ne_one (p : ℕ) (hp : p.Prime) (s : ℕ) (hs : ¬ (p - 1) ∣ s) :
    ∃ g : ℕ, ¬ p ∣ g ∧ (g : ZMod p) ^ s ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : ¬ ∀ x : (ZMod p)ˣ, x ^ s = 1 := by
    rw [FiniteField.forall_pow_eq_one_iff (ZMod p) s, ZMod.card]
    exact hs
  obtain ⟨a, ha⟩ := not_forall.mp h
  refine ⟨(a : ZMod p).val, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact a.ne_zero
  · rw [ZMod.natCast_zmod_val]
    intro h1
    apply ha
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact h1

/-- The sum of `s`-th powers over a complete residue system mod `p^b` vanishes in `ZMod (p^b)`
when `(p-1) ∤ s`. -/
theorem sum_range_zmod_pow_eq_zero (p : ℕ) (hp : p.Prime) (s : ℕ) (hs : ¬ (p - 1) ∣ s) (b : ℕ) :
    ∑ i ∈ range (p ^ b), ((i : ℕ) : ZMod (p ^ b)) ^ s = 0 := by
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨g, hg, hgs⟩ := exists_nat_pow_ne_one p hp s hs
  have hgcop : Nat.Coprime g (p ^ b) :=
    Nat.Coprime.pow_right b (hp.coprime_iff_not_dvd.mpr hg).symm
  -- pass to the Fintype sum
  have hsum : ∑ i ∈ range (p ^ b), ((i : ℕ) : ZMod (p ^ b)) ^ s = ∑ x : ZMod (p ^ b), x ^ s := by
    symm
    refine Finset.sum_nbij' (fun x => x.val) (fun i => (i : ZMod (p ^ b))) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_range.mpr (ZMod.val_lt x)
    · intro i _; exact mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro i hi; exact ZMod.val_cast_of_lt (mem_range.mp hi)
    · intro x _; rw [ZMod.natCast_zmod_val]
  rw [hsum]
  have hmul : (g : ZMod (p ^ b)) ^ s * ∑ x : ZMod (p ^ b), x ^ s = ∑ x : ZMod (p ^ b), x ^ s := by
    rw [Finset.mul_sum]
    have h := Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime g hgcop))
      (fun x : ZMod (p ^ b) => x ^ s)
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    show _ = (((ZMod.unitOfCoprime g hgcop : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) * x) ^ s
    rw [ZMod.coe_unitOfCoprime, mul_pow]
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg (dvd_zero _)
  obtain ⟨m, hm⟩ : ∃ m, g ^ s = m + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero _ hg0)
  have hm0 : ¬ p ∣ m := by
    intro hpm
    apply hgs
    have h : ((g ^ s : ℕ) : ZMod p) = ((m + 1 : ℕ) : ZMod p) := by rw [hm]
    rw [Nat.cast_pow, Nat.cast_add, (ZMod.natCast_eq_zero_iff m p).mpr hpm, zero_add,
      Nat.cast_one] at h
    exact h
  have hmcop : Nat.Coprime m (p ^ b) :=
    Nat.Coprime.pow_right b (hp.coprime_iff_not_dvd.mpr hm0).symm
  have hunit : IsUnit ((m : ℕ) : ZMod (p ^ b)) := by
    rw [← ZMod.coe_unitOfCoprime m hmcop]
    exact Units.isUnit _
  have hz : ((m : ℕ) : ZMod (p ^ b)) * ∑ x : ZMod (p ^ b), x ^ s = 0 := by
    have h : ((m : ℕ) : ZMod (p ^ b)) = (g : ZMod (p ^ b)) ^ s - 1 := by
      rw [← Nat.cast_pow, hm]
      push_cast
      ring
    rw [h, sub_mul, hmul, one_mul, sub_self]
  exact hunit.mul_right_eq_zero.mp hz

/-- **L1** (non-exceptional primes). -/
theorem sum_range_pow_dvd (p : ℕ) (hp : p.Prime) (s : ℕ) (hs : ¬ (p - 1) ∣ s) (b k : ℕ)
    (hk : p ^ b ∣ k) :
    (p : ℤ) ^ b ∣ ∑ i ∈ range k, (i : ℤ) ^ s := by
  obtain ⟨c, rfl⟩ := hk
  have h0 := sum_range_zmod_pow_eq_zero p hp s hs b
  have hT : ∀ c : ℕ, ∑ i ∈ range (p ^ b * c), ((i : ℕ) : ZMod (p ^ b)) ^ s = 0 := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      refine (Finset.sum_congr rfl fun x _ => ?_).trans h0
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have h2 : ((∑ i ∈ range (p ^ b * c), (i : ℤ) ^ s : ℤ) : ZMod (p ^ b)) = 0 := by
    push_cast
    exact hT c
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  rwa [Nat.cast_pow] at h3

/-! ### L2 -/

/-- `S(s, r k) ≡ r S(s, k) (mod k)`. -/
theorem sum_range_mul_sub_dvd (s r k : ℕ) :
    (k : ℤ) ∣ ∑ i ∈ range (r * k), (i : ℤ) ^ s - r * ∑ i ∈ range k, (i : ℤ) ^ s := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : (k : ℤ) ∣ ∑ x ∈ range k, (((r : ℤ) * k + x) ^ s - (x : ℤ) ^ s) := by
      refine Finset.dvd_sum fun x _ => ?_
      refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ s)
      exact ⟨r, by ring⟩
    rw [Finset.sum_sub_distrib] at h2
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := h2
    refine ⟨u + v, ?_⟩
    rw [Nat.succ_mul, Finset.sum_range_add]
    push_cast
    linear_combination hu + hv

/-- **L2** (all primes, losing one factor `p`). -/
theorem sum_range_pow_dvd_mul (p : ℕ) (hp : p.Prime) (s : ℕ) (b k : ℕ) (hk : p ^ b ∣ k) :
    (p : ℤ) ^ b ∣ (p : ℤ) * ∑ i ∈ range k, (i : ℤ) ^ s := by
  have _ := hp
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    obtain ⟨c, rfl⟩ := hk
    have h1 := ih (p ^ b * c) (dvd_mul_right _ _)
    obtain ⟨u, hu⟩ := sum_range_mul_sub_dvd s p (p ^ b * c)
    have e : p ^ (b + 1) * c = p * (p ^ b * c) := by ring
    rw [e]
    have h : ∑ i ∈ range (p * (p ^ b * c)), (i : ℤ) ^ s
        = p * ∑ i ∈ range (p ^ b * c), (i : ℤ) ^ s + ((p ^ b * c : ℕ) : ℤ) * u := by
      linear_combination hu
    rw [h, pow_succ']
    apply mul_dvd_mul_left
    apply dvd_add h1
    refine Dvd.dvd.mul_right ?_ u
    push_cast
    exact dvd_mul_right _ _

/-! ### L3 -/

/-- `(x + y)^(m+1) ≡ y^(m+1) + (m+1) x y^m (mod x^2)`. -/
theorem add_pow_succ_mod_sq (x y : ℤ) (m : ℕ) :
    ∃ q : ℤ, (x + y) ^ (m + 1) = y ^ (m + 1) + (m + 1) * x * y ^ m + x ^ 2 * q := by
  induction m with
  | zero => exact ⟨0, by push_cast; ring⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(m + 1) * y ^ m + q * (x + y), ?_⟩
    rw [pow_succ (x + y) (m + 1), hq]
    push_cast
    ring

/-- **L3** (odd exponent reflection). -/
theorem two_sigma_odd (t k : ℕ) :
    ∃ z : ℤ, 2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)
      = (k : ℤ) ^ (2 * t + 1) + (2 * t + 1) * k * ∑ i ∈ range k, (i : ℤ) ^ (2 * t)
        + (k : ℤ) ^ 2 * z := by
  have hrefl : ∑ i ∈ range (k + 1), ((k : ℤ) - i) ^ (2 * t + 1)
      = ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1) := by
    have h := Finset.sum_range_reflect (fun i : ℕ => (i : ℤ) ^ (2 * t + 1)) (k + 1)
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have e : k + 1 - 1 - j = k - j := by omega
    show _ = ((k + 1 - 1 - j : ℕ) : ℤ) ^ (2 * t + 1)
    rw [e, Nat.cast_sub hj']
  have h1 : ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)
      = ∑ i ∈ range k, (i : ℤ) ^ (2 * t + 1) + (k : ℤ) ^ (2 * t + 1) :=
    Finset.sum_range_succ _ k
  have h2 : ∑ i ∈ range (k + 1), ((k : ℤ) - i) ^ (2 * t + 1)
      = ∑ i ∈ range k, ((k : ℤ) - i) ^ (2 * t + 1) + ((k : ℤ) - k) ^ (2 * t + 1) :=
    Finset.sum_range_succ _ k
  have h0 : ((k : ℤ) - k) ^ (2 * t + 1) = 0 := by simp
  have hterm : ∀ i ∈ range k, (k : ℤ) ^ 2 ∣
      (i : ℤ) ^ (2 * t + 1) + ((k : ℤ) - i) ^ (2 * t + 1)
        - (2 * t + 1) * k * (i : ℤ) ^ (2 * t) := by
    intro i _
    obtain ⟨q, hq⟩ := add_pow_succ_mod_sq (k : ℤ) (-(i : ℤ)) (2 * t)
    have e1 : (-(i : ℤ)) ^ (2 * t + 1) = -(i : ℤ) ^ (2 * t + 1) :=
      Odd.neg_pow (odd_two_mul_add_one t) _
    have e2 : (-(i : ℤ)) ^ (2 * t) = (i : ℤ) ^ (2 * t) := Even.neg_pow (even_two_mul t) _
    rw [e1, e2] at hq
    refine ⟨q, ?_⟩
    rw [sub_eq_add_neg (k : ℤ) (i : ℤ), hq]
    push_cast
    ring
  obtain ⟨z, hz⟩ := Finset.dvd_sum hterm
  refine ⟨z, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hz
  linear_combination hz + h1 + h2 - hrefl + h0

/-! ### Consequences -/

theorem natCast_pow_dvd {p b k : ℕ} (h : p ^ b ∣ k) : (p : ℤ) ^ b ∣ (k : ℤ) := by
  exact_mod_cast Int.natCast_dvd_natCast.mpr h

theorem pow_two_mul_dvd_sq {P k : ℤ} {b : ℕ} (h : P ^ b ∣ k) : P ^ (2 * b) ∣ k ^ 2 := by
  rw [pow_mul']
  exact pow_dvd_pow_of_dvd h 2

theorem isCoprime_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : IsCoprime (p : ℤ) 2 := by
  have h := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  exact_mod_cast h

/-- Core of the odd-exponent statements, case `P^b ∣ k`. -/
theorem odd_core_left (P c : ℤ) (t b k : ℕ) (ht : 1 ≤ t) (hk : P ^ b ∣ (k : ℤ))
    (hS : P ^ b ∣ c * ∑ i ∈ range k, (i : ℤ) ^ (2 * t)) :
    P ^ (2 * b) ∣ c * (2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)) := by
  obtain ⟨z, hz⟩ := two_sigma_odd t k
  have hsq : P ^ (2 * b) ∣ (k : ℤ) ^ 2 := pow_two_mul_dvd_sq hk
  have h1 : P ^ (2 * b) ∣ (k : ℤ) ^ (2 * t + 1) := hsq.trans (pow_dvd_pow _ (by omega))
  have h2 : P ^ (2 * b) ∣ (k : ℤ) * (c * ∑ i ∈ range k, (i : ℤ) ^ (2 * t)) := by
    rw [two_mul, pow_add]
    exact mul_dvd_mul hk hS
  rw [hz]
  have h : c * ((k : ℤ) ^ (2 * t + 1) + (2 * t + 1) * k * ∑ i ∈ range k, (i : ℤ) ^ (2 * t)
        + (k : ℤ) ^ 2 * z)
      = c * (k : ℤ) ^ (2 * t + 1)
        + (2 * t + 1) * ((k : ℤ) * (c * ∑ i ∈ range k, (i : ℤ) ^ (2 * t)))
        + (k : ℤ) ^ 2 * (c * z) := by ring
  rw [h]
  exact dvd_add (dvd_add (h1.mul_left _) (h2.mul_left _)) (hsq.mul_right _)

/-- Core of the odd-exponent statements, both cases. -/
theorem odd_core (p : ℕ) (c : ℤ) (t b : ℕ) (ht : 1 ≤ t)
    (hS : ∀ k : ℕ, p ^ b ∣ k → (p : ℤ) ^ b ∣ c * ∑ i ∈ range k, (i : ℤ) ^ (2 * t))
    (k : ℕ) (hk : p ^ b ∣ k ∨ p ^ b ∣ k + 1) :
    (p : ℤ) ^ (2 * b) ∣ c * (2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)) := by
  rcases hk with hk | hk
  · exact odd_core_left _ c t b k ht (natCast_pow_dvd hk) (hS k hk)
  · have hk' : (p : ℤ) ^ b ∣ ((k + 1 : ℕ) : ℤ) := natCast_pow_dvd hk
    have h := odd_core_left _ c t b (k + 1) ht hk' (hS (k + 1) hk)
    rw [Finset.sum_range_succ _ (k + 1)] at h
    have h3 : (p : ℤ) ^ (2 * b) ∣ ((k + 1 : ℕ) : ℤ) ^ (2 * t + 1) :=
      (pow_two_mul_dvd_sq hk').trans (pow_dvd_pow _ (by omega))
    have e : c * (2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1))
        = c * (2 * (∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)
            + ((k + 1 : ℕ) : ℤ) ^ (2 * t + 1)))
          - c * 2 * ((k + 1 : ℕ) : ℤ) ^ (2 * t + 1) := by ring
    rw [e]
    exact dvd_sub h (h3.mul_left _)

/-- Non-exceptional odd primes, odd exponent: no loss. -/
theorem sigma_odd_nonexc (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) (he : Even e) (he2 : 2 ≤ e)
    (hpe : ¬ (p - 1) ∣ e) (k b : ℕ) (hk : p ^ b ∣ k ∨ p ^ b ∣ k + 1) :
    (p : ℤ) ^ (2 * b) ∣ ∑ i ∈ range (k + 1), (i : ℤ) ^ (e + 1) := by
  obtain ⟨t, rfl⟩ := he.two_dvd
  have ht : 1 ≤ t := by omega
  have h := odd_core p 1 t b ht
    (fun k hk => by rw [one_mul]; exact sum_range_pow_dvd p hp (2 * t) hpe b k hk) k hk
  rw [one_mul] at h
  have hcop : IsCoprime ((p : ℤ) ^ (2 * b)) 2 := (isCoprime_two hp hp2).pow_left
  exact hcop.dvd_of_dvd_mul_left h

/-- Non-exceptional primes, even exponent: no loss. -/
theorem sigma_even_nonexc (p : ℕ) (hp : p.Prime) (e : ℕ) (he2 : 1 ≤ e)
    (hpe : ¬ (p - 1) ∣ e) (k b : ℕ) (hk : p ^ b ∣ k ∨ p ^ b ∣ k + 1) :
    (p : ℤ) ^ b ∣ ∑ i ∈ range (k + 1), (i : ℤ) ^ e := by
  rcases hk with hk | hk
  · rw [Finset.sum_range_succ]
    exact dvd_add (sum_range_pow_dvd p hp e hpe b k hk)
      (dvd_pow (natCast_pow_dvd hk) (by omega))
  · exact sum_range_pow_dvd p hp e hpe b (k + 1) hk

/-- All odd primes, odd exponent: lose one factor `p`. -/
theorem sigma_odd_exc (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) (he : Even e) (he2 : 2 ≤ e)
    (k b : ℕ) (hk : p ^ b ∣ k ∨ p ^ b ∣ k + 1) :
    (p : ℤ) ^ (2 * b) ∣ (p : ℤ) * ∑ i ∈ range (k + 1), (i : ℤ) ^ (e + 1) := by
  obtain ⟨t, rfl⟩ := he.two_dvd
  have ht : 1 ≤ t := by omega
  have h := odd_core p p t b ht
    (fun k hk => sum_range_pow_dvd_mul p hp (2 * t) b k hk) k hk
  rw [mul_left_comm] at h
  have hcop : IsCoprime ((p : ℤ) ^ (2 * b)) 2 := (isCoprime_two hp hp2).pow_left
  exact hcop.dvd_of_dvd_mul_left h

/-- All primes, even exponent: lose one factor `p`. -/
theorem sigma_even_exc (p : ℕ) (hp : p.Prime) (e : ℕ) (he2 : 1 ≤ e)
    (k b : ℕ) (hk : p ^ b ∣ k ∨ p ^ b ∣ k + 1) :
    (p : ℤ) ^ b ∣ (p : ℤ) * ∑ i ∈ range (k + 1), (i : ℤ) ^ e := by
  rcases hk with hk | hk
  · rw [Finset.sum_range_succ, mul_add]
    exact dvd_add (sum_range_pow_dvd_mul p hp e b k hk)
      ((dvd_pow (natCast_pow_dvd hk) (by omega)).mul_left _)
  · exact sum_range_pow_dvd_mul p hp e b (k + 1) hk

/-- The prime 2, odd exponent: lose a factor 4. -/
theorem sigma_odd_two (e : ℕ) (he : Even e) (he2 : 2 ≤ e) (k b : ℕ)
    (hk : 2 ^ b ∣ k ∨ 2 ^ b ∣ k + 1) :
    (2 : ℤ) ^ (2 * b) ∣ 4 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (e + 1) := by
  obtain ⟨t, rfl⟩ := he.two_dvd
  have ht : 1 ≤ t := by omega
  have h := odd_core 2 2 t b ht
    (fun k hk => by exact_mod_cast sum_range_pow_dvd_mul 2 Nat.prime_two (2 * t) b k hk) k hk
  have e4 : (4 : ℤ) * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)
      = 2 * (2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)) := by ring
  rw [e4]
  exact_mod_cast h

/-- `k ∣ 2 σ_{2t+1}(k)`. -/
theorem natCast_dvd_two_sigma_odd (t k : ℕ) :
    (k : ℤ) ∣ 2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1) := by
  obtain ⟨z, hz⟩ := two_sigma_odd t k
  rw [hz]
  refine dvd_add (dvd_add (dvd_pow_self _ (by omega)) ?_) ?_
  · exact (dvd_mul_left _ _).mul_right _
  · exact (dvd_pow_self _ (by norm_num)).mul_right _

/-- Global: `k (k+1) ∣ 2 σ_e(k)` for odd `e`. -/
theorem two_sigma_odd_dvd (t k : ℕ) :
    (k : ℤ) * (k + 1) ∣ 2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1) := by
  have h1 := natCast_dvd_two_sigma_odd t k
  have h2 := natCast_dvd_two_sigma_odd t (k + 1)
  rw [Finset.sum_range_succ _ (k + 1)] at h2
  have hcop : IsCoprime (k : ℤ) (k + 1) := ⟨-1, 1, by ring⟩
  refine hcop.mul_dvd h1 ?_
  have e : 2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)
      = 2 * (∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1) + ((k + 1 : ℕ) : ℤ) ^ (2 * t + 1))
        - 2 * ((k + 1 : ℕ) : ℤ) ^ (2 * t + 1) := by ring
  rw [e]
  have h3 : ((k : ℤ) + 1) ∣ ((k + 1 : ℕ) : ℤ) ^ (2 * t + 1) := by
    push_cast
    exact dvd_pow_self _ (by omega)
  have h2' : ((k : ℤ) + 1) ∣
      2 * (∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1)
        + ((k + 1 : ℕ) : ℤ) ^ (2 * t + 1)) := by
    have e' : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e']
    exact h2
  exact dvd_sub h2' (h3.mul_left _)

end PowSumDvd

#print axioms PowSumDvd.sum_range_pow_dvd
#print axioms PowSumDvd.sum_range_pow_dvd_mul
#print axioms PowSumDvd.two_sigma_odd
#print axioms PowSumDvd.sigma_odd_nonexc
#print axioms PowSumDvd.sigma_even_nonexc
#print axioms PowSumDvd.sigma_odd_exc
#print axioms PowSumDvd.sigma_even_exc
#print axioms PowSumDvd.sigma_odd_two
#print axioms PowSumDvd.two_sigma_odd_dvd
