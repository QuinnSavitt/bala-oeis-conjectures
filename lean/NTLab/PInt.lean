import Mathlib

/-!
# `p`-integral rationals and congruences modulo `p^j`

A small, elementary toolkit for working in `ℤ_(p)` (the localisation of `ℤ` at `p`,
viewed as a subring of `ℚ`) without any `padicValRat`/`Padic` machinery.

* `PInt.IsPInt p x` : `x : ℚ` is `p`-integral, i.e. `p` does not divide the reduced
  denominator `x.den`.
* `PInt.ModP p j x y` : `x ≡ y (mod p^j)` in `ℤ_(p)`, i.e. `(x - y) / p^j` is `p`-integral.

Primality of `p` is passed as an explicit hypothesis `hp : p.Prime` and only where it is
actually used (e.g. `IsPInt.neg`, `IsPInt.inv_natCast`, `ModP.symm` need nothing).
-/

namespace PInt

/-- `x` is `p`-integral: `p` does not divide the reduced denominator. -/
def IsPInt (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

/-- Congruence modulo `p^j` in `ℤ_(p)`: `(x - y) / p^j` is `p`-integral. -/
def ModP (p j : ℕ) (x y : ℚ) : Prop := IsPInt p ((x - y) / (p : ℚ) ^ j)

variable {p j k : ℕ} {x y z x' y' t : ℚ}

/-! ### Basic `IsPInt` facts -/

theorem isPInt_iff_not_dvd_den : IsPInt p x ↔ ¬ p ∣ x.den := Iff.rfl

theorem IsPInt.of_den_eq_one (hp : p.Prime) (h : x.den = 1) : IsPInt p x := by
  unfold IsPInt
  rw [h, Nat.dvd_one]
  exact hp.ne_one

theorem IsPInt.natCast (hp : p.Prime) (n : ℕ) : IsPInt p (n : ℚ) :=
  IsPInt.of_den_eq_one hp (Rat.den_natCast n)

theorem IsPInt.intCast (hp : p.Prime) (n : ℤ) : IsPInt p (n : ℚ) :=
  IsPInt.of_den_eq_one hp (Rat.den_intCast n)

theorem IsPInt.zero (hp : p.Prime) : IsPInt p (0 : ℚ) :=
  IsPInt.of_den_eq_one hp Rat.den_zero

theorem IsPInt.one (hp : p.Prime) : IsPInt p (1 : ℚ) :=
  IsPInt.of_den_eq_one hp Rat.den_one

theorem IsPInt.ofNat (hp : p.Prime) (n : ℕ) [n.AtLeastTwo] :
    IsPInt p (OfNat.ofNat n : ℚ) :=
  IsPInt.natCast hp n

/-! ### Closure properties -/

theorem IsPInt.add (hp : p.Prime) (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x + y) := by
  intro h
  rcases hp.dvd_mul.1 (dvd_trans h (Rat.add_den_dvd x y)) with h' | h'
  · exact hx h'
  · exact hy h'

theorem IsPInt.neg (hx : IsPInt p x) : IsPInt p (-x) := by
  unfold IsPInt at *
  rwa [Rat.neg_den]

theorem IsPInt.sub (hp : p.Prime) (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x - y) := by
  intro h
  rcases hp.dvd_mul.1 (dvd_trans h (Rat.sub_den_dvd x y)) with h' | h'
  · exact hx h'
  · exact hy h'

theorem IsPInt.mul (hp : p.Prime) (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x * y) := by
  intro h
  rcases hp.dvd_mul.1 (dvd_trans h (Rat.mul_den_dvd x y)) with h' | h'
  · exact hx h'
  · exact hy h'

theorem IsPInt.pow (hp : p.Prime) (hx : IsPInt p x) (n : ℕ) : IsPInt p (x ^ n) := by
  intro h
  rw [Rat.den_pow] at h
  exact hx (hp.dvd_of_dvd_pow h)

theorem IsPInt.sum (hp : p.Prime) {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun q => IsPInt p q) (fun _ _ ha hb => ha.add hp hb)
    (IsPInt.zero hp) hf

theorem IsPInt.prod (hp : p.Prime) {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∏ i ∈ s, f i) :=
  Finset.prod_induction f (fun q => IsPInt p q) (fun _ _ ha hb => ha.mul hp hb)
    (IsPInt.one hp) hf

theorem IsPInt.natCast_mul (hp : p.Prime) (n : ℕ) (hx : IsPInt p x) : IsPInt p (n * x) :=
  (IsPInt.natCast hp n).mul hp hx

theorem IsPInt.intCast_mul (hp : p.Prime) (n : ℤ) (hx : IsPInt p x) : IsPInt p (n * x) :=
  (IsPInt.intCast hp n).mul hp hx

/-! ### Inverses of units -/

/-- `1 / n` is `p`-integral when `p ∤ n`. No primality needed. -/
theorem IsPInt.inv_natCast {n : ℕ} (hn : ¬ p ∣ n) : IsPInt p ((n : ℚ)⁻¹) := by
  unfold IsPInt
  rw [Rat.inv_natCast_den]
  split_ifs with h
  · subst h
    exact absurd (dvd_zero p) hn
  · exact hn

theorem IsPInt.one_div_natCast {n : ℕ} (hn : ¬ p ∣ n) : IsPInt p (1 / (n : ℚ)) := by
  rw [one_div]
  exact IsPInt.inv_natCast hn

theorem IsPInt.inv_intCast {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : IsPInt p ((n : ℚ)⁻¹) := by
  unfold IsPInt
  rw [Rat.inv_intCast_den]
  split_ifs with h
  · subst h
    exact absurd (dvd_zero (p : ℤ)) hn
  · rwa [← Int.natCast_dvd]

theorem IsPInt.one_div_intCast {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : IsPInt p (1 / (n : ℚ)) := by
  rw [one_div]
  exact IsPInt.inv_intCast hn

theorem IsPInt.div_natCast (hp : p.Prime) (hx : IsPInt p x) {n : ℕ} (hn : ¬ p ∣ n) :
    IsPInt p (x / n) := by
  rw [div_eq_mul_inv]
  exact hx.mul hp (IsPInt.inv_natCast hn)

theorem IsPInt.div_intCast (hp : p.Prime) (hx : IsPInt p x) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    IsPInt p (x / n) := by
  rw [div_eq_mul_inv]
  exact hx.mul hp (IsPInt.inv_intCast hn)

/-- `x⁻¹` is `p`-integral when `p ∤ x.num` (the case `x = 0` is vacuous since `p ∣ 0`). -/
theorem IsPInt.inv (hp : p.Prime) (hnum : ¬ (p : ℤ) ∣ x.num) : IsPInt p x⁻¹ := by
  have : x⁻¹ = (x.den : ℚ) * ((x.num : ℚ))⁻¹ := by
    nth_rewrite 1 [← Rat.num_div_den x]
    rw [inv_div, div_eq_mul_inv]
  rw [this]
  exact (IsPInt.natCast hp _).mul hp (IsPInt.inv_intCast hnum)

/-! ### Characterisation by clearing denominators -/

/-- Reverse direction of the characterisation: if `x * d = m` with `p ∤ d` then `x` is
`p`-integral. No primality needed. -/
theorem IsPInt.of_mul_natCast_eq {m : ℤ} {d : ℕ} (hd : ¬ p ∣ d) (h : x * d = m) :
    IsPInt p x := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd (dvd_zero p)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hx : x = (m : ℚ) / ((d : ℤ) : ℚ) := by
    rw [Int.cast_natCast]
    exact (eq_div_iff hdq).2 h
  have hden : x.den ∣ d := by
    rw [hx, Rat.intCast_div_eq_divInt]
    exact_mod_cast Rat.den_dvd m d
  intro hpx
  exact hd (dvd_trans hpx hden)

theorem isPInt_iff : IsPInt p x ↔ ∃ (m : ℤ) (d : ℕ), ¬ p ∣ d ∧ x * d = m := by
  constructor
  · intro hx
    exact ⟨x.num, x.den, hx, Rat.mul_den_eq_num x⟩
  · rintro ⟨m, d, hd, h⟩
    exact IsPInt.of_mul_natCast_eq hd h

/-- If `x` is `p`-integral and its denominator divides a power of `p`, then `x` is an integer. -/
theorem IsPInt.den_eq_one_of_dvd_pow (hp : p.Prime) (hx : IsPInt p x) (h : x.den ∣ p ^ j) :
    x.den = 1 := by
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).1 h
  rcases i with _ | i
  · simpa using hi
  · exfalso
    apply hx
    rw [hi]
    exact dvd_pow_self p (Nat.succ_ne_zero i)

/-- Denominator of `a / n` divides `n`. -/
theorem den_intCast_div_natCast_dvd (a : ℤ) (n : ℕ) : ((a : ℚ) / (n : ℚ)).den ∣ n := by
  have : (a : ℚ) / (n : ℚ) = (a : ℚ) / ((n : ℤ) : ℚ) := by rw [Int.cast_natCast]
  rw [this, Rat.intCast_div_eq_divInt]
  exact_mod_cast Rat.den_dvd a n

/-! ### `ModP`: basic structure -/

theorem modP_iff : ModP p j x y ↔ IsPInt p ((x - y) / (p : ℚ) ^ j) := Iff.rfl

theorem ModP.refl (hp : p.Prime) (x : ℚ) : ModP p j x x := by
  unfold ModP
  rw [sub_self, zero_div]
  exact IsPInt.zero hp

theorem ModP.of_eq (hp : p.Prime) (h : x = y) : ModP p j x y := by
  subst h
  exact ModP.refl hp x

theorem ModP.symm (h : ModP p j x y) : ModP p j y x := by
  unfold ModP at *
  rw [← neg_sub, neg_div]
  exact h.neg

theorem ModP.trans (hp : p.Prime) (h1 : ModP p j x y) (h2 : ModP p j y z) : ModP p j x z := by
  unfold ModP at *
  have : (x - z) / (p : ℚ) ^ j = (x - y) / (p : ℚ) ^ j + (y - z) / (p : ℚ) ^ j := by ring
  rw [this]
  exact h1.add hp h2

theorem ModP.add (hp : p.Prime) (h1 : ModP p j x x') (h2 : ModP p j y y') :
    ModP p j (x + y) (x' + y') := by
  unfold ModP at *
  have : (x + y - (x' + y')) / (p : ℚ) ^ j
      = (x - x') / (p : ℚ) ^ j + (y - y') / (p : ℚ) ^ j := by ring
  rw [this]
  exact h1.add hp h2

theorem ModP.neg (h : ModP p j x x') : ModP p j (-x) (-x') := by
  unfold ModP at *
  have : (-x - -x') / (p : ℚ) ^ j = -((x - x') / (p : ℚ) ^ j) := by ring
  rw [this]
  exact h.neg

theorem ModP.sub (hp : p.Prime) (h1 : ModP p j x x') (h2 : ModP p j y y') :
    ModP p j (x - y) (x' - y') := by
  unfold ModP at *
  have : (x - y - (x' - y')) / (p : ℚ) ^ j
      = (x - x') / (p : ℚ) ^ j - (y - y') / (p : ℚ) ^ j := by ring
  rw [this]
  exact h1.sub hp h2

/-- Multiply a congruence by a `p`-integral constant on the left. -/
theorem ModP.mul_left (hp : p.Prime) (ht : IsPInt p t) (h : ModP p j x y) :
    ModP p j (t * x) (t * y) := by
  unfold ModP at *
  have : (t * x - t * y) / (p : ℚ) ^ j = t * ((x - y) / (p : ℚ) ^ j) := by ring
  rw [this]
  exact ht.mul hp h

/-- Multiply a congruence by a `p`-integral constant on the right. -/
theorem ModP.mul_right (hp : p.Prime) (ht : IsPInt p t) (h : ModP p j x y) :
    ModP p j (x * t) (y * t) := by
  unfold ModP at *
  have : (x * t - y * t) / (p : ℚ) ^ j = (x - y) / (p : ℚ) ^ j * t := by ring
  rw [this]
  exact h.mul hp ht

/-- Product of congruences. Side conditions: `x` and `y'` are `p`-integral
(then `x * y - x' * y' = x * (y - y') + (x - x') * y'`). -/
theorem ModP.mul (hp : p.Prime) (hx : IsPInt p x) (hy' : IsPInt p y')
    (h1 : ModP p j x x') (h2 : ModP p j y y') : ModP p j (x * y) (x' * y') := by
  unfold ModP at *
  have : (x * y - x' * y') / (p : ℚ) ^ j
      = x * ((y - y') / (p : ℚ) ^ j) + ((x - x') / (p : ℚ) ^ j) * y' := by ring
  rw [this]
  exact (hx.mul hp h2).add hp (h1.mul hp hy')

theorem ModP.pow (hp : p.Prime) (hx : IsPInt p x) (hx' : IsPInt p x')
    (h : ModP p j x x') (n : ℕ) : ModP p j (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using ModP.refl hp (1 : ℚ)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ModP.mul hp (hx.pow hp n) hx' ih h

theorem ModP.div_natCast (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) (h : ModP p j x y) :
    ModP p j (x / n) (y / n) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul_right hp (IsPInt.inv_natCast hn)

theorem ModP.div_intCast (hp : p.Prime) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (h : ModP p j x y) :
    ModP p j (x / n) (y / n) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul_right hp (IsPInt.inv_intCast hn)

theorem ModP.sum (hp : p.Prime) {ι : Type*} {s : Finset ι} {f g : ι → ℚ}
    (h : ∀ i ∈ s, ModP p j (f i) (g i)) :
    ModP p j (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using ModP.refl hp (0 : ℚ)
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ModP.add hp (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem ModP.prod (hp : p.Prime) {ι : Type*} {s : Finset ι} {f g : ι → ℚ}
    (hf : ∀ i ∈ s, IsPInt p (f i)) (hg : ∀ i ∈ s, IsPInt p (g i))
    (h : ∀ i ∈ s, ModP p j (f i) (g i)) :
    ModP p j (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using ModP.refl hp (1 : ℚ)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    refine ModP.mul hp (hf a (Finset.mem_cons_self a s)) ?_
      (h a (Finset.mem_cons_self a s)) ?_
    · exact IsPInt.prod hp fun i hi => hg i (Finset.mem_cons_of_mem hi)
    · exact ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
        (fun i hi => hg i (Finset.mem_cons_of_mem hi))
        (fun i hi => h i (Finset.mem_cons_of_mem hi))

/-! ### `ModP`: changing the modulus, and relation to `IsPInt` -/

theorem modP_zero_iff : ModP p 0 x y ↔ IsPInt p (x - y) := by
  unfold ModP
  rw [pow_zero, div_one]

theorem ModP.mono (hp : p.Prime) (hjk : k ≤ j) (h : ModP p j x y) : ModP p k x y := by
  unfold ModP at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : (x - y) / (p : ℚ) ^ k = (x - y) / (p : ℚ) ^ (k + d) * (p : ℚ) ^ d := by
    rw [pow_add]
    field_simp
  rw [this]
  exact h.mul hp ((IsPInt.natCast hp p).pow hp d)

/-- `p^j * t ≡ 0 (mod p^j)` for `p`-integral `t`. -/
theorem ModP.zero_of (hp : p.Prime) (ht : IsPInt p t) : ModP p j ((p : ℚ) ^ j * t) 0 := by
  unfold ModP
  have hp0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  rw [sub_zero, mul_div_cancel_left₀ _ hp0]
  exact ht

/-- `x ≡ y (mod p^j)` as soon as `x - y = p^j * t` with `t` `p`-integral. -/
theorem ModP.of_sub_eq (hp : p.Prime) (ht : IsPInt p t) (h : x - y = (p : ℚ) ^ j * t) :
    ModP p j x y := by
  unfold ModP
  have hp0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  rw [h, mul_div_cancel_left₀ _ hp0]
  exact ht

theorem ModP.of_eq_add (hp : p.Prime) (ht : IsPInt p t) (h : x = y + (p : ℚ) ^ j * t) :
    ModP p j x y :=
  ModP.of_sub_eq hp ht (by rw [h]; ring)

/-- Explicit form: `x ≡ y (mod p^j)` iff `x = y + p^j * t` with `t` `p`-integral. -/
theorem modP_iff_exists (hp : p.Prime) :
    ModP p j x y ↔ ∃ t : ℚ, IsPInt p t ∧ x = y + (p : ℚ) ^ j * t := by
  constructor
  · intro h
    refine ⟨(x - y) / (p : ℚ) ^ j, h, ?_⟩
    have hp0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    rw [mul_div_cancel₀ _ hp0]
    ring
  · rintro ⟨t, ht, h⟩
    exact ModP.of_eq_add hp ht h

/-- If `x ≡ y (mod p^j)` and `y` is `p`-integral, so is `x`. -/
theorem ModP.pint_of (hp : p.Prime) (h : ModP p j x y) (hy : IsPInt p y) : IsPInt p x := by
  unfold ModP at h
  have hp0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have : x = (x - y) / (p : ℚ) ^ j * (p : ℚ) ^ j + y := by
    rw [div_mul_cancel₀ _ hp0]
    ring
  rw [this]
  exact (h.mul hp ((IsPInt.natCast hp p).pow hp j)).add hp hy

/-- Symmetric form of `ModP.pint_of`. -/
theorem ModP.pint_of' (hp : p.Prime) (h : ModP p j x y) (hx : IsPInt p x) : IsPInt p y :=
  h.symm.pint_of hp hx

/-- Multiplying both sides by `p^k` raises the modulus by `k`. -/
theorem ModP.mul_pow_left (hp : p.Prime) (h : ModP p j x y) (k : ℕ) :
    ModP p (j + k) ((p : ℚ) ^ k * x) ((p : ℚ) ^ k * y) := by
  unfold ModP at *
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : ((p : ℚ) ^ k * x - (p : ℚ) ^ k * y) / (p : ℚ) ^ (j + k) = (x - y) / (p : ℚ) ^ j := by
    rw [pow_add]
    field_simp
  rw [this]
  exact h

/-! ### Link to integers -/

/-- For integers, `x ≡ y (mod p^j)` in `ℤ_(p)` is ordinary divisibility `p^j ∣ x - y`. -/
theorem modP_intCast_iff (hp : p.Prime) {x y : ℤ} :
    ModP p j (x : ℚ) (y : ℚ) ↔ (p : ℤ) ^ j ∣ x - y := by
  constructor
  · intro h
    unfold ModP at h
    set q : ℚ := ((x : ℚ) - (y : ℚ)) / (p : ℚ) ^ j with hq
    have hq' : q = (((x - y : ℤ)) : ℚ) / ((p ^ j : ℕ) : ℚ) := by
      rw [hq]
      push_cast
      ring
    have hden : q.den ∣ p ^ j := by
      rw [hq']
      exact den_intCast_div_natCast_dvd _ _
    have h1 : q.den = 1 := h.den_eq_one_of_dvd_pow hp hden
    have hqnum : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).1 h1
    have hp0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hxy : ((x : ℚ) - (y : ℚ)) = (q.num : ℚ) * (p : ℚ) ^ j := by
      rw [hqnum, hq, div_mul_cancel₀ _ hp0]
    refine ⟨q.num, ?_⟩
    have : ((x - y : ℤ) : ℚ) = (((p : ℤ) ^ j * q.num : ℤ) : ℚ) := by
      push_cast
      rw [hxy]
      ring
    exact_mod_cast this
  · rintro ⟨t, ht⟩
    unfold ModP
    have hp0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have : ((x : ℚ) - (y : ℚ)) / (p : ℚ) ^ j = (t : ℚ) := by
      rw [div_eq_iff hp0]
      have := congrArg (fun n : ℤ => (n : ℚ)) ht
      push_cast at this
      rw [this]
      ring
    rw [this]
    exact IsPInt.intCast hp t

theorem modP_natCast_iff (hp : p.Prime) {x y : ℕ} :
    ModP p j (x : ℚ) (y : ℚ) ↔ (p : ℤ) ^ j ∣ (x : ℤ) - (y : ℤ) := by
  rw [← modP_intCast_iff hp]
  simp only [Int.cast_natCast]

theorem ModP.intCast_of_dvd (hp : p.Prime) {x y : ℤ} (h : (p : ℤ) ^ j ∣ x - y) :
    ModP p j (x : ℚ) (y : ℚ) :=
  (modP_intCast_iff hp).2 h

theorem ModP.dvd_of_intCast (hp : p.Prime) {x y : ℤ} (h : ModP p j (x : ℚ) (y : ℚ)) :
    (p : ℤ) ^ j ∣ x - y :=
  (modP_intCast_iff hp).1 h

end PInt

#print axioms PInt.IsPInt.add
#print axioms PInt.IsPInt.mul
#print axioms PInt.IsPInt.pow
#print axioms PInt.IsPInt.sum
#print axioms PInt.IsPInt.prod
#print axioms PInt.IsPInt.inv_natCast
#print axioms PInt.IsPInt.inv_intCast
#print axioms PInt.IsPInt.div_natCast
#print axioms PInt.IsPInt.inv
#print axioms PInt.isPInt_iff
#print axioms PInt.ModP.refl
#print axioms PInt.ModP.symm
#print axioms PInt.ModP.trans
#print axioms PInt.ModP.add
#print axioms PInt.ModP.sub
#print axioms PInt.ModP.mul
#print axioms PInt.ModP.pow
#print axioms PInt.ModP.sum
#print axioms PInt.ModP.prod
#print axioms PInt.ModP.mono
#print axioms PInt.ModP.zero_of
#print axioms PInt.ModP.pint_of
#print axioms PInt.modP_iff_exists
#print axioms PInt.ModP.mul_pow_left
#print axioms PInt.modP_intCast_iff
#print axioms PInt.modP_natCast_iff
