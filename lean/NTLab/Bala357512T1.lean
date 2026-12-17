import NTLab.PInt
import NTLab.Apery3Expand
import NTLab.T1Expand
import NTLab.FaulhaberModP

/-!
# Theorem T1: `U w (p-1) / p^3 ≡ ((w-6)/2) p B_{w-3} (mod p)`

For a prime `p ≥ 5` and odd `w ≥ 5`, with `U` the Apéry moment of `Apery3`,

* `T1`      : `U w (p-1) / p^3 ≡ ((w-6)/2) · p · B_{w-3}  (mod p)` in `ℤ_(p)`;
* `T1_dvd3` : `p^3 ∣ U w (p-1)`;
* `T1_cor`  : `p^4 ∣ U w (p-1) ↔ (p-1) ∤ (w-3) ∨ p ∣ (w-6)`
  (the last divisibility is stated in `ℤ`, as `(p : ℤ) ∣ (w : ℤ) - 6`).

The proof combines `Apery3.U_expand` (`n = p`), `T1Expand.Sigma_modP2` and
`FaulhaberModP.faulhaber_modP2`.
-/

open PInt Apery3 T1Expand FaulhaberModP

namespace Bala357512T1

variable {p : ℕ}

/-- The sum `Σ = ∑_{k=1}^{p-1} k^(w-2) (∏_{j=2}^k (1 - N/(j(j-1))))^2` with `N = p(p-1)`. -/
noncomputable def Sig (p w : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ (w - 2)
    * (∏ j ∈ Finset.Icc 2 k, (1 - (p : ℚ) * ((p : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) - 1)))) ^ 2

/-! ### Small `p`-integrality helpers -/

theorem six_pint (hp : p.Prime) : IsPInt p (6 : ℚ) := by
  simpa using IsPInt.natCast hp 6

theorem half_pint (hp : p.Prime) (hp2 : p ≠ 2) : IsPInt p (1 / 2 : ℚ) := by
  have := IsPInt.one_div_natCast (p := p) (n := 2) (not_dvd_two hp hp2)
  simpa using this

theorem div_two_pint (hp : p.Prime) (hp2 : p ≠ 2) {x : ℚ} (hx : IsPInt p x) :
    IsPInt p (x / 2) := by
  rw [div_eq_mul_one_div]
  exact hx.mul hp (half_pint hp hp2)

/-- The right-hand side of `T1` is `p`-integral. -/
theorem rhs_pint (hp : p.Prime) (hp2 : p ≠ 2) (w : ℕ) :
    IsPInt p (((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)) := by
  rw [mul_assoc]
  exact (div_two_pint hp hp2 ((IsPInt.natCast hp w).sub hp (six_pint hp))).mul hp
    (pB_pint hp hp2 _)

/-! ### Power sums via Faulhaber -/

/-- `S(w-2) ≡ ((w-2)/2) p^2 B_{w-3} (mod p^2)` for odd `w ≥ 5` (uses `B_{w-2} = 0`). -/
theorem S_sub2_modP2 (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    ModP p 2 (S p (w - 2)) (((w : ℚ) - 2) / 2 * (p : ℚ) ^ 2 * bernoulli (w - 3)) := by
  rw [S_eq_range p (w - 2) (by omega)]
  have h := faulhaber_modP2 hp hp5 (w - 2) (by omega)
  have hodd' : Odd (w - 2) := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j - 1, by omega⟩
  rw [bernoulli_eq_zero_of_odd hodd' (by omega), mul_zero, zero_add,
    show w - 2 - 1 = w - 3 by omega] at h
  have hc : ((w - 2 : ℕ) : ℚ) = (w : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hc] at h
  exact h

/-- `2 p S(w-2) ≡ 0 (mod p^2)`. -/
theorem two_p_S_sub2 (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    ModP p 2 (2 * (p : ℚ) * S p (w - 2)) 0 := by
  obtain ⟨t, ht, hS⟩ := (modP_iff_exists hp).1 (S_sub2_modP2 hp hp5 w hw hodd)
  have hw2 : IsPInt p ((w : ℚ) - 2) := (IsPInt.natCast hp w).sub hp (two_pint hp)
  have key : 2 * (p : ℚ) * S p (w - 2)
      = (p : ℚ) ^ 2 * (((w : ℚ) - 2) * ((p : ℚ) * bernoulli (w - 3)) + 2 * (p : ℚ) * t) := by
    rw [hS]
    ring
  rw [key]
  exact ModP.zero_of hp ((hw2.mul hp (pB_pint hp (by omega) _)).add hp
    (((two_pint hp).mul hp (IsPInt.natCast hp p)).mul hp ht))

/-- `S(w-3) ≡ p B_{w-3} (mod p)`. -/
theorem S_sub3_modP1 (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) :
    ModP p 1 (S p (w - 3)) ((p : ℚ) * bernoulli (w - 3)) := by
  rw [S_eq_range p (w - 3) (by omega)]
  have h := (faulhaber_modP2 hp hp5 (w - 3) (by omega)).mono hp (by norm_num : 1 ≤ 2)
  refine ModP.trans hp h ?_
  refine ModP.of_eq_add hp
    (t := ((w - 3 : ℕ) : ℚ) / 2 * ((p : ℚ) * bernoulli (w - 3 - 1))) ?_ ?_
  · exact (div_two_pint hp (by omega) (IsPInt.natCast hp _)).mul hp (pB_pint hp (by omega) _)
  · ring

/-- `2 p S(w-3) ≡ 2 p^2 B_{w-3} (mod p^2)`. -/
theorem two_p_S_sub3 (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) :
    ModP p 2 (2 * (p : ℚ) * S p (w - 3)) (2 * ((p : ℚ) ^ 2 * bernoulli (w - 3))) := by
  have h : ModP p (1 + 1) ((p : ℚ) ^ 1 * S p (w - 3))
      ((p : ℚ) ^ 1 * ((p : ℚ) * bernoulli (w - 3))) :=
    (S_sub3_modP1 hp hp5 w hw).mul_pow_left hp 1
  have h2 := h.mul_left hp (two_pint hp)
  refine ModP.trans hp (ModP.of_eq hp ?_) (ModP.trans hp h2 (ModP.of_eq hp ?_))
  · ring
  · ring

/-! ### `Σ` modulo `p^2`, and `Σ / p` modulo `p` -/

/-- `Σ ≡ ((w-6)/2) p^2 B_{w-3} (mod p^2)`. -/
theorem Sig_modP2 (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    ModP p 2 (Sig p w) (((w : ℚ) - 6) / 2 * (p : ℚ) ^ 2 * bernoulli (w - 3)) := by
  unfold Sig
  have h1 := Sigma_modP2 hp w (by omega)
  have h2 := ((S_sub2_modP2 hp hp5 w hw hodd).add hp (two_p_S_sub2 hp hp5 w hw hodd)).sub hp
    (two_p_S_sub3 hp hp5 w hw)
  refine ModP.trans hp h1 (ModP.trans hp h2 (ModP.of_eq hp ?_))
  ring

/-- `Σ / p ≡ ((w-6)/2) p B_{w-3} (mod p)`. -/
theorem Sig_div_p_modP1 (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    ModP p 1 (Sig p w / p) (((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)) := by
  have h := Sig_modP2 hp hp5 w hw hodd
  unfold PInt.ModP at h ⊢
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : (Sig p w / p - ((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)) / (p : ℚ) ^ 1
      = (Sig p w - ((w : ℚ) - 6) / 2 * (p : ℚ) ^ 2 * bernoulli (w - 3)) / (p : ℚ) ^ 2 := by
    field_simp
  rw [key]
  exact h

/-- `U w (p-1) / p^3 = (p-1)^2 · (Σ / p)`. -/
theorem U_div_p3 (hp : p.Prime) (w : ℕ) (hw : 2 ≤ w) :
    (U w (p - 1) : ℚ) / (p : ℚ) ^ 3 = ((p : ℚ) - 1) ^ 2 * (Sig p w / p) := by
  rw [U_expand p w hp.one_lt.le hw]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : ∀ x : ℚ, ((p : ℚ) * ((p : ℚ) - 1)) ^ 2 * x / (p : ℚ) ^ 3
      = ((p : ℚ) - 1) ^ 2 * (x / p) := by
    intro x
    field_simp
  exact key _

/-! ### Theorem T1 -/

/-- **Theorem T1.** For `p ≥ 5` prime and odd `w ≥ 5`,
`U w (p-1) / p^3 ≡ ((w-6)/2) · p · B_{w-3}  (mod p)` in `ℤ_(p)`. -/
theorem T1 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    ModP p 1 ((U w (p - 1) : ℚ) / (p : ℚ) ^ 3)
             (((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)) := by
  rw [U_div_p3 hp w (by omega)]
  have hsq : ModP p 1 (((p : ℚ) - 1) ^ 2) 1 :=
    ModP.of_eq_add hp (t := (p : ℚ) - 2) ((IsPInt.natCast hp p).sub hp (two_pint hp)) (by ring)
  have h := ModP.mul hp (((IsPInt.natCast hp p).sub hp (IsPInt.one hp)).pow hp 2)
    (rhs_pint hp (by omega) w) hsq (Sig_div_p_modP1 hp hp5 w hw hodd)
  rw [one_mul] at h
  exact h

/-- `U w (p-1) / p^3` is `p`-integral. -/
theorem T1_pint (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    IsPInt p ((U w (p - 1) : ℚ) / (p : ℚ) ^ 3) :=
  (T1 p hp hp5 w hw hodd).pint_of hp (rhs_pint hp (by omega) w)

/-- `U w (p-1) = p^3 · m` for an integer `m`. -/
theorem T1_exists (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    ∃ m : ℤ, U w (p - 1) = (p : ℤ) ^ 3 * m := by
  have hpi := T1_pint p hp hp5 w hw hodd
  have hp0 : (p : ℚ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  set q : ℚ := (U w (p - 1) : ℚ) / (p : ℚ) ^ 3 with hq
  have hden : q.den ∣ p ^ 3 := by
    have : q = ((U w (p - 1) : ℤ) : ℚ) / ((p ^ 3 : ℕ) : ℚ) := by
      rw [hq, Nat.cast_pow]
    rw [this]
    exact den_intCast_div_natCast_dvd _ _
  have h1 : q.den = 1 := hpi.den_eq_one_of_dvd_pow hp hden
  have hqnum : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).1 h1
  refine ⟨q.num, ?_⟩
  have : (U w (p - 1) : ℚ) = (((p : ℤ) ^ 3 * q.num : ℤ) : ℚ) := by
    push_cast
    rw [hqnum, hq, mul_div_cancel₀ _ hp0]
  exact_mod_cast this

/-- `p^3 ∣ U w (p-1)`. -/
theorem T1_dvd3 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    (p : ℤ) ^ 3 ∣ U w (p - 1) := by
  obtain ⟨m, hm⟩ := T1_exists p hp hp5 w hw hodd
  exact ⟨m, hm⟩

/-! ### Corollary: exact criterion for `p^4 ∣ U` -/

/-- **Corollary.** `p^4 ∣ U w (p-1) ↔ (p-1) ∤ (w-3) ∨ p ∣ (w-6)`, the last divisibility
in `ℤ`. -/
theorem T1_cor (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    (p : ℤ) ^ 4 ∣ U w (p - 1) ↔ (¬ (p - 1) ∣ (w - 3)) ∨ (p : ℤ) ∣ ((w : ℤ) - 6) := by
  obtain ⟨m, hm⟩ := T1_exists p hp hp5 w hw hodd
  have hp0 : (p : ℚ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq : (U w (p - 1) : ℚ) / (p : ℚ) ^ 3 = (m : ℚ) := by
    rw [hm]
    push_cast
    exact mul_div_cancel_left₀ _ hp0
  -- `p^4 ∣ U ↔ p ∣ m`
  have h1 : (p : ℤ) ^ 4 ∣ U w (p - 1) ↔ (p : ℤ) ∣ m := by
    rw [hm, pow_succ]
    exact mul_dvd_mul_iff_left (pow_ne_zero 3 hpz)
  -- `p ∣ m ↔ m ≡ 0 (mod p)`
  have h2 : (p : ℤ) ∣ m ↔ ModP p 1 (m : ℚ) 0 := by
    rw [show (0 : ℚ) = ((0 : ℤ) : ℚ) by simp, modP_intCast_iff hp, pow_one, sub_zero]
  -- `m ≡ R (mod p)` where `R = ((w-6)/2) p B_{w-3}`
  have hT : ModP p 1 (m : ℚ) (((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)) := by
    have := T1 p hp hp5 w hw hodd
    rwa [hq] at this
  have h3 : ModP p 1 (m : ℚ) 0
      ↔ ModP p 1 (((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)) 0 :=
    ⟨fun h => ModP.trans hp hT.symm h, fun h => ModP.trans hp hT h⟩
  rw [h1, h2, h3]
  have hc : IsPInt p (((w : ℚ) - 6) / 2) :=
    div_two_pint hp (by omega) ((IsPInt.natCast hp w).sub hp (six_pint hp))
  by_cases hd : (p - 1) ∣ (w - 3)
  · -- `(p-1) ∣ (w-3)`: `p B_{w-3} ≡ -1`, so `R ≡ -(w-6)/2`, and that is `≡ 0` iff `p ∣ w-6`.
    obtain ⟨k, hk⟩ : ∃ k, w - 3 = 2 * k := by
      obtain ⟨j, hj⟩ := hodd
      exact ⟨j - 1, by omega⟩
    have hk0 : 0 < k := by omega
    have hB : ModP p 1 ((p : ℚ) * bernoulli (w - 3)) (-1) := by
      rw [hk]
      exact pB_modP_neg_one hp (by omega) k hk0 (by rw [hk] at hd; exact hd)
    have hR : ModP p 1 (((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3))
        (((w : ℚ) - 6) / 2 * (-1)) := by
      rw [mul_assoc]
      exact hB.mul_left hp hc
    have hiff : ModP p 1 (((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)) 0
        ↔ ModP p 1 (((w : ℚ) - 6) / 2 * (-1)) 0 :=
      ⟨fun h => ModP.trans hp hR.symm h, fun h => ModP.trans hp hR h⟩
    rw [hiff]
    have key : ModP p 1 (((w : ℚ) - 6) / 2 * (-1)) 0
        ↔ ModP p 1 (((w : ℤ) - 6 : ℤ) : ℚ) ((0 : ℤ) : ℚ) := by
      constructor
      · intro h
        have h' := h.mul_right hp (two_pint hp).neg
        refine ModP.trans hp (ModP.of_eq hp ?_) (ModP.trans hp h' (ModP.of_eq hp ?_))
        · push_cast
          ring
        · simp
      · intro h
        have h' := h.mul_right hp (isPInt_neg_half hp (by omega))
        refine ModP.trans hp (ModP.of_eq hp ?_) (ModP.trans hp h' (ModP.of_eq hp ?_))
        · push_cast
          ring
        · simp
    rw [key, modP_intCast_iff hp, pow_one, sub_zero]
    constructor
    · intro h
      exact Or.inr h
    · rintro (h | h)
      · exact absurd hd h
      · exact h
  · -- `(p-1) ∤ (w-3)`: `B_{w-3}` is `p`-integral, so `R ≡ 0 (mod p)`.
    have hR0 : ModP p 1 (((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)) 0 := by
      have : ((w : ℚ) - 6) / 2 * (p : ℚ) * bernoulli (w - 3)
          = (p : ℚ) ^ 1 * (((w : ℚ) - 6) / 2 * bernoulli (w - 3)) := by ring
      rw [this]
      exact ModP.zero_of hp (hc.mul hp (bernoulli_pint_of_not_dvd hp (by omega) _ hd))
    exact ⟨fun _ => Or.inl hd, fun _ => hR0⟩

#print axioms T1
#print axioms T1_dvd3
#print axioms T1_cor

end Bala357512T1
