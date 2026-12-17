import NTLab.PInt

/-!
# Expansion of the Apéry-type product modulo `p^2`

For a prime `p` put `N := p * (p - 1)` and `x_j := 1 / (j * (j - 1))`.  The right-hand side
of `Apery3.U_expand` at `n = p` involves

  `Σ := ∑_{k=1}^{p-1} k^(w-2) * (∏_{j=2}^{k} (1 - N * x_j))^2`.

We show, working in `ℤ_(p)` via `PInt.ModP`:

* `x_pint` : each `x_j` (`2 ≤ j ≤ p - 1`) is `p`-integral;
* `prod_sq_modP2` : `(∏_{j=2}^{k} (1 - N x_j))^2 ≡ 1 - 2 N (1 - 1/k)  (mod p^2)`;
* `Sigma_modP2` : `Σ ≡ S(w-2) + 2 p S(w-2) - 2 p S(w-3)  (mod p^2)`, where
  `S a = ∑_{k=1}^{p-1} k^a`;
* `S_eq_range` : `S a = ∑_{k < p} k^a` for `a ≥ 1` (ready for Faulhaber / `sum_range_pow`).
-/

namespace T1Expand

open PInt

variable {p : ℕ}

/-- Power sum `S p a = ∑_{k=1}^{p-1} k^a` in `ℚ`. -/
def S (p a : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ a

/-! ### Integrality helpers -/

theorem not_dvd_of_le (hp : p.Prime) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ p - 1) : ¬ p ∣ k := by
  intro h
  have h1 := Nat.le_of_dvd (by omega) h
  have h2 := hp.two_le
  omega

theorem N_pint (hp : p.Prime) : IsPInt p ((p : ℚ) * ((p : ℚ) - 1)) :=
  (IsPInt.natCast hp p).mul hp ((IsPInt.natCast hp p).sub hp (IsPInt.one hp))

theorem two_pint (hp : p.Prime) : IsPInt p (2 : ℚ) := by
  simpa using IsPInt.natCast hp 2

theorem four_pint (hp : p.Prime) : IsPInt p (4 : ℚ) := by
  simpa using IsPInt.natCast hp 4

/-- (1) `x_j = 1 / (j (j - 1))` is `p`-integral for `2 ≤ j ≤ p - 1`. -/
theorem x_pint (hp : p.Prime) (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ p - 1) :
    IsPInt p (1 / ((j : ℚ) * ((j : ℚ) - 1))) := by
  have hj1 : ((j : ℚ) - 1) = ((j - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hj1, ← Nat.cast_mul]
  apply IsPInt.one_div_natCast
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact not_dvd_of_le hp (by omega) hj h
  · exact not_dvd_of_le hp (by omega) (by omega) h

theorem factor_pint (hp : p.Prime) (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ p - 1) :
    IsPInt p (1 - (p : ℚ) * ((p : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) - 1))) := by
  rw [div_eq_mul_one_div]
  exact (IsPInt.one hp).sub hp ((N_pint hp).mul hp (x_pint hp j h2 hj))

/-! ### Telescoping sum -/

theorem sum_x (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 2 k, 1 / ((j : ℚ) * ((j : ℚ) - 1)) = 1 - 1 / (k : ℚ) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega), ih hn]
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      have h : ((n : ℚ) + 1 - 1) = n := add_sub_cancel_right _ _
      rw [h]
      field_simp
      ring

/-! ### The product squared modulo `p^2` -/

/-- One inductive step: multiply `P^2 ≡ 1 - 2 N S` by `(1 - N / d)^2`. -/
theorem step (hp : p.Prime) {P S d : ℚ} (hP : IsPInt p P) (hS : IsPInt p S)
    (hx : IsPInt p (1 / d))
    (ih : ModP p 2 (P ^ 2) (1 - 2 * ((p : ℚ) * ((p : ℚ) - 1)) * S)) :
    ModP p 2 ((P * (1 - (p : ℚ) * ((p : ℚ) - 1) / d)) ^ 2)
      (1 - 2 * ((p : ℚ) * ((p : ℚ) - 1)) * (S + 1 / d)) := by
  have hN := N_pint hp
  have hf : IsPInt p (1 - (p : ℚ) * ((p : ℚ) - 1) / d) := by
    rw [div_eq_mul_one_div]
    exact (IsPInt.one hp).sub hp (hN.mul hp hx)
  rw [mul_pow]
  have h1 := ModP.mul hp (hP.pow hp 2) (hf.pow hp 2) ih
    (ModP.refl hp ((1 - (p : ℚ) * ((p : ℚ) - 1) / d) ^ 2))
  refine ModP.trans hp h1 (ModP.of_eq_add hp
    (t := ((p : ℚ) - 1) ^ 2 * ((1 / d) ^ 2 + 4 * S * (1 / d)
      - 2 * ((p : ℚ) * ((p : ℚ) - 1)) * S * (1 / d) ^ 2)) ?_ ?_)
  · exact (((IsPInt.natCast hp p).sub hp (IsPInt.one hp)).pow hp 2).mul hp
      (((hx.pow hp 2).add hp (((four_pint hp).mul hp hS).mul hp hx)).sub hp
        ((((two_pint hp).mul hp hN).mul hp hS).mul hp (hx.pow hp 2)))
  · ring

theorem prod_sq_modP2_sum (hp : p.Prime) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    ModP p 2
      ((∏ j ∈ Finset.Icc 2 k, (1 - (p : ℚ) * ((p : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) - 1)))) ^ 2)
      (1 - 2 * ((p : ℚ) * ((p : ℚ) - 1))
        * ∑ j ∈ Finset.Icc 2 k, 1 / ((j : ℚ) * ((j : ℚ) - 1))) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.prod_empty, Finset.sum_empty, one_pow,
        mul_zero, sub_zero]
      exact ModP.refl hp 1
    · rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hPi : IsPInt p
          (∏ j ∈ Finset.Icc 2 n, (1 - (p : ℚ) * ((p : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) - 1)))) :=
        IsPInt.prod hp fun j hj => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
          exact factor_pint hp j h1 (by omega)
      have hSi : IsPInt p (∑ j ∈ Finset.Icc 2 n, 1 / ((j : ℚ) * ((j : ℚ) - 1))) :=
        IsPInt.sum hp fun j hj => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
          exact x_pint hp j h1 (by omega)
      exact step hp hPi hSi (x_pint hp (n + 1) (by omega) (by omega)) (ih hn (by omega))

/-- (2) `(∏_{j=2}^{k} (1 - N x_j))^2 ≡ 1 - 2 N (1 - 1/k)  (mod p^2)` for `1 ≤ k ≤ p - 1`. -/
theorem prod_sq_modP2 (hp : p.Prime) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    ModP p 2
      ((∏ j ∈ Finset.Icc 2 k, (1 - (p : ℚ) * ((p : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) - 1)))) ^ 2)
      (1 - 2 * ((p : ℚ) * ((p : ℚ) - 1)) * (1 - 1 / (k : ℚ))) := by
  have h := prod_sq_modP2_sum hp k hk1 hk
  rwa [sum_x k hk1] at h

/-! ### The full sum modulo `p^2` -/

/-- (3) `∑_{k=1}^{p-1} k^(w-2) (∏_{j=2}^{k} (1 - N x_j))^2 ≡ S(w-2) + 2p S(w-2) - 2p S(w-3)`
modulo `p^2`, for `w ≥ 3`. -/
theorem Sigma_modP2 (hp : p.Prime) (w : ℕ) (hw : 3 ≤ w) :
    ModP p 2
      (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) ^ (w - 2)
        * (∏ j ∈ Finset.Icc 2 k, (1 - (p : ℚ) * ((p : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) - 1)))) ^ 2)
      (S p (w - 2) + 2 * p * S p (w - 2) - 2 * p * S p (w - 3)) := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m, w - 2 = m + 1 ∧ w - 3 = m := ⟨w - 3, by omega, rfl⟩
  rw [hm1, hm2]
  have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
      ModP p 2 ((k : ℚ) ^ (m + 1)
          * (∏ j ∈ Finset.Icc 2 k,
              (1 - (p : ℚ) * ((p : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) - 1)))) ^ 2)
        ((k : ℚ) ^ (m + 1) + 2 * p * (k : ℚ) ^ (m + 1) - 2 * p * (k : ℚ) ^ m) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have h1 := ModP.mul_left hp ((IsPInt.natCast hp k).pow hp (m + 1))
      (prod_sq_modP2 hp k hk1 hk2)
    refine ModP.trans hp h1 (ModP.of_eq_add hp
      (t := 2 * (k : ℚ) ^ m - 2 * (k : ℚ) ^ (m + 1)) ?_ ?_)
    · exact ((two_pint hp).mul hp ((IsPInt.natCast hp k).pow hp m)).sub hp
        ((two_pint hp).mul hp ((IsPInt.natCast hp k).pow hp (m + 1)))
    · have hdiv : (k : ℚ) ^ (m + 1) * (1 / (k : ℚ)) = (k : ℚ) ^ m := by
        rw [pow_succ, mul_assoc, mul_one_div_cancel hk0, mul_one]
      linear_combination (2 * ((p : ℚ) * ((p : ℚ) - 1))) * hdiv
  have hsum := ModP.sum hp hterm
  have heq : ∑ k ∈ Finset.Icc 1 (p - 1),
      ((k : ℚ) ^ (m + 1) + 2 * p * (k : ℚ) ^ (m + 1) - 2 * p * (k : ℚ) ^ m)
      = S p (m + 1) + 2 * p * S p (m + 1) - 2 * p * S p m := by
    simp only [S, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq] at hsum
  exact hsum

/-- `S p a = ∑_{k < p} k^a` for `a ≥ 1` (the `k = 0` term vanishes). -/
theorem S_eq_range (p a : ℕ) (ha : 1 ≤ a) : S p a = ∑ k ∈ Finset.range p, (k : ℚ) ^ a := by
  unfold S
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp0]
    have h0 : ((0 : ℕ) : ℚ) ^ a = 0 := by
      rw [Nat.cast_zero]
      exact zero_pow (by omega)
    rw [h0, zero_add]
    congr 1

end T1Expand

#print axioms T1Expand.x_pint
#print axioms T1Expand.prod_sq_modP2
#print axioms T1Expand.Sigma_modP2
#print axioms T1Expand.S_eq_range
