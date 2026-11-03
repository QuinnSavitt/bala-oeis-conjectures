import NTLab.Apery

/-!
# A Lucas congruence for the Apéry numbers and `2 A(n) ≡ A(n-1) (mod 5)`

* `Apery.A_lucas`: for an odd prime `p` and `b < p`, `A (p a + b) ≡ A a * A b [ZMOD p]`.
* `Apery.two_A_modEq`: assuming the Apéry recurrence, `2 A n ≡ A (n - 1) [ZMOD 5]` for `n ≥ 1`.
-/

open Finset

namespace Apery

/-- Reindex a sum over `range (p * (a + 1))` as a double sum via `k = p * k' + k0`. -/
theorem sum_range_mul_succ (f : ℕ → ℤ) (p a : ℕ) :
    ∑ k ∈ range (p * (a + 1)), f k = ∑ k' ∈ range (a + 1), ∑ k0 ∈ range p, f (p * k' + k0) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ← ih, show p * (a + 1 + 1) = p * (a + 1) + p by ring, sum_range_add]

theorem mod_div_of_lt (p m r : ℕ) (hr : r < p) :
    (p * m + r) % p = r ∧ (p * m + r) / p = m := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Lucas for a single binomial with explicit base-`p` decomposition. -/
theorem choose_lucas_split (p : ℕ) [hp : Fact p.Prime] (a b k' k0 : ℕ) (hb : b < p)
    (hk0 : k0 < p) :
    ((p * a + b).choose (p * k' + k0) : ℤ) ≡ (b.choose k0 : ℤ) * (a.choose k' : ℤ) [ZMOD p] := by
  have h := @Choose.choose_modEq_choose_mod_mul_choose_div (p * a + b) (p * k' + k0) p hp
  obtain ⟨h1, h2⟩ := mod_div_of_lt p a b hb
  obtain ⟨h3, h4⟩ := mod_div_of_lt p k' k0 hk0
  rw [h1, h2, h3, h4] at h
  exact_mod_cast h

/-- Lucas for the binomial `C(n + k, k)` with `n = p a + b`, `k = p k' + k0`. -/
theorem choose_add_lucas_split (p : ℕ) [hp : Fact p.Prime] (a b k' k0 : ℕ) (hb : b < p)
    (hk0 : k0 < p) :
    ((p * a + b + (p * k' + k0)).choose (p * k' + k0) : ℤ) ≡
      ((b + k0).choose k0 : ℤ) * ((a + k').choose k' : ℤ) [ZMOD p] := by
  have h := @Choose.choose_modEq_choose_mod_mul_choose_div (p * a + b + (p * k' + k0))
    (p * k' + k0) p hp
  obtain ⟨h3, h4⟩ := mod_div_of_lt p k' k0 hk0
  rw [h3, h4] at h
  rcases Nat.lt_or_ge (b + k0) p with hlt | hge
  · obtain ⟨h1, h2⟩ := mod_div_of_lt p (a + k') (b + k0) hlt
    have e : p * (a + k') + (b + k0) = p * a + b + (p * k' + k0) := by ring
    rw [e] at h1 h2
    rw [h1, h2] at h
    exact_mod_cast h
  · obtain ⟨h1, h2⟩ := mod_div_of_lt p (a + k' + 1) (b + k0 - p) (by omega)
    have e : p * (a + k' + 1) + (b + k0 - p) = p * a + b + (p * k' + k0) := by
      have : p * (a + k' + 1) = p * a + p * k' + p := by ring
      omega
    rw [e] at h1 h2
    rw [h1, h2, Nat.choose_eq_zero_of_lt (show b + k0 - p < k0 by omega)] at h
    -- also `(b + k0).choose k0 ≡ 0`
    have h' := @Choose.choose_modEq_choose_mod_mul_choose_div (b + k0) k0 p hp
    obtain ⟨h5, h6⟩ := mod_div_of_lt p 1 (b + k0 - p) (by omega)
    rw [show p * 1 + (b + k0 - p) = b + k0 by omega] at h5 h6
    rw [h5, h6, Nat.mod_eq_of_lt hk0, Nat.div_eq_of_lt hk0,
      Nat.choose_eq_zero_of_lt (show b + k0 - p < k0 by omega)] at h'
    simp only [Nat.cast_zero, zero_mul] at h h'
    calc ((p * a + b + (p * k' + k0)).choose (p * k' + k0) : ℤ) ≡ 0 [ZMOD p] := h
      _ ≡ 0 * ((a + k').choose k' : ℤ) [ZMOD p] := by simp
      _ ≡ ((b + k0).choose k0 : ℤ) * ((a + k').choose k' : ℤ) [ZMOD p] :=
        (h'.symm).mul_right _

theorem F_lucas (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b k' k0 : ℕ) (hb : b < p)
    (hk0 : k0 < p) :
    F (p * a + b) (p * k' + k0) ≡ F b k0 * F a k' [ZMOD p] := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hsign : ((-1 : ℤ)) ^ (p * a + b + (p * k' + k0)) = (-1) ^ (b + k0) * (-1) ^ (a + k') := by
    rw [show p * a + b + (p * k' + k0) = p * (a + k') + (b + k0) by ring, pow_add, pow_mul,
      hodd.neg_one_pow, mul_comm]
  rw [← ZMod.intCast_eq_intCast_iff]
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (choose_lucas_split p a b k' k0 hb hk0)
  have h2 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (choose_add_lucas_split p a b k' k0 hb hk0)
  unfold F
  rw [hsign]
  push_cast at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- **Lucas congruence for Apéry numbers**: for an odd prime `p` and `b < p`,
`A (p a + b) ≡ A a * A b [ZMOD p]`. -/
theorem A_lucas (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b : ℕ) (hb : b < p) :
    A (p * a + b) ≡ A a * A b [ZMOD p] := by
  have hA : A (p * a + b) = ∑ k ∈ range (p * (a + 1)), F (p * a + b) k := by
    unfold A
    apply Finset.sum_subset
    · intro x hx
      simp only [mem_range] at hx ⊢
      nlinarith
    · intro x hx hx'
      simp only [mem_range, not_lt] at hx hx'
      simp [F, Nat.choose_eq_zero_of_lt (show p * a + b < x by omega)]
  have hAb : A b = ∑ k0 ∈ range p, F b k0 := by
    unfold A
    apply Finset.sum_subset
    · intro x hx
      simp only [mem_range] at hx ⊢
      omega
    · intro x hx hx'
      simp only [mem_range, not_lt] at hx hx'
      simp [F, Nat.choose_eq_zero_of_lt (show b < x by omega)]
  rw [← ZMod.intCast_eq_intCast_iff, hA, sum_range_mul_succ, hAb]
  unfold A
  push_cast
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k' _
  apply Finset.sum_congr rfl
  intro k0 hk0
  have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (F_lucas p hp2 a b k' k0 hb (mem_range.mp hk0))
  push_cast at this
  rw [this]
  ring

/-- `2 A n ≡ A (n - 1) (mod 5)` for `n ≥ 1`, assuming the Apéry recurrence. -/
theorem two_A_modEq
    (hrec : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) + 1) ^ 2 * A (n + 1) =
      (11 * (n : ℤ) ^ 2 + 11 * n + 3) * A n + (n : ℤ) ^ 2 * A (n - 1))
    (n : ℕ) (hn : 1 ≤ n) : 2 * A n ≡ A (n - 1) [ZMOD 5] := by
  have h5p : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · obtain rfl : n = 1 := by omega
    decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ihm : 2 * A m ≡ A (m - 1) [ZMOD 5] := ih m (by omega) (by omega)
    rw [Nat.add_sub_cancel]
    by_cases h5 : 5 ∣ m + 1
    · obtain ⟨t, ht⟩ := h5
      have ht1 : 1 ≤ t := by omega
      have h1 : A (m + 1) ≡ A t [ZMOD 5] := by
        have := A_lucas 5 (by norm_num) t 0 (by norm_num)
        rw [Nat.add_zero, ← ht] at this
        simpa [show A 0 = 1 by decide] using this
      have h2 : A m ≡ A (t - 1) [ZMOD 5] := by
        have := A_lucas 5 (by norm_num) (t - 1) 4 (by norm_num)
        rw [show 5 * (t - 1) + 4 = m by omega] at this
        have hA4 : A 4 ≡ 1 [ZMOD 5] := by rw [show A 4 = 1251 by decide]; decide
        exact this.trans ((Int.ModEq.refl _).mul hA4 |>.trans (by simp))
      have iht : 2 * A t ≡ A (t - 1) [ZMOD 5] := ih t (by omega) ht1
      unfold Int.ModEq at *
      omega
    · obtain ⟨r, hr5, hr⟩ : ∃ r : ℕ, r < 5 ∧ (m : ℤ) ≡ r [ZMOD 5] :=
        ⟨m % 5, Nat.mod_lt _ (by norm_num), by unfold Int.ModEq; omega⟩
      have hr0 : r ≠ 4 := by
        intro h
        subst h
        apply h5
        unfold Int.ModEq at hr
        omega
      have e1 : ((m : ℤ) + 1) ^ 2 * A (m + 1) ≡ ((r : ℤ) + 1) ^ 2 * A (m + 1) [ZMOD 5] :=
        ((hr.add_right 1).pow 2).mul_right _
      have e2 : (11 * (m : ℤ) ^ 2 + 11 * m + 3) * A m + (m : ℤ) ^ 2 * A (m - 1) ≡
          (11 * (r : ℤ) ^ 2 + 11 * r + 3) * A m + (r : ℤ) ^ 2 * A (m - 1) [ZMOD 5] :=
        (((((hr.pow 2).mul_left 11).add (hr.mul_left 11)).add_right 3).mul_right _).add
          ((hr.pow 2).mul_right _)
      have h2 := e1.symm.trans ((hrec m (by omega)).symm ▸ e2)
      interval_cases r
      all_goals
        push_cast at h2
        norm_num at h2
        unfold Int.ModEq at *
        omega

end Apery
