import NTLab.Bala357512Core
import NTLab.PowSumDvd

/-!
# Bala's conjecture (OEIS A357512) for all odd weights, with exact exceptional sets

With `G M k = C(M,k)^2 C(M+k,k)^2` and `U w M = ∑_{k ≤ M} k^w G M k` (module `Apery3`), we assemble
the core engine (`Bala357512Core`) and the power-sum divisibilities (`PowSumDvd`) into:

* `nonexc_fourth`, `exc_fourth`, `two_fourth`: the `p`-local fourth-power statements for odd `w ≥ 5`;
* `pow_dvd_of_local`: local-to-global;
* `bala_exact`, `bala_exact_mirror`: for `m ≥ 2` and odd `n` not divisible by any prime `p` with
  `(p - 1) ∣ (2 m - 2)`, `n^4 ∣ U (2m+1) (n-1)` (and `M^4 ∣ U (2m+1) M`);
* `sharp_fourth`: `(M+1)^4` and `M^4` divide `C w * U w M` for every odd `w ≥ 5`, where
  `C w = 2 ∏ {p prime : (p-1) ∣ (w-3)}`;
* `cube_odd`: `(M+1)^3`, `M^3` divide `2 U w M` for odd `w ≥ 3`;
* `cube_all`, `cube_even`: `(M+1)^3`, `M^3` divide `C' w * U w M`,
  `C' w = ∏ {p prime : (p-1) ∣ (w-2)}`;
* `bala_a357512'`: the original conjecture (`w = 5`, `n ≡ ±1 mod 6`) as a corollary.
-/

open Apery3 Finset

namespace Bala357512Sharp

open Bala357512Core PowSumDvd

/-! ### (1) `p`-local fourth powers -/

/-- Odd primes `p` with `(p - 1) ∤ (w - 3)`: no loss. -/
theorem nonexc_fourth (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w)
    (hpw : ¬ (p - 1) ∣ (w - 3)) (M a : ℕ) :
    (p ^ a ∣ M + 1 → (p : ℤ) ^ (4 * a) ∣ U w M) ∧ (p ^ a ∣ M → (p : ℤ) ^ (4 * a) ∣ U w M) := by
  obtain ⟨e, rfl⟩ : ∃ e, w = e + 3 := ⟨w - 3, by omega⟩
  have he : Even e := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨t - 1, by omega⟩
  have he2 : 2 ≤ e := by omega
  rw [Nat.add_sub_cancel] at hpw
  have h := local_fourth p hp 1 e M
    (fun k b hk => by
      rw [Nat.cast_one, one_mul]
      exact sigma_odd_nonexc p hp hp2 e he he2 hpw k b hk)
    (fun k b hk => by
      rw [Nat.cast_one, one_mul]
      exact sigma_even_nonexc p hp e (by omega) hpw k b hk) a
  simpa only [Nat.cast_one, one_mul] using h

/-- All odd primes: lose at most one factor `p`. -/
theorem exc_fourth (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w)
    (M a : ℕ) :
    (p ^ a ∣ M + 1 → (p : ℤ) ^ (4 * a) ∣ (p : ℤ) * U w M) ∧
    (p ^ a ∣ M → (p : ℤ) ^ (4 * a) ∣ (p : ℤ) * U w M) := by
  obtain ⟨e, rfl⟩ : ∃ e, w = e + 3 := ⟨w - 3, by omega⟩
  have he : Even e := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨t - 1, by omega⟩
  have he2 : 2 ≤ e := by omega
  exact local_fourth p hp p e M
    (fun k b hk => sigma_odd_exc p hp hp2 e he he2 k b hk)
    (fun k b hk => sigma_even_exc p hp e (by omega) k b hk) a

/-- The prime 2: lose at most a factor 4. -/
theorem two_fourth (w : ℕ) (hw : 5 ≤ w) (hodd : Odd w) (M a : ℕ) :
    (2 ^ a ∣ M + 1 → (2 : ℤ) ^ (4 * a) ∣ 4 * U w M) ∧
    (2 ^ a ∣ M → (2 : ℤ) ^ (4 * a) ∣ 4 * U w M) := by
  obtain ⟨e, rfl⟩ : ∃ e, w = e + 3 := ⟨w - 3, by omega⟩
  have he : Even e := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨t - 1, by omega⟩
  have he2 : 2 ≤ e := by omega
  have h := local_fourth 2 Nat.prime_two 4 e M
    (fun k b hk => by
      have h1 := sigma_odd_two e he he2 k b hk
      simpa only [Nat.cast_ofNat] using h1)
    (fun k b hk => by
      have h1 := sigma_even_exc 2 Nat.prime_two e (by omega) k b hk
      simp only [Nat.cast_ofNat] at h1 ⊢
      have e4 : (4 : ℤ) * ∑ i ∈ range (k + 1), (i : ℤ) ^ e
          = 2 * (2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ e) := by ring
      rw [e4]
      exact h1.mul_left 2) a
  simpa only [Nat.cast_ofNat] using h

/-! ### (2) Local-to-global -/

/-- If `p^(r a) ∣ X` whenever `p^a ∣ n` (`p` prime), then `n^r ∣ X`. -/
lemma pow_dvd_of_local (r : ℕ) (n : ℕ) (X : ℤ)
    (h : ∀ p : ℕ, p.Prime → ∀ a : ℕ, p ^ a ∣ n → (p : ℤ) ^ (r * a) ∣ X) : (n : ℤ) ^ r ∣ X := by
  revert h
  refine Nat.recOnPosPrimePosCoprime (motive := fun n =>
    (∀ p : ℕ, p.Prime → ∀ a : ℕ, p ^ a ∣ n → (p : ℤ) ^ (r * a) ∣ X) → (n : ℤ) ^ r ∣ X)
    ?_ ?_ ?_ ?_ n
  · intro p k hp _ h
    have h1 := h p hp k dvd_rfl
    rw [Nat.cast_pow, ← pow_mul, mul_comm]
    exact h1
  · intro h
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hX : X = 0 := by
        apply eq_zero_of_forall_pow_dvd 2 (by norm_num) X
        intro b
        exact (pow_dvd_pow _ (Nat.le_mul_of_pos_left b hr)).trans
          (h 2 Nat.prime_two b (dvd_zero _))
      rw [hX]
      exact dvd_zero _
  · intro _
    simp
  · intro a b _ _ hab iha ihb h
    rw [Nat.cast_mul, mul_pow]
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hab).pow
      (iha fun p hp c hc => h p hp c (hc.mul_right b))
      (ihb fun p hp c hc => h p hp c (hc.mul_left a))

lemma pow_four_dvd_of_local (n : ℕ) (X : ℤ)
    (h : ∀ p : ℕ, p.Prime → ∀ a : ℕ, p ^ a ∣ n → (p : ℤ) ^ (4 * a) ∣ X) : (n : ℤ) ^ 4 ∣ X :=
  pow_dvd_of_local 4 n X h

lemma pow_three_dvd_of_local (n : ℕ) (X : ℤ)
    (h : ∀ p : ℕ, p.Prime → ∀ a : ℕ, p ^ a ∣ n → (p : ℤ) ^ (3 * a) ∣ X) : (n : ℤ) ^ 3 ∣ X :=
  pow_dvd_of_local 3 n X h

/-! ### (3) Bala's conjecture with the exact exceptional sets -/

/-- Bala's conjecture (OEIS A357512, comments) for every m ≥ 2, with the explicit finite set
P(m) = {p odd prime : (p - 1) ∣ (2m - 2)}: n^4 ∣ u_{2m+1}(n-1) for every odd n not divisible by a
prime of P(m). -/
theorem bala_exact (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hodd : Odd n)
    (hn : ∀ p : ℕ, p.Prime → (p - 1) ∣ (2 * m - 2) → ¬ p ∣ n) :
    (n : ℤ) ^ 4 ∣ U (2 * m + 1) (n - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply pow_four_dvd_of_local
  intro p hp a hpa
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have hpn : p ∣ M + 1 := (dvd_pow_self p ha.ne').trans hpa
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpn)
  have hpw : ¬ (p - 1) ∣ (2 * m + 1 - 3) := by
    intro hd
    rw [show 2 * m + 1 - 3 = 2 * m - 2 by omega] at hd
    exact hn p hp hd hpn
  exact (nonexc_fourth p hp hp2 (2 * m + 1) (by omega) ⟨m, rfl⟩ hpw M a).1 hpa

/-- Mirror statement: `M^4 ∣ u_{2m+1}(M)` for every odd `M` not divisible by a prime of `P(m)`. -/
theorem bala_exact_mirror (m : ℕ) (hm : 2 ≤ m) (M : ℕ) (hodd : Odd M)
    (hM : ∀ p : ℕ, p.Prime → (p - 1) ∣ (2 * m - 2) → ¬ p ∣ M) :
    (M : ℤ) ^ 4 ∣ U (2 * m + 1) M := by
  apply pow_four_dvd_of_local
  intro p hp a hpa
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have hpn : p ∣ M := (dvd_pow_self p ha.ne').trans hpa
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpn)
  have hpw : ¬ (p - 1) ∣ (2 * m + 1 - 3) := by
    intro hd
    rw [show 2 * m + 1 - 3 = 2 * m - 2 by omega] at hd
    exact hM p hp hd hpn
  exact (nonexc_fourth p hp hp2 (2 * m + 1) (by omega) ⟨m, rfl⟩ hpw M a).2 hpa

/-! ### (4) Global sharp form -/

/-- `C w = 2 * ∏ {p prime : (p-1) ∣ (w-3)}` ( = 2·den(B_{w-3}) by von Staudt–Clausen; the prime 2
is included). -/
def C (w : ℕ) : ℕ :=
  2 * ∏ p ∈ (Finset.range w).filter (fun p => p.Prime ∧ (p - 1) ∣ (w - 3)), p

lemma four_dvd_C (w : ℕ) (hw : 3 ≤ w) : (4 : ℤ) ∣ (C w : ℤ) := by
  have hmem : 2 ∈ (Finset.range w).filter (fun p => p.Prime ∧ (p - 1) ∣ (w - 3)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two, by norm_num⟩
  have h2 : 2 ∣ ∏ p ∈ (Finset.range w).filter (fun p => p.Prime ∧ (p - 1) ∣ (w - 3)), p :=
    Finset.dvd_prod_of_mem (fun p => p) hmem
  have h4 : 2 * 2 ∣ C w := by
    unfold C
    exact mul_dvd_mul_left 2 h2
  exact_mod_cast h4

lemma prime_dvd_C (w p : ℕ) (hw : 4 ≤ w) (hp : p.Prime) (hpw : (p - 1) ∣ (w - 3)) :
    (p : ℤ) ∣ (C w : ℤ) := by
  have hle : p - 1 ≤ w - 3 := Nat.le_of_dvd (by omega) hpw
  have hmem : p ∈ (Finset.range w).filter (fun p => p.Prime ∧ (p - 1) ∣ (w - 3)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpw⟩
  have h2 : p ∣ ∏ p ∈ (Finset.range w).filter (fun p => p.Prime ∧ (p - 1) ∣ (w - 3)), p :=
    Finset.dvd_prod_of_mem (fun p => p) hmem
  have h4 : p ∣ C w := by
    unfold C
    exact h2.mul_left 2
  exact Int.natCast_dvd_natCast.mpr h4

/-- Sharp global form: for odd `w ≥ 5`, `(M+1)^4` and `M^4` divide `C w * U w M`. -/
theorem sharp_fourth (w M : ℕ) (hw : 5 ≤ w) (hodd : Odd w) :
    ((M : ℤ) + 1) ^ 4 ∣ (C w : ℤ) * U w M ∧ (M : ℤ) ^ 4 ∣ (C w : ℤ) * U w M := by
  have key : ∀ p : ℕ, p.Prime → ∀ a : ℕ,
      (p ^ a ∣ M + 1 → (p : ℤ) ^ (4 * a) ∣ (C w : ℤ) * U w M) ∧
      (p ^ a ∣ M → (p : ℤ) ^ (4 * a) ∣ (C w : ℤ) * U w M) := by
    intro p hp a
    by_cases hp2 : p = 2
    · subst hp2
      have h := two_fourth w hw hodd M a
      have h4U : (4 : ℤ) * U w M ∣ (C w : ℤ) * U w M :=
        mul_dvd_mul_right (four_dvd_C w (by omega)) _
      refine ⟨fun ha => ?_, fun ha => ?_⟩
      · have h1 := (h.1 ha).trans h4U
        simpa only [Nat.cast_ofNat] using h1
      · have h1 := (h.2 ha).trans h4U
        simpa only [Nat.cast_ofNat] using h1
    · by_cases hpw : (p - 1) ∣ (w - 3)
      · have h := exc_fourth p hp hp2 w hw hodd M a
        have hpU : (p : ℤ) * U w M ∣ (C w : ℤ) * U w M :=
          mul_dvd_mul_right (prime_dvd_C w p (by omega) hp hpw) _
        exact ⟨fun ha => (h.1 ha).trans hpU, fun ha => (h.2 ha).trans hpU⟩
      · have h := nonexc_fourth p hp hp2 w hw hodd hpw M a
        exact ⟨fun ha => (h.1 ha).trans (dvd_mul_left _ _),
          fun ha => (h.2 ha).trans (dvd_mul_left _ _)⟩
  constructor
  · have h1 := pow_four_dvd_of_local (M + 1) ((C w : ℤ) * U w M)
      (fun p hp a ha => (key p hp a).1 ha)
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact h1
  · exact pow_four_dvd_of_local M ((C w : ℤ) * U w M) (fun p hp a ha => (key p hp a).2 ha)

/-! ### (5) Cubes -/

/-- Odd weights `w ≥ 3`: `(M+1)^3` and `M^3` divide `2 U w M`. -/
theorem cube_odd (w M : ℕ) (hw : 3 ≤ w) (hodd : Odd w) :
    ((M : ℤ) + 1) ^ 3 ∣ 2 * U w M ∧ (M : ℤ) ^ 3 ∣ 2 * U w M := by
  obtain ⟨t, rfl⟩ : ∃ t, w = (2 * t + 1) + 2 := by
    rcases hodd with ⟨u, hu⟩
    exact ⟨u - 1, by omega⟩
  have hex : ∀ k : ℕ, ∃ c : ℤ,
      2 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (2 * t + 1) = (k : ℤ) * (k + 1) * c :=
    fun k => two_sigma_odd_dvd t k
  choose γ hγ using hex
  exact core_cube (2 * t + 1) M 2 γ (fun k _ => hγ k)

/-- `C' w = ∏ {p prime : (p-1) ∣ (w-2)}` (the prime 2 is included; `= den(B_{w-2})` for even
`w ≥ 4` by von Staudt–Clausen). -/
def C' (w : ℕ) : ℕ := ∏ p ∈ (Finset.range w).filter (fun p => p.Prime ∧ (p - 1) ∣ (w - 2)), p

lemma prime_dvd_C' (w p : ℕ) (hw : 3 ≤ w) (hp : p.Prime) (hpw : (p - 1) ∣ (w - 2)) :
    (p : ℤ) ∣ (C' w : ℤ) := by
  have hle : p - 1 ≤ w - 2 := Nat.le_of_dvd (by omega) hpw
  have hmem : p ∈ (Finset.range w).filter (fun p => p.Prime ∧ (p - 1) ∣ (w - 2)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpw⟩
  have h2 : p ∣ C' w := Finset.dvd_prod_of_mem (fun p => p) hmem
  exact Int.natCast_dvd_natCast.mpr h2

/-- All weights `w ≥ 3`: `(M+1)^3` and `M^3` divide `C' w * U w M`. (Parity of `w` is not needed.) -/
theorem cube_all (w M : ℕ) (hw : 3 ≤ w) :
    ((M : ℤ) + 1) ^ 3 ∣ (C' w : ℤ) * U w M ∧ (M : ℤ) ^ 3 ∣ (C' w : ℤ) * U w M := by
  have key : ∀ p : ℕ, p.Prime → ∀ a : ℕ,
      (p ^ a ∣ M + 1 → (p : ℤ) ^ (3 * a) ∣ (C' w : ℤ) * U w M) ∧
      (p ^ a ∣ M → (p : ℤ) ^ (3 * a) ∣ (C' w : ℤ) * U w M) := by
    intro p hp a
    by_cases hpw : (p - 1) ∣ (w - 2)
    · have hpU : (p : ℤ) * U w M ∣ (C' w : ℤ) * U w M :=
        mul_dvd_mul_right (prime_dvd_C' w p hw hp hpw) _
      obtain ⟨s, rfl⟩ : ∃ s, w = s + 2 := ⟨w - 2, by omega⟩
      have h := local_cube p hp p s M
        (fun k b hk => sigma_even_exc p hp s (by omega) k b hk) a
      exact ⟨fun ha => (h.1 ha).trans hpU, fun ha => (h.2 ha).trans hpU⟩
    · obtain ⟨s, rfl⟩ : ∃ s, w = s + 2 := ⟨w - 2, by omega⟩
      rw [Nat.add_sub_cancel] at hpw
      have h := local_cube p hp 1 s M
        (fun k b hk => by
          rw [Nat.cast_one, one_mul]
          exact sigma_even_nonexc p hp s (by omega) hpw k b hk) a
      simp only [Nat.cast_one, one_mul] at h
      exact ⟨fun ha => (h.1 ha).trans (dvd_mul_left _ _),
        fun ha => (h.2 ha).trans (dvd_mul_left _ _)⟩
  constructor
  · have h1 := pow_three_dvd_of_local (M + 1) ((C' w : ℤ) * U w M)
      (fun p hp a ha => (key p hp a).1 ha)
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact h1
  · exact pow_three_dvd_of_local M ((C' w : ℤ) * U w M) (fun p hp a ha => (key p hp a).2 ha)

/-- Even weights `w ≥ 4`: `(M+1)^3` and `M^3` divide `C' w * U w M`. -/
theorem cube_even (w M : ℕ) (hw : 4 ≤ w) (_heven : Even w) :
    ((M : ℤ) + 1) ^ 3 ∣ (C' w : ℤ) * U w M ∧ (M : ℤ) ^ 3 ∣ (C' w : ℤ) * U w M :=
  cube_all w M (by omega)

/-! ### (6) Consistency: the original A357512 conjecture -/

/-- Bala's original conjecture for A357512: `n^4 ∣ u_5(n-1)` for `n ≡ ±1 (mod 6)`. -/
theorem bala_a357512' (n : ℕ) (hn : n % 6 = 1 ∨ n % 6 = 5) : (n : ℤ) ^ 4 ∣ U 5 (n - 1) := by
  have hodd : Odd n := by
    rw [Nat.odd_iff]
    omega
  refine bala_exact 2 le_rfl n hodd ?_
  intro p hp hd hpn
  have hle : p - 1 ≤ 2 := Nat.le_of_dvd (by norm_num) hd
  have h2 := hp.two_le
  obtain ⟨c, hc⟩ := hpn
  have h23 : p = 2 ∨ p = 3 := by omega
  rcases h23 with rfl | rfl <;> omega

/-! ### Sanity checks of the constants -/

example : C 5 = 12 := by decide
example : C 7 = 60 := by decide
example : C 9 = 84 := by decide
example : C' 4 = 6 := by decide
example : C' 6 = 30 := by decide

end Bala357512Sharp

#print axioms Bala357512Sharp.nonexc_fourth
#print axioms Bala357512Sharp.exc_fourth
#print axioms Bala357512Sharp.two_fourth
#print axioms Bala357512Sharp.bala_exact
#print axioms Bala357512Sharp.bala_exact_mirror
#print axioms Bala357512Sharp.sharp_fourth
#print axioms Bala357512Sharp.cube_odd
#print axioms Bala357512Sharp.cube_all
#print axioms Bala357512Sharp.cube_even
#print axioms Bala357512Sharp.bala_a357512'
