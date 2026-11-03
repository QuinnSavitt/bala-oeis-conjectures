import Mathlib

/-!
# Generic helpers for valuation-style divisibility glue (A357559 family)

Used by the machine-generated files `Bala357559Val{m}.lean`: an integer divisibility
`d ∣ n` is reduced to inequalities `padicValInt p d ≤ padicValInt p n` for every prime `p`,
and valuations of explicit integers are pinned down by two numeral divisibility facts.
-/

namespace ValGlue

/-- Integer divisibility follows from divisibility by every prime power dividing `d`. -/
theorem int_dvd_of_prime_pow (d n : ℤ)
    (h : ∀ p k : ℕ, p.Prime → (p : ℤ) ^ k ∣ d → (p : ℤ) ^ k ∣ n) : d ∣ n := by
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have h1 : (p : ℤ) ^ k ∣ d := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa [Int.natAbs_pow] using hpk
  have h2 := h p k hp h1
  rw [← Int.natAbs_dvd_natAbs] at h2
  simpa [Int.natAbs_pow] using h2

/-- Divisibility from valuation inequalities at every prime (`d ≠ 0`). -/
theorem dvd_of_val_le (d n : ℤ) (hd : d ≠ 0)
    (h : ∀ p : ℕ, p.Prime → n = 0 ∨ padicValInt p d ≤ padicValInt p n) : d ∣ n := by
  apply int_dvd_of_prime_pow
  intro p k hp hk
  have := Fact.mk hp
  rcases h p hp with hn | hle
  · rw [hn]; exact dvd_zero _
  · rw [padicValInt_dvd_iff] at hk ⊢
    rcases hk with hk | hk
    · exact absurd hk hd
    · exact Or.inr (hk.trans hle)

/-- Exact valuation from `q = p^t ∣ x` and `q' = p^(t+1) ∤ x` (numerals `q`, `q'`). -/
theorem val_eq {p : ℕ} [Fact p.Prime] {x : ℤ} (t q q' : ℕ) (hq : p ^ t = q)
    (hq' : p ^ (t + 1) = q') (hx : x ≠ 0) (h1 : (q : ℤ) ∣ x) (h2 : ¬ (q' : ℤ) ∣ x) :
    padicValInt p x = t := by
  subst hq hq'
  push_cast at h1 h2
  have a := ((padicValInt_dvd_iff t x).mp h1).resolve_left hx
  have b : ¬ (t + 1 ≤ padicValInt p x) :=
    fun h => h2 ((padicValInt_dvd_iff (t + 1) x).mpr (Or.inr h))
  omega

/-- Lower bound on the valuation from `q = p^t ∣ x`. -/
theorem val_ge {p : ℕ} [Fact p.Prime] {x : ℤ} (t q : ℕ) (hq : p ^ t = q) (hx : x ≠ 0)
    (h1 : (q : ℤ) ∣ x) : t ≤ padicValInt p x := by
  subst hq
  push_cast at h1
  exact ((padicValInt_dvd_iff t x).mp h1).resolve_left hx

/-- A prime `p > c` does not divide the positive numeral `c`. -/
theorem val_lit_zero (p : ℕ) [Fact p.Prime] (c : ℕ) (hc : 0 < c) (hp : c < p) :
    padicValInt p (c : ℤ) = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro h
  have := Int.le_of_dvd (by omega) h
  omega

/-- If `p ∣ x + j` then `p ∤ x + i` for `i < j < i + p`. -/
theorem not_dvd_near (p : ℕ) [Fact p.Prime] (x i j : ℤ) (hij : i < j) (hjp : j - i < p)
    (h : (p : ℤ) ∣ x + j) : ¬ (p : ℤ) ∣ x + i := by
  intro h'
  have hd : (p : ℤ) ∣ (x + j) - (x + i) := dvd_sub h h'
  have hle := Int.le_of_dvd (by omega) hd
  omega

/-- Variant of `not_dvd_near` for the factor `x` itself (`i = 0`). -/
theorem not_dvd_near0 (p : ℕ) [Fact p.Prime] (x j : ℤ) (hj : 0 < j) (hjp : j < p)
    (h : (p : ℤ) ∣ x + j) : ¬ (p : ℤ) ∣ x := by
  have := not_dvd_near p x 0 j hj (by omega) h
  simpa using this

/-- Valuation of a product of two nonzero integers (restated for `rw` chains). -/
theorem val_mul {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a * b) = padicValInt p a + padicValInt p b :=
  padicValInt.mul ha hb

/-- Valuation of a square of a nonzero integer. -/
theorem val_sq {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : a ≠ 0) :
    padicValInt p (a ^ 2) = 2 * padicValInt p a := by
  rw [sq, padicValInt.mul ha ha]; ring

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- Numeral sanity tests. -/
example : padicValInt 2 120 = 3 :=
  val_eq 3 8 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : padicValInt 5 120 = 1 :=
  val_eq 1 5 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : padicValInt 3 5 = 0 :=
  val_eq 0 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example (w : ℕ) : padicValInt 2 (((8 * w + 3 : ℕ) : ℤ) + 1) = 2 :=
  val_eq 2 4 8 (by norm_num) (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega)
example (w : ℕ) : padicValInt 2 ((8 * w + 3 : ℕ) : ℤ) = 0 :=
  val_eq 0 1 2 (by norm_num) (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega)
example (w : ℕ) : 3 ≤ padicValInt 2 (((8 * w + 3 : ℕ) : ℤ) + 5) :=
  val_ge 3 8 (by norm_num) (by omega) (by push_cast; omega)
example (w : ℕ) (x : ℤ) (hx : x ≠ 0) (h : (9 : ℤ) ∣ x) : 2 ≤ padicValInt 3 x :=
  val_ge 2 9 (by norm_num) hx (by exact_mod_cast h)
example (p : ℕ) [Fact p.Prime] (hp : 5 < p) : padicValInt p 5 = 0 := val_lit_zero p 5 (by norm_num) hp

end ValGlue
