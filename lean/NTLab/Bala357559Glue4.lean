import NTLab.Apery
import NTLab.Bala357559Rec
import NTLab.Bala357559Lucas
import NTLab.Bala357559Glue
import NTLab.Bala357559Contig4

/-!
# Bala A357559 family: arithmetic glue for the quartic moment (`m = 4`)

From the contiguity relation `contig4`
`5 (M+2)(M+3)(M+4) S 4 M = M^3 (M+1) B M`,  `B M = P A M + Q A (M-1)`  (M ≥ 1),
together with the Apéry recurrence `apery_rec` and the congruence `two_A_modEq`,
we prove

* `M^3 (M+1)^3 ∣ 24 S 4 M`,
* `n^3 (2n+1)^3 ∣ 3 S 4 (2n)`  (hence Bala's `n^3 (2n+1)^2 ∣ 3 S 4 (2n)`).

The proof chain is: `(M+1)^2 ∣ B`, `(M+2) ∣ 2 B1`, `(M+3) ∣ 6 B2`, `(M+4) ∣ 12 B2`
(exact identities `I1`–`I4` from the recurrence plus coprimality), then `5 ∣ H` via `two_A_modEq`.
-/

open Apery

namespace Bala357559Glue4

/-! ### The polynomials and the auxiliary combinations -/

def P (M : ℕ) : ℤ := 34 * (M : ℤ) ^ 3 + 74 * (M : ℤ) ^ 2 + 70 * M + 21
def Q (M : ℕ) : ℤ := 3 * ((M : ℤ) ^ 3 + (M : ℤ) ^ 2 - 1)
def c1 (M : ℕ) : ℤ := (M : ℤ) ^ 3 + 6 * (M : ℤ) ^ 2 + 15 * M + 9
def c2 (M : ℕ) : ℤ := 8 * (M : ℤ) ^ 4 + 74 * (M : ℤ) ^ 3 + 231 * (M : ℤ) ^ 2 + 282 * M + 114
def c3 (M : ℕ) : ℤ :=
  89 * (M : ℤ) ^ 5 + 999 * (M : ℤ) ^ 4 + 4229 * (M : ℤ) ^ 3 + 8405 * (M : ℤ) ^ 2 + 7770 * M + 2646
def c4 (M : ℕ) : ℤ :=
  987 * (M : ℤ) ^ 6 + 14040 * (M : ℤ) ^ 5 + 80410 * (M : ℤ) ^ 4 + 235888 * (M : ℤ) ^ 3
    + 370905 * (M : ℤ) ^ 2 + 293328 * M + 90072

/-- `B M = P A M + Q A (M-1)`. -/
def B (M : ℕ) : ℤ := P M * Apery.A M + Q M * Apery.A (M - 1)
/-- `C M = Q A (M+1) + c1 A M`. -/
def C (M : ℕ) : ℤ := Q M * Apery.A (M + 1) + c1 M * Apery.A M
/-- `E M = (M+2) c1 A (M+2) - c2 A (M+1)`. -/
def E (M : ℕ) : ℤ := ((M : ℤ) + 2) * c1 M * Apery.A (M + 2) - c2 M * Apery.A (M + 1)
/-- `G M = c3 A (M+2) - (M+3) c2 A (M+3)`. -/
def G (M : ℕ) : ℤ := c3 M * Apery.A (M + 2) - ((M : ℤ) + 3) * c2 M * Apery.A (M + 3)
/-- `K M = (M+4) c3 A (M+4) - c4 A (M+3)`. -/
def K (M : ℕ) : ℤ := ((M : ℤ) + 4) * c3 M * Apery.A (M + 4) - c4 M * Apery.A (M + 3)

/-! ### Instances of the recurrence -/

/-- `apery_rec` at `n + 1`, with the indices normalised. -/
theorem recS (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * Apery.A (n + 2)
      = (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * Apery.A (n + 1)
        + ((n : ℤ) + 1) ^ 2 * Apery.A n := by
  have h := apery_rec (n + 1) (by omega)
  rw [show n + 1 + 1 = n + 2 by omega, Nat.add_sub_cancel] at h
  push_cast at h
  linear_combination h

/-! ### The exact identities -/

theorem I1 (M : ℕ) (hM : 1 ≤ M) : (M : ℤ) ^ 2 * B M = ((M : ℤ) + 1) ^ 2 * C M := by
  have h0 := apery_rec M hM
  unfold B C P Q c1
  linear_combination (-3 * (M : ℤ) ^ 3 - 3 * (M : ℤ) ^ 2 + 3) * h0

theorem I2 (M : ℕ) (hM : 1 ≤ M) : (M : ℤ) ^ 2 * B M = ((M : ℤ) + 2) * E M := by
  have h0 := apery_rec M hM
  have h1 := recS M
  unfold B E P Q c1 c2
  linear_combination (-3 * (M : ℤ) ^ 3 - 3 * (M : ℤ) ^ 2 + 3) * h0
    + (-(M : ℤ) ^ 3 - 6 * (M : ℤ) ^ 2 - 15 * (M : ℤ) - 9) * h1

theorem I3 (M : ℕ) (hM : 1 ≤ M) :
    (M : ℤ) ^ 2 * ((M : ℤ) + 2) * B M = ((M : ℤ) + 3) * G M := by
  have h0 := apery_rec M hM
  have h1 := recS M
  have h2 := recS (M + 1)
  rw [show M + 1 + 2 = M + 3 by omega, show M + 1 + 1 = M + 2 by omega] at h2
  push_cast at h2
  unfold B G P Q c2 c3
  linear_combination (-3 * (M : ℤ) ^ 4 - 9 * (M : ℤ) ^ 3 - 6 * (M : ℤ) ^ 2 + 3 * (M : ℤ) + 6) * h0
    + (-(M : ℤ) ^ 4 - 8 * (M : ℤ) ^ 3 - 27 * (M : ℤ) ^ 2 - 39 * (M : ℤ) - 18) * h1
    + (8 * (M : ℤ) ^ 4 + 74 * (M : ℤ) ^ 3 + 231 * (M : ℤ) ^ 2 + 282 * (M : ℤ) + 114) * h2

theorem I4 (M : ℕ) (hM : 1 ≤ M) :
    (M : ℤ) ^ 2 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * B M = ((M : ℤ) + 4) * K M := by
  have h0 := apery_rec M hM
  have h1 := recS M
  have h2 := recS (M + 1)
  rw [show M + 1 + 2 = M + 3 by omega, show M + 1 + 1 = M + 2 by omega] at h2
  push_cast at h2
  have h3 := recS (M + 2)
  rw [show M + 2 + 2 = M + 4 by omega, show M + 2 + 1 = M + 3 by omega] at h3
  push_cast at h3
  unfold B K P Q c3 c4
  linear_combination
    (-3 * (M : ℤ) ^ 5 - 18 * (M : ℤ) ^ 4 - 33 * (M : ℤ) ^ 3 - 15 * (M : ℤ) ^ 2 + 15 * (M : ℤ) + 18) * h0
    + (-(M : ℤ) ^ 5 - 11 * (M : ℤ) ^ 4 - 51 * (M : ℤ) ^ 3 - 120 * (M : ℤ) ^ 2 - 135 * (M : ℤ) - 54) * h1
    + (8 * (M : ℤ) ^ 5 + 98 * (M : ℤ) ^ 4 + 453 * (M : ℤ) ^ 3 + 975 * (M : ℤ) ^ 2 + 960 * (M : ℤ)
        + 342) * h2
    + (-89 * (M : ℤ) ^ 5 - 999 * (M : ℤ) ^ 4 - 4229 * (M : ℤ) ^ 3 - 8405 * (M : ℤ) ^ 2
        - 7770 * (M : ℤ) - 2646) * h3

/-! ### Congruence facts -/

theorem five_dvd_B (M : ℕ) (hM : 1 ≤ M) : (5 : ℤ) ∣ B M := by
  have h := Apery.two_A_modEq apery_rec M hM
  obtain ⟨u, hu⟩ := h.dvd
  refine ⟨(8 * (M : ℤ) ^ 3 + 16 * (M : ℤ) ^ 2 + 14 * M + 3) * Apery.A M + Q M * u, ?_⟩
  unfold B P Q
  linear_combination (3 * ((M : ℤ) ^ 3 + (M : ℤ) ^ 2 - 1)) * hu

theorem five_dvd_C (M : ℕ) : (5 : ℤ) ∣ C M := by
  have h := Apery.two_A_modEq apery_rec (M + 1) (by omega)
  rw [Nat.add_sub_cancel] at h
  obtain ⟨u, hu⟩ := h.dvd
  refine ⟨((M : ℤ) ^ 3 + 3 * (M : ℤ) ^ 2 + 6 * M + 3) * Apery.A (M + 1) + c1 M * u, ?_⟩
  unfold C Q c1
  linear_combination ((M : ℤ) ^ 3 + 6 * (M : ℤ) ^ 2 + 15 * M + 9) * hu

theorem two_dvd_E (M : ℕ) (h : M % 2 = 0) : (2 : ℤ) ∣ E M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = 2 * m := ⟨M / 2, by omega⟩
  refine ⟨((m : ℤ) + 1) * c1 (2 * m) * Apery.A (2 * m + 2)
    - (64 * (m : ℤ) ^ 4 + 296 * (m : ℤ) ^ 3 + 462 * (m : ℤ) ^ 2 + 282 * m + 57)
        * Apery.A (2 * m + 1), ?_⟩
  unfold E c2
  push_cast
  ring

theorem three_dvd_G (M : ℕ) (h : M % 3 = 0) : (3 : ℤ) ∣ G M := by
  obtain ⟨t, rfl⟩ : ∃ t, M = 3 * t := ⟨M / 3, by omega⟩
  refine ⟨(7209 * (t : ℤ) ^ 5 + 26973 * (t : ℤ) ^ 4 + 38061 * (t : ℤ) ^ 3 + 25215 * (t : ℤ) ^ 2
      + 7770 * t + 882) * Apery.A (3 * t + 2)
    - ((t : ℤ) + 1) * c2 (3 * t) * Apery.A (3 * t + 3), ?_⟩
  unfold G c3
  push_cast
  ring

theorem three_dvd_K (M : ℕ) (h : M % 3 = 2) : (3 : ℤ) ∣ K M := by
  obtain ⟨s, rfl⟩ : ∃ s, M = 3 * s + 2 := ⟨M / 3, by omega⟩
  refine ⟨((s : ℤ) + 2) * c3 (3 * s + 2) * Apery.A (3 * s + 2 + 4)
    - (239841 * (s : ℤ) ^ 6 + 2096604 * (s : ℤ) ^ 5 + 7560810 * (s : ℤ) ^ 4
        + 14388192 * (s : ℤ) ^ 3 + 15228459 * (s : ℤ) ^ 2 + 8493428 * s + 1948820)
      * Apery.A (3 * s + 2 + 3), ?_⟩
  unfold K c4
  push_cast
  ring

theorem eight_dvd_K (M : ℕ) (h : M % 8 = 4) : (8 : ℤ) ∣ K M := by
  obtain ⟨v, rfl⟩ : ∃ v, M = 8 * v + 4 := ⟨M / 8, by omega⟩
  refine ⟨((v : ℤ) + 1) * c3 (8 * v + 4) * Apery.A (8 * v + 4 + 4)
    - (32342016 * (v : ℤ) ^ 6 + 154533888 * (v : ℤ) ^ 5 + 306222080 * (v : ℤ) ^ 4
        + 322061312 * (v : ℤ) ^ 3 + 189572808 * (v : ℤ) ^ 2 + 59203480 * v + 7662421)
      * Apery.A (8 * v + 4 + 3), ?_⟩
  unfold K c4
  push_cast
  ring

/-! ### Step A: `(M+1)^2 ∣ B` -/

theorem stepA (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) + 1) ^ 2 ∣ B M := by
  have hcop : IsCoprime (((M : ℤ) + 1) ^ 2) ((M : ℤ) ^ 2) :=
    (show IsCoprime ((M : ℤ) + 1) (M : ℤ) from ⟨1, -1, by ring⟩).pow
  exact hcop.dvd_of_dvd_mul_left ⟨C M, I1 M hM⟩

/-! ### Steps B, C, D: the case lemmas (generated by `scripts/glue4_helper.py`) -/

theorem stepB_odd (m M : ℕ) (hM : M = 2 * m + 1) (B1 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * B1 = ((M : ℤ) + 2) * E M) :
    ((M : ℤ) + 2) ∣ 2 * B1 := by
  subst hM
  push_cast at key ⊢
  have e : (2*(m:ℤ) + 1) ^ 2 * (2*(m:ℤ) + 2) ^ 2 * B1 = (2*(m:ℤ) + 3) * E (2 * m + 1) := by
    linear_combination key
  have hcop : IsCoprime (2*(m:ℤ) + 3) ((2*(m:ℤ) + 1) ^ 2 * (2*(m:ℤ) + 2) ^ 2) :=
    ((show IsCoprime (2*(m:ℤ) + 3) (2*(m:ℤ) + 1) from ⟨-(m:ℤ), (m:ℤ) + 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(m:ℤ) + 3) (2*(m:ℤ) + 2) from ⟨1, -1, by ring⟩).pow_right
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨E (2 * m + 1), e⟩
  exact ⟨2 * y, by rw [hy]; ring⟩

theorem stepB_even (m M : ℕ) (hM : M = 2 * m) (B1 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * B1 = ((M : ℤ) + 2) * E M) :
    ((M : ℤ) + 2) ∣ 2 * B1 := by
  subst hM
  obtain ⟨Y, hY⟩ := two_dvd_E (2 * m) (by omega)
  rw [hY] at key
  push_cast at key ⊢
  have e : (m:ℤ) ^ 2 * (2*(m:ℤ) + 1) ^ 2 * B1 = ((m:ℤ) + 1) * Y :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime ((m:ℤ) + 1) ((m:ℤ) ^ 2 * (2*(m:ℤ) + 1) ^ 2) :=
    ((show IsCoprime ((m:ℤ) + 1) ((m:ℤ)) from ⟨1, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime ((m:ℤ) + 1) (2*(m:ℤ) + 1) from ⟨2, -1, by ring⟩).pow_right
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨1 * y, by rw [hy]; ring⟩

theorem stepC_6s0 (s M : ℕ) (hM : M = 6 * s) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * B2 = 2 * ((M : ℤ) + 3) * G M) :
    ((M : ℤ) + 3) ∣ 6 * B2 := by
  subst hM
  obtain ⟨Y, hY⟩ := three_dvd_G (6 * s) (by omega)
  rw [hY] at key
  push_cast at key ⊢
  have e : 2 * (s:ℤ) ^ 2 * (6*(s:ℤ) + 1) ^ 2 * (6*(s:ℤ) + 2) ^ 2 * B2 = (2*(s:ℤ) + 1) * Y :=
    mul_left_cancel₀ (by norm_num : (18 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (2*(s:ℤ) + 1) (2 * (s:ℤ) ^ 2 * (6*(s:ℤ) + 1) ^ 2 * (6*(s:ℤ) + 2) ^ 2) :=
    ((((show IsCoprime (2*(s:ℤ) + 1) (2 : ℤ) from ⟨1, -(s:ℤ), by ring⟩)).mul_right
      (show IsCoprime (2*(s:ℤ) + 1) ((s:ℤ)) from ⟨1, -2, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(s:ℤ) + 1) (6*(s:ℤ) + 1) from ⟨1 - 3*(s:ℤ), (s:ℤ), by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(s:ℤ) + 1) (6*(s:ℤ) + 2) from ⟨3, -1, by ring⟩).pow_right
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨2 * y, by rw [hy]; ring⟩

theorem stepC_6s1 (s M : ℕ) (hM : M = 6 * s + 1) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * B2 = 2 * ((M : ℤ) + 3) * G M) :
    ((M : ℤ) + 3) ∣ 6 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : (6*(s:ℤ) + 1) ^ 2 * (3*(s:ℤ) + 1) ^ 2 * (6*(s:ℤ) + 3) ^ 2 * B2 = (3*(s:ℤ) + 2) * G (6 * s + 1) :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (3*(s:ℤ) + 2) ((6*(s:ℤ) + 1) ^ 2 * (3*(s:ℤ) + 1) ^ 2 * (6*(s:ℤ) + 3) ^ 2) :=
    (((show IsCoprime (3*(s:ℤ) + 2) (6*(s:ℤ) + 1) from ⟨2*(s:ℤ) + 1, -(s:ℤ) - 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (3*(s:ℤ) + 2) (3*(s:ℤ) + 1) from ⟨1, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (3*(s:ℤ) + 2) (6*(s:ℤ) + 3) from ⟨2, -1, by ring⟩).pow_right
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨G (6 * s + 1), e⟩
  exact ⟨3 * y, by rw [hy]; ring⟩

theorem stepC_6s2 (s M : ℕ) (hM : M = 6 * s + 2) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * B2 = 2 * ((M : ℤ) + 3) * G M) :
    ((M : ℤ) + 3) ∣ 6 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : (6*(s:ℤ) + 2) ^ 2 * (6*(s:ℤ) + 3) ^ 2 * (6*(s:ℤ) + 4) ^ 2 * B2 = (6*(s:ℤ) + 5) * (2 * G (6 * s + 2)) := by
    linear_combination key
  have hcop : IsCoprime (6*(s:ℤ) + 5) ((6*(s:ℤ) + 2) ^ 2 * (6*(s:ℤ) + 3) ^ 2 * (6*(s:ℤ) + 4) ^ 2) :=
    (((show IsCoprime (6*(s:ℤ) + 5) (6*(s:ℤ) + 2) from ⟨2*(s:ℤ) + 1, -2*(s:ℤ) - 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 5) (6*(s:ℤ) + 3) from ⟨-3*(s:ℤ) - 1, 3*(s:ℤ) + 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 5) (6*(s:ℤ) + 4) from ⟨1, -1, by ring⟩).pow_right
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨(2 * G (6 * s + 2)), e⟩
  exact ⟨6 * y, by rw [hy]; ring⟩

theorem stepC_6s3 (s M : ℕ) (hM : M = 6 * s + 3) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * B2 = 2 * ((M : ℤ) + 3) * G M) :
    ((M : ℤ) + 3) ∣ 6 * B2 := by
  subst hM
  obtain ⟨Y, hY⟩ := three_dvd_G (6 * s + 3) (by omega)
  rw [hY] at key
  push_cast at key ⊢
  have e : (2*(s:ℤ) + 1) ^ 2 * (3*(s:ℤ) + 2) ^ 2 * (6*(s:ℤ) + 5) ^ 2 * B2 = ((s:ℤ) + 1) * Y :=
    mul_left_cancel₀ (by norm_num : (36 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime ((s:ℤ) + 1) ((2*(s:ℤ) + 1) ^ 2 * (3*(s:ℤ) + 2) ^ 2 * (6*(s:ℤ) + 5) ^ 2) :=
    (((show IsCoprime ((s:ℤ) + 1) (2*(s:ℤ) + 1) from ⟨2, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime ((s:ℤ) + 1) (3*(s:ℤ) + 2) from ⟨3, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime ((s:ℤ) + 1) (6*(s:ℤ) + 5) from ⟨6, -1, by ring⟩).pow_right
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨1 * y, by rw [hy]; ring⟩

theorem stepC_6s4 (s M : ℕ) (hM : M = 6 * s + 4) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * B2 = 2 * ((M : ℤ) + 3) * G M) :
    ((M : ℤ) + 3) ∣ 6 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : (6*(s:ℤ) + 4) ^ 2 * (6*(s:ℤ) + 5) ^ 2 * (6*(s:ℤ) + 6) ^ 2 * B2 = (6*(s:ℤ) + 7) * (2 * G (6 * s + 4)) := by
    linear_combination key
  have hcop : IsCoprime (6*(s:ℤ) + 7) ((6*(s:ℤ) + 4) ^ 2 * (6*(s:ℤ) + 5) ^ 2 * (6*(s:ℤ) + 6) ^ 2) :=
    (((show IsCoprime (6*(s:ℤ) + 7) (6*(s:ℤ) + 4) from ⟨-2*(s:ℤ) - 1, 2*(s:ℤ) + 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 7) (6*(s:ℤ) + 5) from ⟨-3*(s:ℤ) - 2, 3*(s:ℤ) + 3, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 7) (6*(s:ℤ) + 6) from ⟨1, -1, by ring⟩).pow_right
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨(2 * G (6 * s + 4)), e⟩
  exact ⟨6 * y, by rw [hy]; ring⟩

theorem stepC_6s5 (s M : ℕ) (hM : M = 6 * s + 5) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * B2 = 2 * ((M : ℤ) + 3) * G M) :
    ((M : ℤ) + 3) ∣ 6 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : (6*(s:ℤ) + 5) ^ 2 * (3*(s:ℤ) + 3) ^ 2 * (6*(s:ℤ) + 7) ^ 2 * B2 = (3*(s:ℤ) + 4) * G (6 * s + 5) :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (3*(s:ℤ) + 4) ((6*(s:ℤ) + 5) ^ 2 * (3*(s:ℤ) + 3) ^ 2 * (6*(s:ℤ) + 7) ^ 2) :=
    (((show IsCoprime (3*(s:ℤ) + 4) (6*(s:ℤ) + 5) from ⟨-2*(s:ℤ) - 1, (s:ℤ) + 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (3*(s:ℤ) + 4) (3*(s:ℤ) + 3) from ⟨1, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (3*(s:ℤ) + 4) (6*(s:ℤ) + 7) from ⟨2, -1, by ring⟩).pow_right
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨G (6 * s + 5), e⟩
  exact ⟨3 * y, by rw [hy]; ring⟩

theorem stepD_6s1 (s M : ℕ) (hM : M = 6 * s + 1) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : (6*(s:ℤ) + 1) ^ 2 * (6*(s:ℤ) + 2) ^ 2 * (6*(s:ℤ) + 3) ^ 2 * (6*(s:ℤ) + 4) * B2 = (6*(s:ℤ) + 5) * (2 * K (6 * s + 1)) := by
    linear_combination key
  have hcop : IsCoprime (6*(s:ℤ) + 5) ((6*(s:ℤ) + 1) ^ 2 * (6*(s:ℤ) + 2) ^ 2 * (6*(s:ℤ) + 3) ^ 2 * (6*(s:ℤ) + 4)) :=
    ((((show IsCoprime (6*(s:ℤ) + 5) (6*(s:ℤ) + 1) from ⟨3*(s:ℤ)^2 - (s:ℤ), -3*(s:ℤ)^2 - (s:ℤ) + 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 5) (6*(s:ℤ) + 2) from ⟨2*(s:ℤ) + 1, -2*(s:ℤ) - 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 5) (6*(s:ℤ) + 3) from ⟨-3*(s:ℤ) - 1, 3*(s:ℤ) + 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 5) (6*(s:ℤ) + 4) from ⟨1, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨(2 * K (6 * s + 1)), e⟩
  exact ⟨12 * y, by rw [hy]; ring⟩

theorem stepD_6s3 (s M : ℕ) (hM : M = 6 * s + 3) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : (6*(s:ℤ) + 3) ^ 2 * (6*(s:ℤ) + 4) ^ 2 * (6*(s:ℤ) + 5) ^ 2 * (6*(s:ℤ) + 6) * B2 = (6*(s:ℤ) + 7) * (2 * K (6 * s + 3)) := by
    linear_combination key
  have hcop : IsCoprime (6*(s:ℤ) + 7) ((6*(s:ℤ) + 3) ^ 2 * (6*(s:ℤ) + 4) ^ 2 * (6*(s:ℤ) + 5) ^ 2 * (6*(s:ℤ) + 6)) :=
    ((((show IsCoprime (6*(s:ℤ) + 7) (6*(s:ℤ) + 3) from ⟨1 - 3*(s:ℤ)^2, 3*(s:ℤ)^2 + 2*(s:ℤ) - 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 7) (6*(s:ℤ) + 4) from ⟨-2*(s:ℤ) - 1, 2*(s:ℤ) + 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 7) (6*(s:ℤ) + 5) from ⟨-3*(s:ℤ) - 2, 3*(s:ℤ) + 3, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(s:ℤ) + 7) (6*(s:ℤ) + 6) from ⟨1, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨(2 * K (6 * s + 3)), e⟩
  exact ⟨12 * y, by rw [hy]; ring⟩

theorem stepD_6s5 (s M : ℕ) (hM : M = 6 * s + 5) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  obtain ⟨Y, hY⟩ := three_dvd_K (6 * s + 5) (by omega)
  rw [hY] at key
  push_cast at key ⊢
  have e : 2 ^ 2 * (6*(s:ℤ) + 5) ^ 2 * ((s:ℤ) + 1) ^ 2 * (6*(s:ℤ) + 7) ^ 2 * (3*(s:ℤ) + 4) * B2 = (2*(s:ℤ) + 3) * Y :=
    mul_left_cancel₀ (by norm_num : (18 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (2*(s:ℤ) + 3) (2 ^ 2 * (6*(s:ℤ) + 5) ^ 2 * ((s:ℤ) + 1) ^ 2 * (6*(s:ℤ) + 7) ^ 2 * (3*(s:ℤ) + 4)) :=
    (((((show IsCoprime (2*(s:ℤ) + 3) (2 : ℤ) from ⟨1, -(s:ℤ) - 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(s:ℤ) + 3) (6*(s:ℤ) + 5) from ⟨-3*(s:ℤ)^2 - (s:ℤ) + 2, (s:ℤ)^2 + (s:ℤ) - 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(s:ℤ) + 3) ((s:ℤ) + 1) from ⟨1, -2, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(s:ℤ) + 3) (6*(s:ℤ) + 7) from ⟨-3*(s:ℤ) - 2, (s:ℤ) + 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(s:ℤ) + 3) (3*(s:ℤ) + 4) from ⟨3, -2, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨4 * y, by rw [hy]; ring⟩

theorem stepD_12r2 (r M : ℕ) (hM : M = 12 * r + 2) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  obtain ⟨Y, hY⟩ := three_dvd_K (12 * r + 2) (by omega)
  rw [hY] at key
  push_cast at key ⊢
  have e : 2 ^ 4 * (6*(r:ℤ) + 1) ^ 2 * (4*(r:ℤ) + 1) ^ 2 * (3*(r:ℤ) + 1) ^ 2 * (12*(r:ℤ) + 5) * B2 = (2*(r:ℤ) + 1) * Y :=
    mul_left_cancel₀ (by norm_num : (36 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (2*(r:ℤ) + 1) (2 ^ 4 * (6*(r:ℤ) + 1) ^ 2 * (4*(r:ℤ) + 1) ^ 2 * (3*(r:ℤ) + 1) ^ 2 * (12*(r:ℤ) + 5)) :=
    (((((show IsCoprime (2*(r:ℤ) + 1) (2 : ℤ) from ⟨1, -(r:ℤ), by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 1) (6*(r:ℤ) + 1) from ⟨1 - 3*(r:ℤ), (r:ℤ), by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 1) (4*(r:ℤ) + 1) from ⟨2, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 1) (3*(r:ℤ) + 1) from ⟨3, -2, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 1) (12*(r:ℤ) + 5) from ⟨6, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨2 * y, by rw [hy]; ring⟩

theorem stepD_12r6 (r M : ℕ) (hM : M = 12 * r + 6) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : 2 ^ 4 * (6*(r:ℤ) + 3) ^ 2 * (12*(r:ℤ) + 7) ^ 2 * (3*(r:ℤ) + 2) ^ 2 * (12*(r:ℤ) + 9) * B2 = (6*(r:ℤ) + 5) * K (12 * r + 6) :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (6*(r:ℤ) + 5) (2 ^ 4 * (6*(r:ℤ) + 3) ^ 2 * (12*(r:ℤ) + 7) ^ 2 * (3*(r:ℤ) + 2) ^ 2 * (12*(r:ℤ) + 9)) :=
    (((((show IsCoprime (6*(r:ℤ) + 5) (2 : ℤ) from ⟨1, -3*(r:ℤ) - 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 5) (6*(r:ℤ) + 3) from ⟨-3*(r:ℤ) - 1, 3*(r:ℤ) + 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 5) (12*(r:ℤ) + 7) from ⟨4*(r:ℤ) + 3, -2*(r:ℤ) - 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 5) (3*(r:ℤ) + 2) from ⟨1, -2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 5) (12*(r:ℤ) + 9) from ⟨2, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨K (12 * r + 6), e⟩
  exact ⟨6 * y, by rw [hy]; ring⟩

theorem stepD_12r10 (r M : ℕ) (hM : M = 12 * r + 10) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : 2 ^ 4 * (6*(r:ℤ) + 5) ^ 2 * (12*(r:ℤ) + 11) ^ 2 * (3*(r:ℤ) + 3) ^ 2 * (12*(r:ℤ) + 13) * B2 = (6*(r:ℤ) + 7) * K (12 * r + 10) :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (6*(r:ℤ) + 7) (2 ^ 4 * (6*(r:ℤ) + 5) ^ 2 * (12*(r:ℤ) + 11) ^ 2 * (3*(r:ℤ) + 3) ^ 2 * (12*(r:ℤ) + 13)) :=
    (((((show IsCoprime (6*(r:ℤ) + 7) (2 : ℤ) from ⟨1, -3*(r:ℤ) - 3, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 7) (6*(r:ℤ) + 5) from ⟨-3*(r:ℤ) - 2, 3*(r:ℤ) + 3, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 7) (12*(r:ℤ) + 11) from ⟨-4*(r:ℤ) - 3, 2*(r:ℤ) + 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 7) (3*(r:ℤ) + 3) from ⟨1, -2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 7) (12*(r:ℤ) + 13) from ⟨2, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨K (12 * r + 10), e⟩
  exact ⟨6 * y, by rw [hy]; ring⟩

theorem stepD_24r0 (r M : ℕ) (hM : M = 24 * r) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : 2 ^ 5 * 3 ^ 2 * (r:ℤ) ^ 2 * (24*(r:ℤ) + 1) ^ 2 * (12*(r:ℤ) + 1) ^ 2 * (24*(r:ℤ) + 3) * B2 = (6*(r:ℤ) + 1) * K (24 * r) :=
    mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (6*(r:ℤ) + 1) (2 ^ 5 * 3 ^ 2 * (r:ℤ) ^ 2 * (24*(r:ℤ) + 1) ^ 2 * (12*(r:ℤ) + 1) ^ 2 * (24*(r:ℤ) + 3)) :=
    ((((((show IsCoprime (6*(r:ℤ) + 1) (2 : ℤ) from ⟨1, -3*(r:ℤ), by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 1) (3 : ℤ) from ⟨1, -2*(r:ℤ), by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 1) ((r:ℤ)) from ⟨1, -6, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 1) (24*(r:ℤ) + 1) from ⟨1 - 8*(r:ℤ), 2*(r:ℤ), by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 1) (12*(r:ℤ) + 1) from ⟨2, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 1) (24*(r:ℤ) + 3) from ⟨4, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨K (24 * r), e⟩
  exact ⟨3 * y, by rw [hy]; ring⟩

theorem stepD_24r4 (r M : ℕ) (hM : M = 24 * r + 4) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  obtain ⟨Y, hY⟩ := eight_dvd_K (24 * r + 4) (by omega)
  rw [hY] at key
  push_cast at key ⊢
  have e : (6*(r:ℤ) + 1) ^ 2 * (24*(r:ℤ) + 5) ^ 2 * (12*(r:ℤ) + 3) ^ 2 * (24*(r:ℤ) + 7) * B2 = (6*(r:ℤ) + 2) * Y :=
    mul_left_cancel₀ (by norm_num : (64 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (6*(r:ℤ) + 2) ((6*(r:ℤ) + 1) ^ 2 * (24*(r:ℤ) + 5) ^ 2 * (12*(r:ℤ) + 3) ^ 2 * (24*(r:ℤ) + 7)) :=
    ((((show IsCoprime (6*(r:ℤ) + 2) (6*(r:ℤ) + 1) from ⟨1, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 2) (24*(r:ℤ) + 5) from ⟨8*(r:ℤ) + 3, -2*(r:ℤ) - 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 2) (12*(r:ℤ) + 3) from ⟨2, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 2) (24*(r:ℤ) + 7) from ⟨4, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨3 * y, by rw [hy]; ring⟩

theorem stepD_24r8 (r M : ℕ) (hM : M = 24 * r + 8) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  obtain ⟨Y, hY⟩ := three_dvd_K (24 * r + 8) (by omega)
  rw [hY] at key
  push_cast at key ⊢
  have e : 2 ^ 5 * (3*(r:ℤ) + 1) ^ 2 * (8*(r:ℤ) + 3) ^ 2 * (12*(r:ℤ) + 5) ^ 2 * (24*(r:ℤ) + 11) * B2 = (2*(r:ℤ) + 1) * Y :=
    mul_left_cancel₀ (by norm_num : (72 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (2*(r:ℤ) + 1) (2 ^ 5 * (3*(r:ℤ) + 1) ^ 2 * (8*(r:ℤ) + 3) ^ 2 * (12*(r:ℤ) + 5) ^ 2 * (24*(r:ℤ) + 11)) :=
    (((((show IsCoprime (2*(r:ℤ) + 1) (2 : ℤ) from ⟨1, -(r:ℤ), by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 1) (3*(r:ℤ) + 1) from ⟨3, -2, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 1) (8*(r:ℤ) + 3) from ⟨4, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 1) (12*(r:ℤ) + 5) from ⟨6, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 1) (24*(r:ℤ) + 11) from ⟨12, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨1 * y, by rw [hy]; ring⟩

theorem stepD_24r12 (r M : ℕ) (hM : M = 24 * r + 12) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  obtain ⟨Y, hY⟩ := eight_dvd_K (24 * r + 12) (by omega)
  rw [hY] at key
  push_cast at key ⊢
  have e : (6*(r:ℤ) + 3) ^ 2 * (24*(r:ℤ) + 13) ^ 2 * (12*(r:ℤ) + 7) ^ 2 * (24*(r:ℤ) + 15) * B2 = (6*(r:ℤ) + 4) * Y :=
    mul_left_cancel₀ (by norm_num : (64 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (6*(r:ℤ) + 4) ((6*(r:ℤ) + 3) ^ 2 * (24*(r:ℤ) + 13) ^ 2 * (12*(r:ℤ) + 7) ^ 2 * (24*(r:ℤ) + 15)) :=
    ((((show IsCoprime (6*(r:ℤ) + 4) (6*(r:ℤ) + 3) from ⟨1, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 4) (24*(r:ℤ) + 13) from ⟨-8*(r:ℤ) - 3, 2*(r:ℤ) + 1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 4) (12*(r:ℤ) + 7) from ⟨2, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 4) (24*(r:ℤ) + 15) from ⟨4, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨3 * y, by rw [hy]; ring⟩

theorem stepD_24r16 (r M : ℕ) (hM : M = 24 * r + 16) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  push_cast at key ⊢
  have e : 2 ^ 5 * (3*(r:ℤ) + 2) ^ 2 * (24*(r:ℤ) + 17) ^ 2 * (12*(r:ℤ) + 9) ^ 2 * (24*(r:ℤ) + 19) * B2 = (6*(r:ℤ) + 5) * K (24 * r + 16) :=
    mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (6*(r:ℤ) + 5) (2 ^ 5 * (3*(r:ℤ) + 2) ^ 2 * (24*(r:ℤ) + 17) ^ 2 * (12*(r:ℤ) + 9) ^ 2 * (24*(r:ℤ) + 19)) :=
    (((((show IsCoprime (6*(r:ℤ) + 5) (2 : ℤ) from ⟨1, -3*(r:ℤ) - 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 5) (3*(r:ℤ) + 2) from ⟨1, -2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 5) (24*(r:ℤ) + 17) from ⟨8*(r:ℤ) + 7, -2*(r:ℤ) - 2, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 5) (12*(r:ℤ) + 9) from ⟨2, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (6*(r:ℤ) + 5) (24*(r:ℤ) + 19) from ⟨4, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨K (24 * r + 16), e⟩
  exact ⟨3 * y, by rw [hy]; ring⟩

theorem stepD_24r20 (r M : ℕ) (hM : M = 24 * r + 20) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2 = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  subst hM
  obtain ⟨Y, hY⟩ := (show IsCoprime (3 : ℤ) 8 from ⟨3, -1, by norm_num⟩).mul_dvd
    (three_dvd_K (24 * r + 20) (by omega)) (eight_dvd_K (24 * r + 20) (by omega))
  rw [hY] at key
  push_cast at key ⊢
  have e : (6*(r:ℤ) + 5) ^ 2 * (8*(r:ℤ) + 7) ^ 2 * (12*(r:ℤ) + 11) ^ 2 * (24*(r:ℤ) + 23) * B2 = (2*(r:ℤ) + 2) * Y :=
    mul_left_cancel₀ (by norm_num : (576 : ℤ) ≠ 0) (by linear_combination key)
  have hcop : IsCoprime (2*(r:ℤ) + 2) ((6*(r:ℤ) + 5) ^ 2 * (8*(r:ℤ) + 7) ^ 2 * (12*(r:ℤ) + 11) ^ 2 * (24*(r:ℤ) + 23)) :=
    ((((show IsCoprime (2*(r:ℤ) + 2) (6*(r:ℤ) + 5) from ⟨3, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 2) (8*(r:ℤ) + 7) from ⟨4, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 2) (12*(r:ℤ) + 11) from ⟨6, -1, by ring⟩).pow_right).mul_right
      (show IsCoprime (2*(r:ℤ) + 2) (24*(r:ℤ) + 23) from ⟨12, -1, by ring⟩)
  obtain ⟨y, hy⟩ := hcop.dvd_of_dvd_mul_left ⟨Y, e⟩
  exact ⟨1 * y, by rw [hy]; ring⟩
/-! ### Steps B, C, D: assembly -/

theorem keyB (M : ℕ) (hM : 1 ≤ M) (B1 : ℤ) (hB1 : B M = ((M : ℤ) + 1) ^ 2 * B1) :
    (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * B1 = ((M : ℤ) + 2) * E M := by
  linear_combination I2 M hM - (M : ℤ) ^ 2 * hB1

theorem keyC (M : ℕ) (hM : 1 ≤ M) (B1 B2 : ℤ) (hB1 : B M = ((M : ℤ) + 1) ^ 2 * B1)
    (hB2 : 2 * B1 = ((M : ℤ) + 2) * B2) :
    (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * B2 = 2 * ((M : ℤ) + 3) * G M := by
  linear_combination 2 * I3 M hM - 2 * (M : ℤ) ^ 2 * ((M : ℤ) + 2) * hB1
    - (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) * hB2

theorem keyD (M : ℕ) (hM : 1 ≤ M) (B1 B2 : ℤ) (hB1 : B M = ((M : ℤ) + 1) ^ 2 * B1)
    (hB2 : 2 * B1 = ((M : ℤ) + 2) * B2) :
    (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2
      = 2 * ((M : ℤ) + 4) * K M := by
  linear_combination 2 * I4 M hM - 2 * (M : ℤ) ^ 2 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * hB1
    - (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * hB2

theorem stepB (M : ℕ) (B1 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * B1 = ((M : ℤ) + 2) * E M) :
    ((M : ℤ) + 2) ∣ 2 * B1 := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' M
  · exact stepB_even m M hm B1 key
  · exact stepB_odd m M hm B1 key

theorem stepC (M : ℕ) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * B2 = 2 * ((M : ℤ) + 3) * G M) :
    ((M : ℤ) + 3) ∣ 6 * B2 := by
  obtain ⟨s, j, hj, hM⟩ : ∃ s j, j < 6 ∧ M = 6 * s + j :=
    ⟨M / 6, M % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod M 6).symm⟩
  interval_cases j
  · exact stepC_6s0 s M (by omega) B2 key
  · exact stepC_6s1 s M (by omega) B2 key
  · exact stepC_6s2 s M (by omega) B2 key
  · exact stepC_6s3 s M (by omega) B2 key
  · exact stepC_6s4 s M (by omega) B2 key
  · exact stepC_6s5 s M (by omega) B2 key

theorem stepD (M : ℕ) (B2 : ℤ)
    (key : (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) ^ 2 * ((M : ℤ) + 3) * B2
      = 2 * ((M : ℤ) + 4) * K M) :
    ((M : ℤ) + 4) ∣ 12 * B2 := by
  obtain ⟨r, j, hj, hM⟩ : ∃ r j, j < 24 ∧ M = 24 * r + j :=
    ⟨M / 24, M % 24, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod M 24).symm⟩
  interval_cases j
  · exact stepD_24r0 r M (by omega) B2 key
  · exact stepD_6s1 (4 * r) M (by omega) B2 key
  · exact stepD_12r2 (2 * r) M (by omega) B2 key
  · exact stepD_6s3 (4 * r) M (by omega) B2 key
  · exact stepD_24r4 r M (by omega) B2 key
  · exact stepD_6s5 (4 * r) M (by omega) B2 key
  · exact stepD_12r6 (2 * r) M (by omega) B2 key
  · exact stepD_6s1 (4 * r + 1) M (by omega) B2 key
  · exact stepD_24r8 r M (by omega) B2 key
  · exact stepD_6s3 (4 * r + 1) M (by omega) B2 key
  · exact stepD_12r10 (2 * r) M (by omega) B2 key
  · exact stepD_6s5 (4 * r + 1) M (by omega) B2 key
  · exact stepD_24r12 r M (by omega) B2 key
  · exact stepD_6s1 (4 * r + 2) M (by omega) B2 key
  · exact stepD_12r2 (2 * r + 1) M (by omega) B2 key
  · exact stepD_6s3 (4 * r + 2) M (by omega) B2 key
  · exact stepD_24r16 r M (by omega) B2 key
  · exact stepD_6s5 (4 * r + 2) M (by omega) B2 key
  · exact stepD_12r6 (2 * r + 1) M (by omega) B2 key
  · exact stepD_6s1 (4 * r + 3) M (by omega) B2 key
  · exact stepD_24r20 r M (by omega) B2 key
  · exact stepD_6s3 (4 * r + 3) M (by omega) B2 key
  · exact stepD_12r10 (2 * r + 1) M (by omega) B2 key
  · exact stepD_6s5 (4 * r + 3) M (by omega) B2 key

/-! ### Steps E, F, G: the main theorem -/

theorem not_five_dvd_prod (M : ℕ) (h : (5 : ℤ) ∣ (M : ℤ)) :
    ¬ (5 : ℤ) ∣ ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) := by
  have hp := Bala357559Glue.prime_five_int
  obtain ⟨t, ht⟩ := h
  intro h
  rcases hp.dvd_or_dvd h with h | ⟨u, hu⟩
  · rcases hp.dvd_or_dvd h with h | ⟨u, hu⟩
    · rcases hp.dvd_or_dvd h with h | ⟨u, hu⟩
      · obtain ⟨u, hu⟩ := hp.dvd_of_dvd_pow h
        omega
      · omega
    · omega
  · omega

theorem main4 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 3 * ((M : ℤ) + 1) ^ 3) ∣ 24 * Apery.S 4 M := by
  have hp := Bala357559Glue.prime_five_int
  obtain ⟨B1, hB1⟩ := stepA M hM
  obtain ⟨B2, hB2⟩ := stepB M B1 (keyB M hM B1 hB1)
  have hC := stepC M B2 (keyC M hM B1 B2 hB1 hB2)
  have hD := stepD M B2 (keyD M hM B1 B2 hB1 hB2)
  have hcop34 : IsCoprime ((M : ℤ) + 3) ((M : ℤ) + 4) := ⟨-1, 1, by ring⟩
  obtain ⟨H, hH⟩ := hcop34.mul_dvd (hC.trans ⟨2, by ring⟩) hD
  have h24B : 24 * B M = ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * H := by
    linear_combination 24 * hB1 + 12 * ((M : ℤ) + 1) ^ 2 * hB2 + ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) * hH
  have hc : 5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * Apery.S 4 M
      = (M : ℤ) ^ 3 * ((M : ℤ) + 1) * B M := by
    unfold B P Q; exact contig4 M hM
  have h120' : (((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4)) * (120 * Apery.S 4 M)
      = (((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4)) * ((M : ℤ) ^ 3 * ((M : ℤ) + 1) ^ 3 * H) := by
    linear_combination 24 * hc + (M : ℤ) ^ 3 * ((M : ℤ) + 1) * h24B
  have h120 : 120 * Apery.S 4 M = (M : ℤ) ^ 3 * ((M : ℤ) + 1) ^ 3 * H :=
    mul_left_cancel₀ (by positivity) h120'
  -- Step F: `5 ∣ H`
  have h5H : (5 : ℤ) ∣ H := by
    by_cases h5M : (5 : ℤ) ∣ (M : ℤ)
    · have h1 : (5 : ℤ) ∣ ((M : ℤ) + 1) ^ 2 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * H := by
        rw [← h24B]; exact dvd_mul_of_dvd_right (five_dvd_B M hM) 24
      exact (hp.dvd_or_dvd h1).resolve_left (not_five_dvd_prod M h5M)
    · by_cases h5M1 : (5 : ℤ) ∣ (M : ℤ) + 1
      · obtain ⟨t, ht⟩ := h5M1
        have hCeq : (M : ℤ) ^ 2 * B1 = C M :=
          mul_left_cancel₀ (pow_ne_zero 2 (by positivity) : ((M : ℤ) + 1) ^ 2 ≠ 0)
            (by linear_combination I1 M hM - (M : ℤ) ^ 2 * hB1)
        have h1 : (5 : ℤ) ∣ (M : ℤ) ^ 2 * B1 := by rw [hCeq]; exact five_dvd_C M
        have h2 : (5 : ℤ) ∣ B1 :=
          (hp.dvd_or_dvd h1).resolve_left (fun h => h5M (hp.dvd_of_dvd_pow h))
        have h3 : (5 : ℤ) ∣ ((M : ℤ) + 2) * B2 := by
          rw [← hB2]; exact dvd_mul_of_dvd_right h2 2
        have h4 : (5 : ℤ) ∣ B2 :=
          (hp.dvd_or_dvd h3).resolve_left (by rintro ⟨u, hu⟩; omega)
        have h5 : (5 : ℤ) ∣ ((M : ℤ) + 3) * ((M : ℤ) + 4) * H := by
          rw [← hH]; exact dvd_mul_of_dvd_right h4 12
        refine (hp.dvd_or_dvd h5).resolve_left ?_
        intro h6
        rcases hp.dvd_or_dvd h6 with ⟨u, hu⟩ | ⟨u, hu⟩ <;> omega
      · have h1 : (5 : ℤ) ∣ (M : ℤ) ^ 3 * ((M : ℤ) + 1) ^ 3 * H :=
          ⟨24 * Apery.S 4 M, by linear_combination -h120⟩
        rcases hp.dvd_or_dvd h1 with h | h
        · exfalso
          rcases hp.dvd_or_dvd h with h | h
          · exact h5M (hp.dvd_of_dvd_pow h)
          · exact h5M1 (hp.dvd_of_dvd_pow h)
        · exact h
  obtain ⟨H', hH'⟩ := h5H
  refine ⟨H', mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) ?_⟩
  linear_combination h120 + (M : ℤ) ^ 3 * ((M : ℤ) + 1) ^ 3 * hH'

/-! ### Bala's conjecture 2 for `m = 4` -/

theorem bala_conj2_m4 (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 3) ∣ 3 * Apery.S 4 (2 * n) := by
  have h := main4 (2 * n) (by omega)
  push_cast at h
  obtain ⟨D, hD⟩ := h
  refine ⟨D, mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) ?_⟩
  linear_combination hD

/-- Bala's literal statement: `n^3 (2n+1)^2 ∣ 3 S 4 (2n)`. -/
theorem bala_conj2_m4_weak (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 2) ∣ 3 * Apery.S 4 (2 * n) :=
  (show (n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 2 ∣ (n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 from
    ⟨2 * (n : ℤ) + 1, by ring⟩).trans (bala_conj2_m4 n hn)

end Bala357559Glue4

#print axioms Bala357559Glue4.main4
#print axioms Bala357559Glue4.bala_conj2_m4
