import NTLab.Apery3WRec

/-!
# Core divisibility engine for the Apéry moments `U w M`

With `G M k = C(M,k)^2 C(M+k,k)^2`, `U w M = ∑_{k ≤ M} k^w G M k`, `N = M (M+1)` and
`σ_j(k) = ∑_{i ≤ k} i^j`, we prove:

* `core_cube`: if `D σ_s(k) = k (k+1) γ_k` for `k ≤ M`, then `(M+1)^3 ∣ D U (s+2) M` and
  `M^3 ∣ D U (s+2) M`;
* `core_fourth`: if moreover `D σ_{e+1}(k) = k^2 (k+1)^2 α_k` and `D σ_e(k) = k (k+1) β_k`
  for `k ≤ M`, then `(M+1)^4 ∣ D U (e+3) M` and `M^4 ∣ D U (e+3) M`;
* `local_cube`, `local_fourth`: the `p`-local versions.

The proof sums the first-order contiguity relation `G_succ_k` against suitable weights
(summation by parts), using the integer `Q M k = k G M k / (k+1)`.
-/

open Apery3 Finset Bala357512Contig5

namespace Bala357512Core

/-! ### Binomial facts -/

lemma succ_dvd_k_mul_choose (M k : ℕ) :
    ((M : ℤ) + 1) ∣ (k : ℤ) * ((M + k).choose k : ℤ) := by
  rcases k with _ | j
  · simp
  · have h := Nat.choose_succ_right_eq (M + (j + 1)) j
    rw [show M + (j + 1) - j = M + 1 by omega] at h
    have h' : (((M + (j + 1)).choose (j + 1) : ℕ) : ℤ) * ((j : ℤ) + 1)
        = (((M + (j + 1)).choose j : ℕ) : ℤ) * ((M : ℤ) + 1) := by exact_mod_cast h
    refine ⟨((M + (j + 1)).choose j : ℤ), ?_⟩
    push_cast
    linear_combination h'

lemma self_dvd_k_mul_choose (M k : ℕ) :
    (M : ℤ) ∣ (k : ℤ) * (M.choose k : ℤ) := by
  rcases k with _ | j
  · simp
  rcases M with _ | m
  · simp
  · have h : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq m j
    have h' : ((m : ℤ) + 1) * (m.choose j : ℤ)
        = ((m + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast h
    refine ⟨(m.choose j : ℤ), ?_⟩
    push_cast
    linear_combination -h'

/-- (F1), first half. -/
lemma F1_succ (M k : ℕ) : ((M : ℤ) + 1) ^ 2 ∣ (k : ℤ) ^ 2 * G M k := by
  obtain ⟨c, hc⟩ := succ_dvd_k_mul_choose M k
  refine ⟨c ^ 2 * (M.choose k : ℤ) ^ 2, ?_⟩
  unfold G
  linear_combination ((k : ℤ) * ((M + k).choose k : ℤ) + ((M : ℤ) + 1) * c)
    * (M.choose k : ℤ) ^ 2 * hc

/-- (F1), second half. -/
lemma F1_self (M k : ℕ) : (M : ℤ) ^ 2 ∣ (k : ℤ) ^ 2 * G M k := by
  obtain ⟨c, hc⟩ := self_dvd_k_mul_choose M k
  refine ⟨c ^ 2 * ((M + k).choose k : ℤ) ^ 2, ?_⟩
  unfold G
  linear_combination ((k : ℤ) * (M.choose k : ℤ) + (M : ℤ) * c)
    * ((M + k).choose k : ℤ) ^ 2 * hc

/-- The integer `k * G M k / (k + 1)`. -/
def Q (M k : ℕ) : ℤ :=
  (k : ℤ) * (M.choose k : ℤ) * ((M + k).choose k : ℤ) * ((M + k).choose (2 * k) : ℤ)
    * (catalan k : ℤ)

lemma choose_mul_choose (M k : ℕ) :
    (M + k).choose (2 * k) * (2 * k).choose k = (M + k).choose k * M.choose k := by
  have h := Nat.choose_mul (n := M + k) (k := 2 * k) (s := k) (by omega)
  rw [Nat.add_sub_cancel, show 2 * k - k = k by omega] at h
  exact h

/-- (F2): `(k+1) * Q M k = k * G M k`. -/
lemma succ_mul_Q (M k : ℕ) : ((k : ℤ) + 1) * Q M k = (k : ℤ) * G M k := by
  have h1 : ((k : ℤ) + 1) * (catalan k : ℤ) = ((2 * k).choose k : ℤ) := by
    have h := succ_mul_catalan_eq_centralBinom k
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  have h2 : ((M + k).choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)
      = ((M + k).choose k : ℤ) * (M.choose k : ℤ) := by
    exact_mod_cast choose_mul_choose M k
  unfold Q G
  linear_combination (k : ℤ) * (M.choose k : ℤ) * ((M + k).choose k : ℤ)
      * ((M + k).choose (2 * k) : ℤ) * h1
    + (k : ℤ) * (M.choose k : ℤ) * ((M + k).choose k : ℤ) * h2

/-- (F2): `(M+1) ∣ Q M k`. -/
lemma succ_dvd_Q (M k : ℕ) : ((M : ℤ) + 1) ∣ Q M k := by
  obtain ⟨c, hc⟩ := succ_dvd_k_mul_choose M k
  refine ⟨c * (M.choose k : ℤ) * ((M + k).choose (2 * k) : ℤ) * (catalan k : ℤ), ?_⟩
  unfold Q
  linear_combination (M.choose k : ℤ) * ((M + k).choose (2 * k) : ℤ) * (catalan k : ℤ) * hc

/-- (F2): `M ∣ Q M k`. -/
lemma self_dvd_Q (M k : ℕ) : (M : ℤ) ∣ Q M k := by
  obtain ⟨c, hc⟩ := self_dvd_k_mul_choose M k
  refine ⟨c * ((M + k).choose k : ℤ) * ((M + k).choose (2 * k) : ℤ) * (catalan k : ℤ), ?_⟩
  unfold Q
  linear_combination ((M + k).choose k : ℤ) * ((M + k).choose (2 * k) : ℤ)
    * (catalan k : ℤ) * hc

/-! ### The key termwise identity and the weighted sum `W` -/

/-- `k (k+1)^3 G_{k+1} = (k^3 (k+1) - 2 N k^2) G_k + N^2 Q_k` with `N = M (M+1)`. -/
lemma key_term (M k : ℕ) :
    (k : ℤ) * ((k : ℤ) + 1) ^ 3 * G M (k + 1)
      = ((k : ℤ) ^ 3 * ((k : ℤ) + 1) - 2 * ((M : ℤ) * (M + 1)) * (k : ℤ) ^ 2) * G M k
        + ((M : ℤ) * (M + 1)) ^ 2 * Q M k := by
  have h1 := G_succ_k M k
  have h2 := succ_mul_Q M k
  have hk : ((k : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination (k : ℤ) * h1 - ((M : ℤ) * (M + 1)) ^ 2 * h2

/-- `W M γ = ∑_{k ≤ M} γ_k k (k+1) (k^2 G_k - (k+1)^2 G_{k+1})`
(equal to `∑_k k^2 (k (k+1) γ_k - (k-1) k γ_{k-1}) G_k` after summation by parts). -/
def W (M : ℕ) (γ : ℕ → ℤ) : ℤ :=
  ∑ k ∈ range (M + 1), γ k * ((k : ℤ) * ((k : ℤ) + 1))
    * ((k : ℤ) ^ 2 * G M k - ((k : ℤ) + 1) ^ 2 * G M (k + 1))

/-- Lemma T2. -/
lemma W_eq (M : ℕ) (γ : ℕ → ℤ) :
    W M γ = 2 * ((M : ℤ) * (M + 1)) * ∑ k ∈ range (M + 1), γ k * ((k : ℤ) ^ 2 * G M k)
      - ((M : ℤ) * (M + 1)) ^ 2 * ∑ k ∈ range (M + 1), γ k * Q M k := by
  unfold W
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (-γ k) * key_term M k

lemma W_dvd (M : ℕ) (γ : ℕ → ℤ) :
    ((M : ℤ) + 1) ^ 3 ∣ W M γ ∧ (M : ℤ) ^ 3 ∣ W M γ := by
  rw [W_eq]
  have a1 : ((M : ℤ) + 1) ^ 2 ∣ ∑ k ∈ range (M + 1), γ k * ((k : ℤ) ^ 2 * G M k) :=
    Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (F1_succ M k) _
  have a2 : (M : ℤ) ^ 2 ∣ ∑ k ∈ range (M + 1), γ k * ((k : ℤ) ^ 2 * G M k) :=
    Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (F1_self M k) _
  have b1 : ((M : ℤ) + 1) ∣ ∑ k ∈ range (M + 1), γ k * Q M k :=
    Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (succ_dvd_Q M k) _
  have b2 : (M : ℤ) ∣ ∑ k ∈ range (M + 1), γ k * Q M k :=
    Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (self_dvd_Q M k) _
  obtain ⟨x1, hx1⟩ := a1
  obtain ⟨x2, hx2⟩ := a2
  obtain ⟨y1, hy1⟩ := b1
  obtain ⟨y2, hy2⟩ := b2
  constructor
  · refine ⟨2 * (M : ℤ) * x1 - (M : ℤ) ^ 2 * y1, ?_⟩
    linear_combination 2 * ((M : ℤ) * (M + 1)) * hx1 - ((M : ℤ) * (M + 1)) ^ 2 * hy1
  · refine ⟨2 * ((M : ℤ) + 1) * x2 - ((M : ℤ) + 1) ^ 2 * y2, ?_⟩
    linear_combination 2 * ((M : ℤ) * (M + 1)) * hx2 - ((M : ℤ) * (M + 1)) ^ 2 * hy2

/-! ### Summation by parts -/

lemma by_parts (a h : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), a k * (h k - h (k + 1))
      = a 0 * h 0 - a n * h (n + 1) + ∑ k ∈ range n, (a (k + 1) - a k) * h (k + 1) := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), ih, Finset.sum_range_succ _ n]
    ring

lemma parts_G (M : ℕ) (a : ℕ → ℤ) :
    ∑ k ∈ range (M + 1), a k * ((k : ℤ) ^ 2 * G M k - ((k : ℤ) + 1) ^ 2 * G M (k + 1))
      = ∑ k ∈ range M, (a (k + 1) - a k) * (((k : ℤ) + 1) ^ 2 * G M (k + 1)) := by
  have h := by_parts a (fun k => (k : ℤ) ^ 2 * G M k) M
  simp only [Nat.cast_add, Nat.cast_one, G_succ_self, mul_zero, Nat.cast_zero] at h
  linear_combination h

lemma sum_diff_U (M t : ℕ) (D : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k, k < M → a (k + 1) - a k = D * ((k : ℤ) + 1) ^ t) :
    ∑ k ∈ range M, (a (k + 1) - a k) * (((k : ℤ) + 1) ^ 2 * G M (k + 1))
      = D * U (t + 2) M := by
  have hU : U (t + 2) M = ∑ k ∈ range M, ((k : ℤ) + 1) ^ (t + 2) * G M (k + 1) := by
    unfold U
    rw [Finset.sum_range_succ']
    simp
  rw [hU, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ha k (Finset.mem_range.mp hk)]
  ring

/-! ### The core theorems -/

theorem core_cube (s M : ℕ) (D : ℤ) (γ : ℕ → ℤ)
    (hγ : ∀ k ≤ M, D * ∑ i ∈ range (k + 1), (i : ℤ) ^ s = (k : ℤ) * (k + 1) * γ k) :
    ((M : ℤ) + 1) ^ 3 ∣ D * U (s + 2) M ∧ (M : ℤ) ^ 3 ∣ D * U (s + 2) M := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ → ℤ, ∀ k, a k = D * ∑ i ∈ range (k + 1), (i : ℤ) ^ s :=
    ⟨_, fun _ => rfl⟩
  have ha : ∀ k, k < M → a (k + 1) - a k = D * ((k : ℤ) + 1) ^ s := by
    intro k _
    rw [ha_def, ha_def, Finset.sum_range_succ _ (k + 1)]
    push_cast
    ring
  have h1 := sum_diff_U M s D a ha
  have h2 := parts_G M a
  have h3 : ∑ k ∈ range (M + 1),
      a k * ((k : ℤ) ^ 2 * G M k - ((k : ℤ) + 1) ^ 2 * G M (k + 1)) = W M γ := by
    unfold W
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ M := by have := Finset.mem_range.mp hk; omega
    rw [ha_def, hγ k hk']
    ring
  have h4 : D * U (s + 2) M = W M γ := by linear_combination h3 - h2 - h1
  rw [h4]
  exact W_dvd M γ

theorem core_fourth (e M : ℕ) (D : ℤ) (α β : ℕ → ℤ)
    (hα : ∀ k ≤ M, D * ∑ i ∈ range (k + 1), (i : ℤ) ^ (e + 1) = (k : ℤ) ^ 2 * (k + 1) ^ 2 * α k)
    (hβ : ∀ k ≤ M, D * ∑ i ∈ range (k + 1), (i : ℤ) ^ e = (k : ℤ) * (k + 1) * β k) :
    ((M : ℤ) + 1) ^ 4 ∣ D * U (e + 3) M ∧ (M : ℤ) ^ 4 ∣ D * U (e + 3) M := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ → ℤ, ∀ k, a k = D * ∑ i ∈ range (k + 1), (i : ℤ) ^ (e + 1) :=
    ⟨_, fun _ => rfl⟩
  have ha : ∀ k, k < M → a (k + 1) - a k = D * ((k : ℤ) + 1) ^ (e + 1) := by
    intro k _
    rw [ha_def, ha_def, Finset.sum_range_succ _ (k + 1)]
    push_cast
    ring
  have h1 : ∑ k ∈ range M, (a (k + 1) - a k) * (((k : ℤ) + 1) ^ 2 * G M (k + 1))
      = D * U (e + 3) M := sum_diff_U M (e + 1) D a ha
  have h2 := parts_G M a
  obtain ⟨X, hX_def⟩ : ∃ X : ℤ,
      X = ∑ k ∈ range (M + 1), (k : ℤ) ^ 3 * ((k : ℤ) + 1) * α k * G M k := ⟨_, rfl⟩
  obtain ⟨Y, hY_def⟩ : ∃ Y : ℤ,
      Y = ∑ k ∈ range (M + 1), α k * ((k : ℤ) ^ 2 * G M k) := ⟨_, rfl⟩
  -- Step 1
  have h3 : ∑ k ∈ range (M + 1),
      a k * ((k : ℤ) ^ 2 * G M k - ((k : ℤ) + 1) ^ 2 * G M (k + 1))
      = 2 * ((M : ℤ) * (M + 1)) * X - ((M : ℤ) * (M + 1)) ^ 2 * Y := by
    rw [hX_def, hY_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ M := by have := Finset.mem_range.mp hk; omega
    rw [ha_def, hα k hk']
    linear_combination (-(k : ℤ) ^ 2 * α k) * G_succ_k M k
  have hDU : D * U (e + 3) M = 2 * ((M : ℤ) * (M + 1)) * X - ((M : ℤ) * (M + 1)) ^ 2 * Y := by
    linear_combination h3 - h2 - h1
  -- Step 2
  obtain ⟨γ, hγ_def⟩ : ∃ γ : ℕ → ℤ, ∀ k, γ k = β k - (k : ℤ) * α k := ⟨_, fun _ => rfl⟩
  obtain ⟨a', ha'_def⟩ : ∃ a' : ℕ → ℤ, ∀ k, a' k = γ k * ((k : ℤ) * ((k : ℤ) + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hW1 : W M γ = ∑ k ∈ range (M + 1),
      a' k * ((k : ℤ) ^ 2 * G M k - ((k : ℤ) + 1) ^ 2 * G M (k + 1)) := by
    unfold W
    apply Finset.sum_congr rfl
    intro k _
    rw [ha'_def]
  have hX1 : X = ∑ k ∈ range M,
      ((k : ℤ) + 1) ^ 3 * ((k : ℤ) + 2) * α (k + 1) * G M (k + 1) := by
    rw [hX_def, Finset.sum_range_succ']
    have h0 : ((0 : ℕ) : ℤ) ^ 3 * (((0 : ℕ) : ℤ) + 1) * α 0 * G M 0 = 0 := by simp
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  have hXW : X = W M γ := by
    rw [hW1, parts_G M a', hX1]
    apply Finset.sum_congr rfl
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    have hαj := hα (k + 1) (by omega)
    have hβj := hβ (k + 1) (by omega)
    have hαk := hα k (by omega)
    have hβk := hβ k (by omega)
    rw [Finset.sum_range_succ _ (k + 1)] at hαj hβj
    push_cast at hαj hβj
    have hdiff : a' (k + 1) - a' k = ((k : ℤ) + 1) * ((k : ℤ) + 2) * α (k + 1) := by
      rw [ha'_def, ha'_def, hγ_def, hγ_def]
      push_cast
      have hne : ((k : ℤ) + 1) * ((k : ℤ) + 2) ≠ 0 := by positivity
      have key : ((k : ℤ) + 1) * ((k : ℤ) + 2)
          * ((β (k + 1) - ((k : ℤ) + 1) * α (k + 1)) * (((k : ℤ) + 1) * ((k : ℤ) + 1 + 1))
              - (β k - (k : ℤ) * α k) * ((k : ℤ) * ((k : ℤ) + 1))
              - ((k : ℤ) + 1) * ((k : ℤ) + 2) * α (k + 1)) = 0 := by
        linear_combination (-(((k : ℤ) + 1) * ((k : ℤ) + 2))) * hβj + ((k : ℤ) + 2) * hαj
          + ((k : ℤ) + 2) * ((k : ℤ) + 1) * hβk - ((k : ℤ) + 2) * hαk
      have key2 := (mul_eq_zero.mp key).resolve_left hne
      linear_combination key2
    rw [hdiff]
    ring
  -- Step 3
  obtain ⟨hX3, hX3'⟩ := W_dvd M γ
  rw [← hXW] at hX3 hX3'
  have hY2 : ((M : ℤ) + 1) ^ 2 ∣ Y := by
    rw [hY_def]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (F1_succ M k) _
  have hY2' : (M : ℤ) ^ 2 ∣ Y := by
    rw [hY_def]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (F1_self M k) _
  obtain ⟨x1, hx1⟩ := hX3
  obtain ⟨x2, hx2⟩ := hX3'
  obtain ⟨y1, hy1⟩ := hY2
  obtain ⟨y2, hy2⟩ := hY2'
  rw [hDU]
  constructor
  · refine ⟨2 * (M : ℤ) * x1 - (M : ℤ) ^ 2 * y1, ?_⟩
    linear_combination 2 * ((M : ℤ) * (M + 1)) * hx1 - ((M : ℤ) * (M + 1)) ^ 2 * hy1
  · refine ⟨2 * ((M : ℤ) + 1) * x2 - ((M : ℤ) + 1) ^ 2 * y2, ?_⟩
    linear_combination 2 * ((M : ℤ) * (M + 1)) * hx2 - ((M : ℤ) * (M + 1)) ^ 2 * hy2

/-! ### The `p`-local versions -/

lemma eq_zero_of_forall_pow_dvd (p : ℕ) (hp : 1 < p) (z : ℤ)
    (h : ∀ b : ℕ, (p : ℤ) ^ b ∣ z) : z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h z.natAbs)
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self hp

/-- If `p^(m b) ∣ z` whenever `p^b ∣ k` or `p^b ∣ k+1`, and the prime-to-`p` parts of `k`, `k+1`
divide `T`, then `(k (k+1))^m ∣ z T^4` (for `1 ≤ m ≤ 2`). -/
lemma local_dvd (p : ℕ) (hp : p.Prime) (T k : ℕ)
    (hT : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ordCompl[p] j ∣ T)
    (z : ℤ) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (hz : ∀ b : ℕ, (p ^ b ∣ k ∨ p ^ b ∣ k + 1) → (p : ℤ) ^ (m * b) ∣ z) :
    ((k : ℤ) * ((k : ℤ) + 1)) ^ m ∣ z * (T : ℤ) ^ 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz0 : z = 0 := by
      apply eq_zero_of_forall_pow_dvd p hp.one_lt
      intro b
      have h := hz b (Or.inl (dvd_zero _))
      exact (pow_dvd_pow _ (Nat.le_mul_of_pos_left b hm1)).trans h
    rw [hz0]
    simp
  · obtain ⟨b1, k1, hk_eq, hk1T⟩ : ∃ b1 k1, k = p ^ b1 * k1 ∧ k1 ∣ T :=
      ⟨k.factorization p, ordCompl[p] k, (Nat.ordProj_mul_ordCompl_eq_self k p).symm,
        hT k hk (by omega)⟩
    obtain ⟨b2, k2, hk2_eq, hk2T⟩ : ∃ b2 k2, k + 1 = p ^ b2 * k2 ∧ k2 ∣ T :=
      ⟨(k + 1).factorization p, ordCompl[p] (k + 1),
        (Nat.ordProj_mul_ordCompl_eq_self (k + 1) p).symm, hT (k + 1) (by omega) le_rfl⟩
    have hb : b1 = 0 ∨ b2 = 0 := by
      by_contra hcon
      rw [not_or] at hcon
      have h1 : p ∣ k := (dvd_pow_self p hcon.1).trans ⟨k1, hk_eq⟩
      have h2 : p ∣ k + 1 := (dvd_pow_self p hcon.2).trans ⟨k2, hk2_eq⟩
      have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
    have hpz : (p : ℤ) ^ (m * b1) * (p : ℤ) ^ (m * b2) ∣ z := by
      rcases hb with h0 | h0
      · have h := hz b2 (Or.inr ⟨k2, hk2_eq⟩)
        rw [h0, mul_zero, pow_zero, one_mul]
        exact h
      · have h := hz b1 (Or.inl ⟨k1, hk_eq⟩)
        rw [h0, mul_zero, pow_zero, mul_one]
        exact h
    have hkT : ((k1 : ℤ) * (k2 : ℤ)) ^ m ∣ (T : ℤ) ^ 4 := by
      have h1 : (k1 : ℤ) ∣ (T : ℤ) := Int.natCast_dvd_natCast.mpr hk1T
      have h2 : (k2 : ℤ) ∣ (T : ℤ) := Int.natCast_dvd_natCast.mpr hk2T
      have h3 : ((k1 : ℤ) * (k2 : ℤ)) ^ m ∣ ((T : ℤ) * (T : ℤ)) ^ m :=
        pow_dvd_pow_of_dvd (mul_dvd_mul h1 h2) m
      refine h3.trans ?_
      rw [← pow_two, ← pow_mul]
      exact pow_dvd_pow _ (by omega)
    have hkz : (k : ℤ) = (p : ℤ) ^ b1 * k1 := by exact_mod_cast hk_eq
    have hk2z : (k : ℤ) + 1 = (p : ℤ) ^ b2 * k2 := by exact_mod_cast hk2_eq
    have hprod : ((k : ℤ) * ((k : ℤ) + 1)) ^ m
        = ((p : ℤ) ^ (m * b1) * (p : ℤ) ^ (m * b2)) * ((k1 : ℤ) * (k2 : ℤ)) ^ m := by
      rw [hk2z, hkz]
      ring
    rw [hprod]
    exact mul_dvd_mul hpz hkT

/-- The prime-to-`p` part `T` of `(M+1)!` absorbs the prime-to-`p` parts of all `j ≤ M+1`. -/
lemma ordCompl_factorial (p M k : ℕ) (hkM : k ≤ M) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ k + 1) :
    ordCompl[p] j ∣ ordCompl[p] (M + 1).factorial :=
  Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.dvd_factorial hj1 (by omega)) p

theorem local_fourth (p : ℕ) (hp : p.Prime) (c : ℕ) (e M : ℕ)
    (hA : ∀ k b : ℕ, (p ^ b ∣ k ∨ p ^ b ∣ k + 1) →
        (p : ℤ) ^ (2 * b) ∣ (c : ℤ) * ∑ i ∈ range (k + 1), (i : ℤ) ^ (e + 1))
    (hB : ∀ k b : ℕ, (p ^ b ∣ k ∨ p ^ b ∣ k + 1) →
        (p : ℤ) ^ b ∣ (c : ℤ) * ∑ i ∈ range (k + 1), (i : ℤ) ^ e)
    (a : ℕ) :
    (p ^ a ∣ M + 1 → (p : ℤ) ^ (4 * a) ∣ (c : ℤ) * U (e + 3) M) ∧
    (p ^ a ∣ M → (p : ℤ) ^ (4 * a) ∣ (c : ℤ) * U (e + 3) M) := by
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ, T = ordCompl[p] (M + 1).factorial := ⟨_, rfl⟩
  have hTcop : Nat.Coprime p T := by
    rw [hT_def]
    exact Nat.coprime_ordCompl hp (Nat.factorial_ne_zero _)
  have hTdvd : ∀ k, k ≤ M → ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ordCompl[p] j ∣ T := by
    intro k hk j hj1 hj
    rw [hT_def]
    exact ordCompl_factorial p M k hk j hj1 hj
  have hαex : ∀ k, ∃ x : ℤ, k ≤ M →
      (c : ℤ) * (T : ℤ) ^ 4 * ∑ i ∈ range (k + 1), (i : ℤ) ^ (e + 1)
        = (k : ℤ) ^ 2 * (k + 1) ^ 2 * x := by
    intro k
    by_cases hk : k ≤ M
    · obtain ⟨x, hx⟩ := local_dvd p hp T k (hTdvd k hk) _ 2 (by norm_num) le_rfl
        (fun b hb => hA k b hb)
      exact ⟨x, fun _ => by linear_combination hx⟩
    · exact ⟨0, fun h => absurd h hk⟩
  have hβex : ∀ k, ∃ x : ℤ, k ≤ M →
      (c : ℤ) * (T : ℤ) ^ 4 * ∑ i ∈ range (k + 1), (i : ℤ) ^ e
        = (k : ℤ) * (k + 1) * x := by
    intro k
    by_cases hk : k ≤ M
    · obtain ⟨x, hx⟩ := local_dvd p hp T k (hTdvd k hk) _ 1 le_rfl (by norm_num)
        (fun b hb => by rw [one_mul]; exact hB k b hb)
      exact ⟨x, fun _ => by linear_combination hx⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose α hα using hαex
  choose β hβ using hβex
  have hcore := core_fourth e M ((c : ℤ) * (T : ℤ) ^ 4) α β (fun k hk => hα k hk)
    (fun k hk => hβ k hk)
  have hcopZ : ∀ n : ℕ, IsCoprime ((p : ℤ) ^ n) ((T : ℤ) ^ 4) :=
    fun n => (Nat.isCoprime_iff_coprime.mpr hTcop).pow
  have hcomm : (c : ℤ) * (T : ℤ) ^ 4 * U (e + 3) M = (c : ℤ) * U (e + 3) M * (T : ℤ) ^ 4 := by
    ring
  rw [hcomm] at hcore
  constructor
  · intro hpa
    have h0 : (p : ℤ) ^ a ∣ (M : ℤ) + 1 := by exact_mod_cast hpa
    have h1 : (p : ℤ) ^ (4 * a) ∣ ((M : ℤ) + 1) ^ 4 := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd h0 4
    exact (hcopZ _).dvd_of_dvd_mul_right (h1.trans hcore.1)
  · intro hpa
    have h0 : (p : ℤ) ^ a ∣ (M : ℤ) := by exact_mod_cast hpa
    have h1 : (p : ℤ) ^ (4 * a) ∣ (M : ℤ) ^ 4 := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd h0 4
    exact (hcopZ _).dvd_of_dvd_mul_right (h1.trans hcore.2)

theorem local_cube (p : ℕ) (hp : p.Prime) (c : ℕ) (s M : ℕ)
    (hB : ∀ k b : ℕ, (p ^ b ∣ k ∨ p ^ b ∣ k + 1) →
        (p : ℤ) ^ b ∣ (c : ℤ) * ∑ i ∈ range (k + 1), (i : ℤ) ^ s)
    (a : ℕ) :
    (p ^ a ∣ M + 1 → (p : ℤ) ^ (3 * a) ∣ (c : ℤ) * U (s + 2) M) ∧
    (p ^ a ∣ M → (p : ℤ) ^ (3 * a) ∣ (c : ℤ) * U (s + 2) M) := by
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ, T = ordCompl[p] (M + 1).factorial := ⟨_, rfl⟩
  have hTcop : Nat.Coprime p T := by
    rw [hT_def]
    exact Nat.coprime_ordCompl hp (Nat.factorial_ne_zero _)
  have hTdvd : ∀ k, k ≤ M → ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ordCompl[p] j ∣ T := by
    intro k hk j hj1 hj
    rw [hT_def]
    exact ordCompl_factorial p M k hk j hj1 hj
  have hγex : ∀ k, ∃ x : ℤ, k ≤ M →
      (c : ℤ) * (T : ℤ) ^ 4 * ∑ i ∈ range (k + 1), (i : ℤ) ^ s
        = (k : ℤ) * (k + 1) * x := by
    intro k
    by_cases hk : k ≤ M
    · obtain ⟨x, hx⟩ := local_dvd p hp T k (hTdvd k hk) _ 1 le_rfl (by norm_num)
        (fun b hb => by rw [one_mul]; exact hB k b hb)
      exact ⟨x, fun _ => by linear_combination hx⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose γ hγ using hγex
  have hcore := core_cube s M ((c : ℤ) * (T : ℤ) ^ 4) γ (fun k hk => hγ k hk)
  have hcopZ : ∀ n : ℕ, IsCoprime ((p : ℤ) ^ n) ((T : ℤ) ^ 4) :=
    fun n => (Nat.isCoprime_iff_coprime.mpr hTcop).pow
  have hcomm : (c : ℤ) * (T : ℤ) ^ 4 * U (s + 2) M = (c : ℤ) * U (s + 2) M * (T : ℤ) ^ 4 := by
    ring
  rw [hcomm] at hcore
  constructor
  · intro hpa
    have h0 : (p : ℤ) ^ a ∣ (M : ℤ) + 1 := by exact_mod_cast hpa
    have h1 : (p : ℤ) ^ (3 * a) ∣ ((M : ℤ) + 1) ^ 3 := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd h0 3
    exact (hcopZ _).dvd_of_dvd_mul_right (h1.trans hcore.1)
  · intro hpa
    have h0 : (p : ℤ) ^ a ∣ (M : ℤ) := by exact_mod_cast hpa
    have h1 : (p : ℤ) ^ (3 * a) ∣ (M : ℤ) ^ 3 := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd h0 3
    exact (hcopZ _).dvd_of_dvd_mul_right (h1.trans hcore.2)

end Bala357512Core

#print axioms Bala357512Core.core_cube
#print axioms Bala357512Core.core_fourth
#print axioms Bala357512Core.local_cube
#print axioms Bala357512Core.local_fourth
