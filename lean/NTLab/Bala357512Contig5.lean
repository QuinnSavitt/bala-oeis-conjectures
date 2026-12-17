import NTLab.Apery3

/-!
# Contiguity relation for Bala's fifth moment `U 5 M` (A357512)

We prove, for `M ≥ 1`,

  `144 U₅(M) = P(M) B(M) + Q(M) B(M-1) + R(M) U₁(M)`

with

  `P(M) = -M⁴ (M+1) (68M⁴ + 208M³ + 287M² + 231M + 74)`,
  `Q(M) =  M⁴ (M+1) (4M⁴ + 8M³ + 7M² + 3M − 2)`,
  `R(M) = 96 M³ (M+1)³ (M² + M + 1)`,

where `B` are the Apéry numbers for ζ(3), `U₁(M) = ∑ k G M k` and `U₅(M) = ∑ k⁵ G M k`.

The proof is a Gosper/Zeilberger style telescoping argument over `ℚ`, exactly as in
`NTLab.Bala357559Contig5`: with `g M k = k⁴ Pc(M,k) / (M+k)² · G M k` for an explicit
polynomial `Pc` (certified symbolically in `scripts/a357512_w5_certify.py`, step S1), one has
`g M (k+1) - g M k = r M k` for every `k`, and both boundary terms `g M 0`, `g M (M+1)` vanish.
-/

open Apery3

namespace Bala357512Contig5

/-! ### Ratio lemmas for `G` over `ℤ` (valid for all `k`) -/

/-- Forward shift in `k`. -/
lemma G_succ_k (M k : ℕ) :
    ((k : ℤ) + 1) ^ 4 * G M (k + 1) = ((M : ℤ) - k) ^ 2 * ((M : ℤ) + k + 1) ^ 2 * G M k := by
  have h1 : (M.choose (k + 1) : ℤ) * ((k : ℤ) + 1) = (M.choose k : ℤ) * ((M : ℤ) - k) := by
    rcases le_or_gt k M with hk | hk
    · have h := Nat.choose_succ_right_eq M k
      have e : ((M - k : ℕ) : ℤ) = (M : ℤ) - k := Nat.cast_sub hk
      rw [← e]
      exact_mod_cast h
    · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have h2 : ((M + (k + 1)).choose (k + 1) : ℤ) * ((k : ℤ) + 1)
      = ((M : ℤ) + k + 1) * ((M + k).choose k : ℤ) := by
    -- `(n+1).choose (k+1) * (k+1) = n.choose k * (n+1)` with `n = M + k`
    have h : (M + k + 1).choose (k + 1) * (k + 1) = (M + k).choose k * (M + k + 1) :=
      (Nat.choose_succ_right_eq (M + k + 1) k).trans (Nat.choose_mul_succ_eq (M + k) k).symm
    have e : M + (k + 1) = M + k + 1 := by ring
    rw [e]
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    linear_combination h'
  unfold G
  linear_combination
    (((M + (k + 1)).choose (k + 1) : ℤ) * ((k : ℤ) + 1)) ^ 2
        * ((M.choose (k + 1) : ℤ) * ((k : ℤ) + 1) + (M.choose k : ℤ) * ((M : ℤ) - k)) * h1
      + ((M.choose k : ℤ) * ((M : ℤ) - k)) ^ 2
        * (((M + (k + 1)).choose (k + 1) : ℤ) * ((k : ℤ) + 1)
            + ((M : ℤ) + k + 1) * ((M + k).choose k : ℤ)) * h2

/-- Backward shift in `M`. -/
lemma G_pred_M (M k : ℕ) (hM : 1 ≤ M) :
    ((M : ℤ) + k) ^ 2 * G (M - 1) k = ((M : ℤ) - k) ^ 2 * G M k := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (N.choose k : ℤ) * ((N : ℤ) + 1) = ((N + 1).choose k : ℤ) * ((N : ℤ) + 1 - k) := by
    rcases le_or_gt k (N + 1) with hk | hk
    · have h := Nat.choose_mul_succ_eq N k
      have e : ((N + 1 - k : ℕ) : ℤ) = (N : ℤ) + 1 - k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [← e]
      exact_mod_cast h
    · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have h2 : ((N + k).choose k : ℤ) * ((N : ℤ) + k + 1)
      = ((N + 1 + k).choose k : ℤ) * ((N : ℤ) + 1) := by
    have h := Nat.choose_mul_succ_eq (N + k) k
    have e1 : N + k + 1 = N + 1 + k := by ring
    have e2 : N + 1 + k - k = N + 1 := by omega
    rw [e1, e2] at h
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    linear_combination h'
  unfold G
  push_cast
  linear_combination
    (N.choose k : ℤ) ^ 2
        * (((N + k).choose k : ℤ) * ((N : ℤ) + k + 1) + ((N + 1 + k).choose k : ℤ) * ((N : ℤ) + 1))
        * h2
      + ((N + 1 + k).choose k : ℤ) ^ 2
        * ((N.choose k : ℤ) * ((N : ℤ) + 1) + ((N + 1).choose k : ℤ) * ((N : ℤ) + 1 - k)) * h1

/-- `G M (M+1) = 0`. -/
lemma G_succ_self (M : ℕ) : G M (M + 1) = 0 := by
  simp [G, Nat.choose_succ_self]

/-! ### The Gosper certificate over `ℚ` -/

/-- Polynomial part of the certificate (`Pc` in `scripts/a357512_w5_certify.py`). -/
noncomputable def Pc (M k : ℕ) : ℚ :=
  64 * (M : ℚ) ^ 7 + 48 * (M : ℚ) ^ 6 * k + 216 * (M : ℚ) ^ 6
    + 192 * (M : ℚ) ^ 5 * k + 288 * (M : ℚ) ^ 5
    + 24 * (M : ℚ) ^ 4 * (k : ℚ) ^ 2 + 300 * (M : ℚ) ^ 4 * k + 184 * (M : ℚ) ^ 4
    + 96 * (M : ℚ) ^ 3 * (k : ℚ) ^ 2 + 192 * (M : ℚ) ^ 3 * k + 16 * (M : ℚ) ^ 3
    + 24 * (M : ℚ) ^ 2 * (k : ℚ) ^ 3 + 108 * (M : ℚ) ^ 2 * (k : ℚ) ^ 2
    - 60 * (M : ℚ) ^ 2 * k + 4 * (M : ℚ) ^ 2
    + 96 * (M : ℚ) * (k : ℚ) ^ 3 - 144 * (M : ℚ) * (k : ℚ) ^ 2 + 48 * (M : ℚ) * k
    + 36 * (k : ℚ) ^ 4 - 72 * (k : ℚ) ^ 3 + 36 * (k : ℚ) ^ 2

/-- Certificate term. -/
noncomputable def g (M k : ℕ) : ℚ :=
  (k : ℚ) ^ 4 * Pc M k / ((M : ℚ) + k) ^ 2 * (G M k : ℚ)

/-- `P(M)` over `ℚ`. -/
noncomputable def Pq (M : ℕ) : ℚ :=
  -(M : ℚ) ^ 4 * ((M : ℚ) + 1)
    * (68 * (M : ℚ) ^ 4 + 208 * (M : ℚ) ^ 3 + 287 * (M : ℚ) ^ 2 + 231 * (M : ℚ) + 74)

/-- `Q(M)` over `ℚ`. -/
noncomputable def Qq (M : ℕ) : ℚ :=
  (M : ℚ) ^ 4 * ((M : ℚ) + 1)
    * (4 * (M : ℚ) ^ 4 + 8 * (M : ℚ) ^ 3 + 7 * (M : ℚ) ^ 2 + 3 * (M : ℚ) - 2)

/-- `R(M)` over `ℚ`. -/
noncomputable def Rq (M : ℕ) : ℚ :=
  96 * (M : ℚ) ^ 3 * ((M : ℚ) + 1) ^ 3 * ((M : ℚ) ^ 2 + (M : ℚ) + 1)

/-- Summand of the contiguity relation. -/
noncomputable def r (M k : ℕ) : ℚ :=
  (144 * (k : ℚ) ^ 5 - Pq M - Rq M * k) * (G M k : ℚ) - Qq M * (G (M - 1) k : ℚ)

set_option maxHeartbeats 4000000 in
lemma g_succ_sub (M k : ℕ) (hM : 1 ≤ M) : g M (k + 1) - g M k = r M k := by
  have hMpos : (0 : ℚ) < M := by exact_mod_cast hM
  have hk : ((k : ℚ) + 1) ^ 4 ≠ 0 := by positivity
  have hMk : ((M : ℚ) + k) ^ 2 ≠ 0 := by positivity
  have hMk1 : ((M : ℚ) + k + 1) ^ 2 ≠ 0 := by positivity
  have hk' : (k : ℚ) + 1 ≠ 0 := by positivity
  have hMk' : (M : ℚ) + k ≠ 0 := by positivity
  have hMk1' : (M : ℚ) + k + 1 ≠ 0 := by positivity
  have hMk1'' : (M : ℚ) + (k + 1) ≠ 0 := by positivity
  have e1 : (G M (k + 1) : ℚ)
      = ((M : ℚ) - k) ^ 2 * ((M : ℚ) + k + 1) ^ 2 * (G M k : ℚ) / ((k : ℚ) + 1) ^ 4 := by
    rw [eq_div_iff hk]
    have h := congrArg (Int.cast : ℤ → ℚ) (G_succ_k M k)
    push_cast at h
    linear_combination h
  have e2 : (G (M - 1) k : ℚ) = ((M : ℚ) - k) ^ 2 * (G M k : ℚ) / ((M : ℚ) + k) ^ 2 := by
    rw [eq_div_iff hMk]
    have h := congrArg (Int.cast : ℤ → ℚ) (G_pred_M M k hM)
    push_cast at h
    linear_combination h
  unfold g r Pc Pq Qq Rq
  rw [e1, e2]
  push_cast
  field_simp
  ring

lemma g_zero (M : ℕ) : g M 0 = 0 := by
  simp [g]

lemma g_top (M : ℕ) : g M (M + 1) = 0 := by
  simp [g, G_succ_self]

lemma sum_r (M : ℕ) (hM : 1 ≤ M) : ∑ k ∈ Finset.range (M + 1), r M k = 0 := by
  have h := Finset.sum_range_sub (fun k => g M k) (M + 1)
  simp only [g_top, g_zero, sub_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  exact (g_succ_sub M k hM).symm

/-- The sum of `G (M-1) k` over `k ≤ M` is `B (M-1)` (the `k = M` term vanishes). -/
lemma sum_G_pred (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range (M + 1), (G (M - 1) k : ℚ) = (B (M - 1) : ℚ) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, G_succ_self]
  simp [B]

/-! ### Main theorem -/

theorem contig5 (M : ℕ) (hM : 1 ≤ M) :
    144 * U 5 M
      = (-(M:ℤ)^4 * ((M:ℤ)+1) * (68*(M:ℤ)^4 + 208*(M:ℤ)^3 + 287*(M:ℤ)^2 + 231*(M:ℤ) + 74)) * B M
        + ((M:ℤ)^4 * ((M:ℤ)+1) * (4*(M:ℤ)^4 + 8*(M:ℤ)^3 + 7*(M:ℤ)^2 + 3*(M:ℤ) - 2)) * B (M - 1)
        + (96 * (M:ℤ)^3 * ((M:ℤ)+1)^3 * ((M:ℤ)^2 + (M:ℤ) + 1)) * U 1 M := by
  have hsum := sum_r M hM
  have hsplit : ∑ k ∈ Finset.range (M + 1), r M k
      = 144 * ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 5 * (G M k : ℚ))
        - Pq M * ∑ k ∈ Finset.range (M + 1), (G M k : ℚ)
        - Rq M * ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 1 * (G M k : ℚ))
        - Qq M * ∑ k ∈ Finset.range (M + 1), (G (M - 1) k : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold r
    ring
  have hU5 : (U 5 M : ℚ) = ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 5 * (G M k : ℚ)) := by
    unfold U
    push_cast
    rfl
  have hU1 : (U 1 M : ℚ) = ∑ k ∈ Finset.range (M + 1), ((k : ℚ) ^ 1 * (G M k : ℚ)) := by
    unfold U
    push_cast
    rfl
  have hB : (B M : ℚ) = ∑ k ∈ Finset.range (M + 1), (G M k : ℚ) := by
    unfold B
    push_cast
    rfl
  rw [hsplit, ← hU5, ← hU1, ← hB, sum_G_pred M hM] at hsum
  have h : ((144 * U 5 M : ℤ) : ℚ)
      = (((-(M:ℤ)^4 * ((M:ℤ)+1) * (68*(M:ℤ)^4 + 208*(M:ℤ)^3 + 287*(M:ℤ)^2 + 231*(M:ℤ) + 74)) * B M
        + ((M:ℤ)^4 * ((M:ℤ)+1) * (4*(M:ℤ)^4 + 8*(M:ℤ)^3 + 7*(M:ℤ)^2 + 3*(M:ℤ) - 2)) * B (M - 1)
        + (96 * (M:ℤ)^3 * ((M:ℤ)+1)^3 * ((M:ℤ)^2 + (M:ℤ) + 1)) * U 1 M : ℤ) : ℚ) := by
    push_cast
    unfold Pq Qq Rq at hsum
    linear_combination hsum
  exact_mod_cast h

end Bala357512Contig5

#print axioms Bala357512Contig5.contig5

-- Sanity check (M = 2): 144 * 1188 = P(2)*73 + Q(2)*5 + R(2)*108.
example : 144 * Apery3.U 5 2
    = (-(2:ℤ)^4 * ((2:ℤ)+1) * (68*(2:ℤ)^4 + 208*(2:ℤ)^3 + 287*(2:ℤ)^2 + 231*(2:ℤ) + 74)) * Apery3.B 2
        + ((2:ℤ)^4 * ((2:ℤ)+1) * (4*(2:ℤ)^4 + 8*(2:ℤ)^3 + 7*(2:ℤ)^2 + 3*(2:ℤ) - 2)) * Apery3.B 1
        + (96 * (2:ℤ)^3 * ((2:ℤ)+1)^3 * ((2:ℤ)^2 + (2:ℤ) + 1)) * Apery3.U 1 2 := by
  decide
