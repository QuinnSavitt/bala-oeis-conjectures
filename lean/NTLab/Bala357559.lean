import NTLab.Apery
import NTLab.Bala357559Contig
import NTLab.Bala357559Rec
import NTLab.Bala357559Lucas
import NTLab.Bala357559Glue
import NTLab.Bala357559Contig3
import NTLab.Bala357559Glue3
import NTLab.Bala357559Contig4
import NTLab.Bala357559Glue4
import NTLab.Bala357559Contig5
import NTLab.Bala357559Val5
import NTLab.Bala357559Val6
import NTLab.Bala357559Val7
import NTLab.Bala357559Val8

/-!
# OEIS A357559, Bala's conjecture 1 (2022): `n^2 (2n+1)^2 ∣ S_2(2n)`

`S m M = ∑_{k=0}^{M} (-1)^(M+k) k^m C(M,k) C(M+k,k)^2` are Bala's moments of the Apéry numbers
`A M = S 0 M` (A005258). Peter Bala conjectured that `n^2 (2n+1)^2` divides `S 2 (2n)` for all `n ≥ 1`.

Proof (see `papers/a357559/a357559.tex`):
* `Bala357559Contig.contig2`: the contiguity relation `5(M+2) S_2(M) = M^2 [(13M+7) A_M + (M-1) A_{M-1}]`
  (Gosper certificate, telescoping);
* `apery_rec`: Apéry's recurrence `(n+1)^2 A_{n+1} = (11n^2+11n+3) A_n + n^2 A_{n-1}` (Zeilberger certificate);
* `Apery.two_A_modEq`: `2 A_n ≡ A_{n-1} (mod 5)`, via the Lucas congruence `Apery.A_lucas` for the Apéry numbers;
* `Bala357559Glue.conj1`: the arithmetic glue.
-/

namespace Bala357559

open Apery

/-- Sharper form: `M^2 ∣ 2 S_2(M)` for every `M ≥ 1`. -/
theorem Msq_dvd_two_S2 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 2) ∣ 2 * S 2 M :=
  Bala357559Glue.Msq_dvd_two_S2 contig2 apery_rec (fun n hn => Apery.two_A_modEq apery_rec n hn) M hM

/-- `(M+1)^2 ∣ S_2(M)` for every `M`. -/
theorem Msucc_sq_dvd_S2 (M : ℕ) : (((M : ℤ) + 1) ^ 2) ∣ S 2 M :=
  Bala357559Glue.Msucc_sq_dvd_S2 M

/-- **Bala's conjecture 1 for A357559**: `n^2 (2n+1)^2 ∣ S_2(2n)` for all `n ≥ 1`. -/
theorem bala_conj1 (n : ℕ) (hn : 1 ≤ n) : ((n : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 2) ∣ S 2 (2 * n) :=
  Bala357559Glue.conj1 contig2 apery_rec (fun n hn => Apery.two_A_modEq apery_rec n hn) n hn

/-- Lucas congruence for the Apéry numbers A005258 (any odd prime). -/
theorem A_lucas (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ℕ) (hb : b < p) :
    A (p * a + b) ≡ A a * A b [ZMOD p] :=
  Apery.A_lucas p hp2 a b hb

-- sanity: S 2 2 = 126 = 1^2 * 3^2 * 14
example : (1 : ℤ) ^ 2 * (2 * 1 + 1) ^ 2 ∣ S 2 2 := bala_conj1 1 le_rfl


/-! ## Bala's conjecture 4 (the `m = 3` moment) -/

/-- Sharp form: `M^2 (M+1)^3 ∣ 6 S_3(M)` for every `M ≥ 1`. -/
theorem main3 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 3) ∣ 6 * S 3 M :=
  Bala357559Glue3.main3 contig3 M hM

/-- `(M+1)^3 ∣ 2 S_3(M)` for every `M ≥ 1`. -/
theorem Msucc_cube_dvd_two_S3 (M : ℕ) (hM : 1 ≤ M) : (((M : ℤ) + 1) ^ 3) ∣ 2 * S 3 M :=
  Bala357559Glue3.Msucc_cube_dvd_two_S3 contig3 M hM

/-- **Bala's conjecture 4 for A357559**: `n^2 (2n+1)^3 ∣ 3 S_3(2n)` for all `n ≥ 1`. -/
theorem bala_conj4 (n : ℕ) (hn : 1 ≤ n) : ((n : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 3) ∣ 3 * S 3 (2 * n) :=
  Bala357559Glue3.bala_conj4 contig3 n hn

/-! ## Bala's conjecture 2 at `m = 4` -/

/-- Sharp form: `M^3 (M+1)^3 ∣ 24 S_4(M)` for every `M ≥ 1`. -/
theorem main4 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 3 * ((M : ℤ) + 1) ^ 3) ∣ 24 * S 4 M :=
  Bala357559Glue4.main4 M hM

/-- `n^3 (2n+1)^3 ∣ 3 S_4(2n)` (one factor `2n+1` more than Bala's statement). -/
theorem bala_conj2_m4_sharp (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 3) ∣ 3 * S 4 (2 * n) :=
  Bala357559Glue4.bala_conj2_m4 n hn

/-- **Bala's conjecture 2 for A357559 at `m = 4`** (`C_4 = 3`): `n^3 (2n+1)^2 ∣ 3 S_4(2n)`. -/
theorem bala_conj2_m4 (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 2) ∣ 3 * S 4 (2 * n) :=
  Bala357559Glue4.bala_conj2_m4_weak n hn

/-- The `m = 5` contiguity relation (certificate), for the `m = 5` glue. -/
theorem contig5' (M : ℕ) (hM : 1 ≤ M) :
    5 * ((M : ℤ) + 2) * ((M : ℤ) + 3) * ((M : ℤ) + 4) * ((M : ℤ) + 5) * S 5 M
      = (M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 2 * ((55 * (M : ℤ) ^ 5 + 160 * (M : ℤ) ^ 4 + 260 * (M : ℤ) ^ 3 + 125 * (M : ℤ) ^ 2 + 3 * M - 12) * A M
          + (5 * (M : ℤ) ^ 5 + 10 * (M : ℤ) ^ 4 + 15 * (M : ℤ) ^ 3 + M - 4) * A (M - 1)) :=
  contig5 M hM

#print axioms bala_conj2_m4
#print axioms main4

/-! ## Bala's conjecture 3 at `m = 5`
The arithmetic glue `Bala357559Val5` is machine generated from the valuation certificate
(`scripts/a357559_lean_valglue_gen.py 5`). -/

/-- Sharp form: `M^2 (M+1)^4 ∣ 120 S_5(M)` for every `M ≥ 1`. -/
theorem main5 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 4) ∣ 120 * S 5 M :=
  Bala357559Val5.main5 M hM

/-- Even `M`: `M^2 (M+1)^4 ∣ 30 S_5(M)`. -/
theorem main5_even (M : ℕ) (hM : 1 ≤ M) (hev : M % 2 = 0) :
    ((M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 4) ∣ 30 * S 5 M :=
  Bala357559Val5.main5_even M hM hev

/-- **Bala's conjecture 3 for A357559 at `m = 5`** (`C_5 = 15`): `n^2 (2n+1)^4 ∣ 15 S_5(2n)`. -/
theorem bala_conj3_m5 (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 4) ∣ 15 * S 5 (2 * n) :=
  Bala357559Val5.bala_m5 n hn

#print axioms bala_conj3_m5
#print axioms main5

/-! ## Bala's conjecture 2 at `m = 6`: contiguity `contig6` and glue `Bala357559Val6`, both machine generated
(`scripts/a357559_contig_gen.py 6`, `scripts/a357559_lean_valglue_gen.py 6`). -/

/-- Sharp form: `M^3 (M+1)^3 ∣ 120 S_6(M)` for every `M ≥ 1`. -/
theorem main6 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 3 * ((M : ℤ) + 1) ^ 3) ∣ 120 * S 6 M :=
  Bala357559Val6.main6 M hM

/-- `n^3 (2n+1)^3 ∣ 15 S_6(2n)`. -/
theorem bala_conj2_m6_sharp (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 3) ∣ 15 * S 6 (2 * n) :=
  Bala357559Val6.bala_m6 n hn

/-- **Bala's conjecture 2 for A357559 at `m = 6`** (`C_6 = 15`): `n^3 (2n+1)^2 ∣ 15 S_6(2n)`. -/
theorem bala_conj2_m6 (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 2) ∣ 15 * S 6 (2 * n) :=
  (show (n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 2 ∣ (n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 from
    ⟨2 * (n : ℤ) + 1, by ring⟩).trans (bala_conj2_m6_sharp n hn)

#print axioms bala_conj2_m6

/-! ## Bala's conjecture 3 at `m = 7`: `contig7` and `Bala357559Val7`, both machine generated. -/

/-- Sharp form: `M^2 (M+1)^4 ∣ 840 S_7(M)` for every `M ≥ 1`; for even `M` the constant `210` suffices. -/
theorem main7 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 4) ∣ 840 * S 7 M :=
  Bala357559Val7.main7 M hM

theorem main7_even (M : ℕ) (hM : 1 ≤ M) (hev : M % 2 = 0) :
    ((M : ℤ) ^ 2 * ((M : ℤ) + 1) ^ 4) ∣ 210 * S 7 M :=
  Bala357559Val7.main7_even M hM hev

/-- **Bala's conjecture 3 for A357559 at `m = 7`** (`C_7 = 105`): `n^2 (2n+1)^4 ∣ 105 S_7(2n)`. -/
theorem bala_conj3_m7 (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 4) ∣ 105 * S 7 (2 * n) :=
  Bala357559Val7.bala_m7 n hn

#print axioms bala_conj3_m7

/-! ## Bala's conjecture 2 at `m = 8`: `contig8` and `Bala357559Val8`, both machine generated
(`Val8` is 8343 lines, 211 residue classes; built in 2609 s on 2026-11-01). -/

/-- Sharp form: `M^3 (M+1)^3 ∣ 168 S_8(M)` for every `M ≥ 1` (`168 = 8·3·7`, the prime 5 is not needed). -/
theorem main8 (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) ^ 3 * ((M : ℤ) + 1) ^ 3) ∣ 168 * S 8 M :=
  Bala357559Val8.main8 M hM

/-- `n^3 (2n+1)^3 ∣ 21 S_8(2n)`. -/
theorem bala_conj2_m8_sharp (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 3) ∣ 21 * S 8 (2 * n) :=
  Bala357559Val8.bala_m8 n hn

/-- **Bala's conjecture 2 for A357559 at `m = 8`** (`C_8 = 105`): `n^3 (2n+1)^2 ∣ 105 S_8(2n)`; we get it with `21`. -/
theorem bala_conj2_m8 (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 2) ∣ 105 * S 8 (2 * n) :=
  (show (n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 2 ∣ (n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 from
    ⟨2 * (n : ℤ) + 1, by ring⟩).trans
    ((bala_conj2_m8_sharp n hn).trans ⟨5, by ring⟩)

#print axioms bala_conj2_m8

end Bala357559
