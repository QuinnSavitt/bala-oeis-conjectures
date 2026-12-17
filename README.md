# Proofs of Peter Bala's conjectures on OEIS A357559, A357560/A357561, A374606 and A357512

Quinn Savitt (quinnsavitt@gmail.com)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25309164.svg)](https://doi.org/10.5281/zenodo.25309164)

This repository contains write-ups (LaTeX), Lean 4 formalizations and verification scripts
for divisibility conjectures stated by Peter Bala on the following OEIS entries.

| OEIS entry | Conjecture | What is proved here | How it is checked |
|---|---|---|---|
| [A374606](https://oeis.org/A374606) | $p^3 \mid b(n)$ for all primes $p$, $\frac{2p+(p/3)}{3}\le n\le p-1$, where $b(n)=\sum_k\binom nk^2\binom{n+k}k\binom{3n+2k+1}n$ | The full conjecture, all primes (Theorem 2 of `papers/a374606`; $p=2,3$ by direct check) | Written proof. The carry-count step and the transformed identity for $n\le6$ are in Lean. The one classical input not formalized is Whipple's ${}_4F_3$ transformation. |
| [A374605](https://oeis.org/A374605) (companion) | $p^3 \mid a(n)$ for $\lceil\frac{2p+1}3\rceil\le n\le p-1$ | The full conjecture, plus $v_p(a(p-1))=3$ (Theorem 1 of `papers/a374606`) | Same method and the same Lean coverage. A Lean proof of this conjecture was obtained independently in the OEIS Open benchmark (see below). |
| [A357560](https://oeis.org/A357560), [A357561](https://oeis.org/A357561) | $p^4 \mid S_{-m}(p-1)$ for odd $m$, $p>m+4$; $p^3 \mid S_{-m}(p-1)$ for even $m$, $p>m+3$; and the two FORMULA conjectures | All of them, with the exact residue $\frac{2m+5}{m+3}p^3B_{p-3-m} \bmod p^4$ for even $m$ (`papers/a357560`) | Written proof. Numerical certificate in `scripts/a357560_certify.py`. |
| [A357512](https://oeis.org/A357512) | For each $m\ge2$ a finite set of primes $P(m)$ with $n^4\mid u_{2m+1}(n-1)$ for all odd $n$ coprime to $P(m)$, where $u_w(M)=\sum_kk^w\binom Mk^2\binom{M+k}k^2$; Bala lists $P(2),\dots,P(10)$ | The sharp form $M^4(M+1)^4\mid 2\,\mathrm{den}(B_{w-3})\,u_w(M)$ for all odd $w\ge5$ and all $M$, hence the conjecture with $P(m)=\{p \text{ odd}:(p-1)\mid 2m-2\}$ for all odd $n$, prime or composite (Bala's lists, except $P(9)=\{3,5,17\}$); these sets are minimal for $m\le100$ (`papers/a357512`). The existence of some finite $P(m)$ and the prime case were proved earlier by others (see below). | Complete Lean proof of the main theorem and its corollary, and of the prime-case criterion (`NTLab/Bala357512Sharp.lean`, `NTLab/Bala357512T1.lean`). Minimality for $m\le100$ by `scripts/a357512_minimality.py`. |
| [A357559](https://oeis.org/A357559) | Conjectures 1–4 on the moments $S_m(n)=\sum_k(-1)^{n+k}k^m\binom nk\binom{n+k}k^2$ | Conjectures 1 and 4 in full. Conjecture 2 for $m=4,6,8,10$ and conjecture 3 for $m=5,7,9,11$, in sharper forms (`papers/a357559`). Conjectures 2–3 for general $m$ are not proved here; a later preprint by Z. He announces a proof (see below). | $m\le 8$: complete Lean proofs. $m=9,10,11$: a computer-certified finite case analysis (`scripts/a357559_valuation_prover.py`, certificates in `certificates/`). |

## Layout

```
papers/a374606/a374606.{tex,pdf}   A374605 and A374606 (Whipple transformation + carry count)
papers/a357560/a357560.{tex,pdf}   A357560 and A357561 (negative moments of the Apéry numbers)
papers/a357559/a357559.{tex,pdf}   A357559 (moments of the Apéry numbers)
papers/a357512/a357512.{tex,pdf}   A357512 (odd moments of the Apéry numbers for zeta(3), exact exceptional primes)
lean/                        Lean 4 + Mathlib project (library NTLab)
lean/Axioms.lean             prints the axioms used by every headline theorem
scripts/                     Python verification scripts (run from the repository root)
data/                        contiguity relations D_m S_m = P_m A_M + Q_m A_{M-1}, m = 2..12, used by the scripts
certificates/                output of the A357559 valuation prover (m = 5..11) and of the A357560 certificate
```

## Building the Lean proofs

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean v4.34.0) and the Mathlib
version (v4.34.0) are pinned in `lean/lean-toolchain` and `lean/lakefile.toml`.

```
cd lean
lake exe cache get        # download the prebuilt Mathlib
lake build                # builds NTLab (the m = 8 file alone takes 45-80 minutes)
lake env lean Axioms.lean # every line should read [propext, Classical.choice, Quot.sound]
```

The library contains no `sorry`. The headline theorems are:

- A357559, in namespace `Bala357559` (file `NTLab/Bala357559.lean`):
  - `bala_conj1`, `bala_conj4`
  - `bala_conj2_m4`, `bala_conj2_m6`, `bala_conj2_m8`
  - `bala_conj3_m5`, `bala_conj3_m7`
  - the sharp all-$M$ forms `main3` … `main8`, `main5_even` and `main7_even`
- A374605: `NTLab.Bala374605.term_val`, `term_padicValRat`, `a_eq_rhs_small`
- A374606: `NTLab.Bala374606.term_valB`, `term_padicValRatB`, `b_eq_rhsB_small`
- A357512, in namespace `Bala357512Sharp` (file `NTLab/Bala357512Sharp.lean`):
  - `bala_exact`, `bala_exact_mirror` (Bala's conjecture with the explicit sets $P(m)$)
  - `sharp_fourth`, `cube_odd`, `cube_all`, `cube_even` (the main theorem), and the $p$-local forms
    `nonexc_fourth`, `exc_fourth`, `two_fourth`
  - `bala_a357512'` (the original $m=2$ statement)
  - the prime case: `Bala357512T1.T1`, `Bala357512T1.T1_cor`, `Apery3.three_pow_four_dvd_iff`

Several of the A357559 files were generated by scripts in `scripts/` rather than written by hand:
- `Bala357559Contig6..8.lean`, by `a357559_contig_gen.py`
- `Bala357559Val5..8.lean`, by `a357559_lean_valglue_gen.py`

Lean checks them like any other file. The generators are included so that the files can be reproduced.

## Running the scripts

Python 3 with `sympy`, run from the repository root. For example:

```
python scripts/a374605_proof_check.py 100 300       # identities (A),(B) for n <= 100; termwise valuations for p < 300
python scripts/a357560_certify.py                   # Theorem N residues for p < 120, m <= 10
python scripts/a357559_valuation_prover.py 9 --cert --check
python scripts/a357512_sharp_proof_check.py 70 25      # every step of the A357512 proof, exactly, M <= 70, odd w <= 25
python scripts/a357512_minimality.py 100            # every prime of P(m) is needed, m <= 100
```

### Independent re-check of the A357559 certificates (m = 6..11)

`scripts/independent/` contains a second implementation, written separately from the prover:
- `check_cert.py` checks the Gosper certificates symbolically.
- `chain_indep.py` re-derives the chain-identity cofactors by a different method and compares them with the prover's.
- `verify_cert.py` re-proves every residue-class bound in a certificate file with its own code.

To re-run every prover case, compare it with `certificates/`, and run all independent checks:

```
bash scripts/independent/run_all_checks.sh python
```

## Independent review

Aside from personal review, before release, each paper was checked by separate AI reviewer agents, independent of the ones that helped draft it, whose
task was to break it. They re-derived the proofs and tested every identity, congruence and valuation claim with their
own code:
- A374605/6: all primes p < 400, about 10^6 terms.
- A357560/1: all m <= 20 and primes p < 500.
- A357559: every hand proof for m <= 5, the reflection and prime-case theorems, and Theorem A numerically for
  M <= 400 (m <= 5) and M <= 1500 (m = 6..11).
- A357512 (December 2026): two reviewers. One re-derived every step and re-checked the theorem, the corollary and
  the minimality witnesses with its own code (M <= 60, w <= 25; m <= 100). It found a gap in the minimality argument,
  which was fixed by using prime-power witnesses. The other checked every Lean statement against the paper and printed
  the axioms of all headline theorems.

They also audited the valuation prover's soundness argument.

## Prior and related work

- **A374605.** A Lean proof of Bala's conjecture was obtained independently in the OEIS Open benchmark
  (T. Adamczewski, arXiv:2608.11941; results in `epoch-research/LeanOpenProblems-results`).
  As far as we know, the A374606 conjecture had no proof when this repository was created
  (3 November 2026).
- **Dates and other proofs.** The papers here were completed on 3 November 2026, in a private repository, which was
  made public on 28 November 2026 at 01:35 UTC. We know of the following other proofs, which we have not checked
  (times are UTC).
  - Posted before this repository was public:
    - W. Li, Lean proofs of A357559 conjectures 1 and 4 (Palomar registry, PALOMAR-2026-11-16-000022, 16 November 2026).
    - `lefttosolve2/open-math-agents`, Lean proofs of the odd-$m$ conjecture for A357560/A357561 and of the two FORMULA
      conjectures (pull requests #16048 and #16078, opened 28 November 2026 at 00:30 and 00:32 UTC).
  - Posted after this repository was public:
    - `lefttosolve2/open-math-agents`, Lean proofs of A357559 conjecture 4 (#34542) and of the A374606 conjecture
      (#47949), both opened later on 28 November 2026.
    - Z. He, *Positive and inverse moments of signed Apéry sums*
      ([doi:10.5281/zenodo.24670060](https://doi.org/10.5281/zenodo.24670060), 30 November 2026), a preprint announcing
      A357559 conjectures 2 and 3 for all $m$, and the A357560 conjectures for even and odd $m$.
- **A357560/A357561.** The proof uses the same mechanism as the 2026 work on the sister family
  [A357513](https://oeis.org/A357513):
  - the base case, proved by AlphaProof (M. Firsching, Jan 2026);
  - O. Kutal, Jul 2026, with a Lean proof;
  - Chen, Wang and Feng, *Mathematics* (MDPI), 2026.

  The method is not new; the contribution is a proof of the A357560/A357561 conjectures, with the exact
  residue modulo $p^4$ for even $m$.
- **A357512 and A357510.** Bala's A357510 conjecture, the A357512 conjecture for $m=2$ (all $n$ coprime to 6), and an
  exact criterion at prime $n$ for every $m$ were proved earlier in the GitHub repository `rbajaj5/a183068-supercongruence`
  (July–August 2026). A Lean proof of the general existence statement, with a larger, non-minimal set $P(m)$, was merged in
  `lefttosolve2/open-math-agents` (pull request #61519, 29 November 2026). What is new in `papers/a357512` is the sharp
  theorem for composite $n$ and every $m$, with the exact sets $P(m)$ and their minimality for $m\le100$. Its proof and
  Lean formalization were completed on 9 November 2026 in the author's private working files and first made public with
  the paper in December 2026.

## How this work was done

The author chose the problems, directed the work, and reviewed and verified the results. An AI system (Anthropic's
Claude) served as a research assistant. It explored and developed the proof strategies, ran the computer
experiments, assisted in drafting the write-ups, and wrote much of the Lean and Python code; the author wrote the rest.

Every result was therefore checked independently of the process that produced it: the formalized cases by Lean, the
computer-certified cases by the separately written programs in `scripts/independent/`, and all of it through the
review described above.

The author takes full responsibility for the correctness of everything in this repository. No AI system is an author
of this work.

## License

The papers (`papers/`) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see
`papers/LICENSE.md`. The Lean development, scripts, data and certificates are licensed under the Apache License
2.0; see `LICENSE`.
