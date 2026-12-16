# Powerfree sums of proper divisors: the squarefree and cubefree cases

Manuscript and Lean 4 development (`PowerfreeAliquot`).

* Paper: [`paper/powerfree-aliquot.pdf`](paper/powerfree-aliquot.pdf), with its LaTeX source.
  The same version is on Hexagon as [hexagon:2612.03049v1](https://hexagonmath.org/2612.03049v1).
* Author: Joaquín Paz Marchese.  [Authorship](#authorship) says how the proof was found and who
  wrote what.

The paper proves that, for almost all `n`, the powerful part of `s(n) = σ(n) - n` equals the
powerful part of `n`.  This gives, for every `k ≥ 2`, the conjecture of Pollack and Singha Roy
(Colloq. Math. 168 (2022), 287-295): outside a set of density zero, `n` is `k`-free if and only if
`s(n)` is `k`-free.  Pollack and Singha Roy proved it for `k ≥ 4`.  The cases `k = 2` and `k = 3`
are the new ones here; we are not aware of earlier work settling them.

**Status (16 December 2026).**  No human expert has refereed the argument.  The main theorem is
machine-checked in Lean 4 relative to two classical theorems, as described below.

## Scope: what is and what is not machine-checked

**The main theorem is machine-checked relative to two classical theorems, which enter as explicit
hypotheses and are not proved here.**

```
theorem mainTheorem_of_hypotheses {C : ℕ} :
    BrunTitchmarsh C → DirichletDivergence → MainTheorem                     -- Theorem 1.1
theorem conjecture_of_hypotheses {C : ℕ} :
    BrunTitchmarsh C → DirichletDivergence → ∀ k, 2 ≤ k → PollackSinghaRoyConjecture k
                                                                             -- Corollary 1.2
theorem tailEstimate_of_brunTitchmarsh {C : ℕ} :
    BrunTitchmarsh C → TailEstimate                                          -- Theorem 1.3
```

The two hypotheses are definitions of propositions (`Prop`), not axioms:

* `BrunTitchmarsh C` (`MediumPrimes.lean`): for `gcd(a, M) = 1` and `M⁴ ≤ y`,
  `#{p ≤ y prime : p ≡ a (mod M)} · φ(M) · ⌊log₂ y⌋ ≤ C · y`.
  This follows, with `C = 4`, from the Brun–Titchmarsh inequality in the form of Montgomery and
  Vaughan, `π(y; M, a) ≤ 2y / (φ(M) log(y/M))`.
* `DirichletDivergence` (`SmallPrimes.lean`): for every `q ≥ 1` and `B` there is a finite set of
  primes `ℓ` with `q ∣ ℓ + 1` and `∑ 1/ℓ ≥ B`.  This is Dirichlet's theorem on primes in
  arithmetic progressions, for the class `-1 (mod q)`, in its quantitative form.

Everything else is proved from the axioms of Lean and Mathlib: the area argument, the choice of
`A`, the exceptional set, Chebyshev's bound for primes in dyadic intervals, Legendre's sieve for
the small primes, the choice of parameters and all the passages "for `N` large".

| Paper | Formal theorem | File | Hypotheses |
|---|---|---|---|
| Lemma 2.1 (`s(n) ≤ n log n`, with `log₂`) | `sigma_one_le_mul_log`, `s_le_mul_log` | `Sums.lean` | none |
| Lemma 2.2 (Mertens) | not needed; replaced by `chebyshevDyadic`, `sum_inv_primes_Icc_le`, `sum_inv_nearPrimes_le` | `Chebyshev.lean` | none |
| Lemma 2.3 (Brun–Titchmarsh) | **hypothesis** `BrunTitchmarsh C` | `MediumPrimes.lean` | |
| Lemma 2.4(i) | `pow_dvd_s_iff`, `factorization_s_eq` | `Reductions.lean`, `Main.lean` | none |
| Lemma 2.4(ii) | `abs_card_unsifted_sub_le`, `card_no_exact_prime_le`; Dirichlet is the **hypothesis** `DirichletDivergence` | `SmallPrimes.lean` | none |
| Lemma 3.1, congruence (1) | `s_mul_of_coprime`, `det_dvd_of_dvd` | `Basic.lean` | none |
| Lemma 3.2 (distinct slopes) | `eq_of_mul_sigma_eq`, `eq_of_mul_s_eq` | `Slopes.lean` | none |
| Lemma 3.3 (area lemma) | `det_le_G_sub`, `card_le_of_det` | `Area.lean` | none |
| Proposition 3.4 | `card_mul_sq_le` | `Counting.lean` | none |
| Lemma 4.1 (exceptional set) | `card_le_of_sq_dvd`, `card_not_g2_le`, `card_not_g3_le`, `card_not_g4_le` | `LargePrimes.lean`, `Exceptional.lean` | none |
| Lemma 5.1 (two-step selection) | `exists_selection`, `exists_selection_finset` | `Selection.lean`, `SelectionFinset.lean` | none |
| Lemma 5.2 (thinness) | `s_mul_succ_le`, `s_mul_le_two_mul` | `Reductions.lean` | none |
| Proposition 5.3 (choice of `A`) | `exists_factorization` | `Choice.lean` | none |
| Proposition 6.1 (primes `r ≥ R₁`) | `card_large_primes_le`, `card_good_large_primes_le` | `LargePrimes.lean`, `PropLarge.lean` | none |
| Proposition 6.2 (primes `K < r < R₁`) | `card_medium_primes_le` | `MediumPrimes.lean` | `BrunTitchmarsh C` |
| Proposition 6.3 | `card_tailSet_le`, `tail_bound` | `Tail.lean`, `Parameters.lean` | `BrunTitchmarsh C` |
| Theorem 1.3 | `tailEstimate_of_brunTitchmarsh` | `Parameters.lean` | `BrunTitchmarsh C` |
| Theorem 1.1 | `mainTheorem_of_hypotheses` | `Main.lean` | `BrunTitchmarsh C`, `DirichletDivergence` |
| Corollary 1.2 | `conjecture_of_mainTheorem`, `conjecture_of_hypotheses` | `Corollary.lean`, `Main.lean` | as Theorem 1.1 |

The second statement of Corollary 1.2 (the density `1/ζ(k)` of the `n` with `s(n)` `k`-free) is
not formalized.

## How the formal proof differs from the paper

The formal proof has the same structure and the same new ingredients as the paper (the area
lemma, the two-step selection, the conditions (G1) to (G4), the split into small, intermediate and
large primes).  It is written with integers and rationals only, and some counting steps are done
differently:

* integers `n ≤ N` are counted directly, not in dyadic blocks `(X, 2X]`; `log₂ N` is `Nat.log 2 N`;
* the parameters are integers: `Z = 2^ζ` with `ζ = ⌊log₂ N / m²⌋` plays the role of `X^(η²)` with
  `η = 1/m`; `β = m·b`, `γ = 2m·b²`, `Ω = 8m⁴b³` with `b = log₂ N + 1` play the roles of `L⁸`,
  `L⁶`, `L¹⁶` (see the header of `Parameters.lean`);
* (G2): Mertens' theorem is replaced by a comparison of the `Z`-smooth part of `N!` with a power
  of `Z!`, through Legendre's formula (`card_smoothPart_gt_le`);
* (G3), (G4): Mertens' theorem is replaced by Chebyshev's bound in dyadic intervals, which is
  proved here from `∏_{t<p≤2t} p ∣ C(2t, t)`; in (G4) the sum over `R` is bounded by counting the
  squarefree `Z`-rough divisors of each integer (at most `2^κ`);
* Proposition 6.2: any prime `P ≥ Z` of `n` is used instead of the largest prime factor;
* Lemma 2.4(ii): Legendre's sieve by induction on the set of primes replaces the Chinese
  remainder theorem;
* the constants are different: `tail_bound` gives `(80/m + 12·C·m²/K)·N`, and Theorem 1.3 is
  obtained with the constant `512 + 8·(80 + 12C)³` in place of `168³`.

## Definitions to read

A formal proof certifies that the formal statements follow from the axioms.  It does not certify
that the statements say what the paper says.  The definitions are short:

* `PowerfreeAliquot.s n = ∑ d ∈ n.properDivisors, d` (`Basic.lean`);
* `σ` is Mathlib's `ArithmeticFunction.sigma 1`;
* `IsPowerFree`, `powerfulPart`, `mainExceptions`, `conjectureExceptions`, `tailSet`,
  `MainTheorem`, `PollackSinghaRoyConjecture`, `TailEstimate` (`Statements.lean`);
* `BrunTitchmarsh` (`MediumPrimes.lean`) and `DirichletDivergence` (`SmallPrimes.lean`).

"Density zero" is stated with natural numbers: for every `M ≥ 1` there is `N₀` such that
`M · #(E ∩ [1, N]) ≤ N` for all `N ≥ N₀`.

## What remains to be done

Discharging the two hypotheses.

* Dirichlet.  Mathlib `v4.37.0` proves Dirichlet's theorem in
  `Mathlib/NumberTheory/LSeries/PrimesInAP.lean`: infinitely many primes in each reduced residue
  class, and the non-summability of `Λ(n)/n` over the primes of the class.  `DirichletDivergence`
  is the corresponding statement for `1/ℓ`; it has to be derived from the lower bound for the
  L-series in that file (`LSeries_residueClass_lower_bound`).
* Brun–Titchmarsh.  Mathlib has the setup of Selberg's sieve
  (`Mathlib/NumberTheory/SelbergSieve.lean`) but not the inequality.  It has been formalized
  outside Mathlib (PrimeNumberTheoremAnd, and the sieve files of Pollack's
  `amicable-numbers-lean`), for an earlier version of Lean.

See `FORMALIZATION_PLAN.md`.

## Building

* Lean `4.37.0` (see `lean-toolchain`), Mathlib tag `v4.37.0`
  (commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, see `lake-manifest.json`).

```
lake exe cache get               # optional: downloads compiled Mathlib
lake build
python3 scripts/check_axioms.py  # axiom audit
```

`lake build` compiles `PowerfreeAliquot/Audit.lean`, which prints the axioms used by the theorems
of the table.  The expected output is in `verification/build_and_axioms.log`.
`scripts/check_axioms.py` elaborates that file again and fails unless every report lists only the
three standard axioms.  The workflow `.github/workflows/lean.yml` runs the build and the audit on
every push.

## Repository layout

| Path | Contents |
|---|---|
| `paper/` | The manuscript: PDF and LaTeX source |
| `PowerfreeAliquot.lean`, `PowerfreeAliquot/` | The Lean development: 22 files and the root file that imports them |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Lake project, pinned to Lean 4.37.0 and Mathlib `v4.37.0` |
| `scripts/check_axioms.py` | Axiom audit |
| `verification/` | Records of the checks that were run, and hashes |
| `FORMALIZATION_PLAN.md` | State of the formalization and plan for the two remaining hypotheses |
| `CITATION.cff` | How to cite |

## Verification records (`verification/`)

All checks were run on the sources in this directory.

1. `build_and_axioms.log`: output of `lake build` from a clean build directory.  No theorem
   depends on any axiom other than `propext`, `Classical.choice`, `Quot.sound`.  The sources
   contain no `sorry`, no `axiom`, no `native_decide`.
2. `leanchecker.log`: `lake env leanchecker <modules>`, run on all 23 modules (the 22 files of
   `PowerfreeAliquot/` and the root file), replays the compiled declarations through the Lean
   kernel; exit code 0.
3. `nanoda_output.txt`, `nanoda_config.json`: the theorems of the table, the formal statements,
   the two hypotheses, and all the declarations they depend on were exported with
   `lean4export 3.1.0` and checked with the independent type checker `nanoda 0.4.31`, permitting
   only the three axioms above.  The output ends with the number of declarations checked and
   "no errors", and it prints the main statements back as the checker read them.
4. `SHA256SUMS`: hashes of the sources, of the records and of the paper.

## Authorship

The proof formalized here was found by an AI system (OpenAI's GPT-6.3 Astra), in the course of the
author's research on aliquot sequences and working from his questions and intuitions about them;
the paper's statement of AI usage says who did what.  The Lean code in this directory was written by Claude (Anthropic, model Claude
Fable 5.2) at the request of Joaquín Paz Marchese, the author of the paper and the responsible
maintainer.

## How to cite

See `CITATION.cff`.  The manuscript is on Hexagon as hexagon:2612.03049v1,
<https://hexagonmath.org/2612.03049v1>.  It is not peer reviewed; please cite it as a manuscript,
with its Hexagon identifier and version.

## License

Copyright 2026 Joaquín Paz Marchese.

The Lean development and the scripts are released under the Apache License, Version 2.0; see
`LICENSE`.  The manuscript in `paper/` is not covered by that license.
