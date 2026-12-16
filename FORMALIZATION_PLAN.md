# Plan for the complete formalization of Theorem 1.1

Status file for the Lean development.  Updated 2026-12-15 (third update, after stages 1 to 6).

**State: Theorem 1.1 is proved in Lean under two explicit hypotheses, `BrunTitchmarsh C` and
`DirichletDivergence` (`mainTheorem_of_hypotheses`, file `Main.lean`).  Chebyshev's bound is proved.
What remains is stage 7 for those two hypotheses.**

## Architecture

The paper proves the theorem with real-variable estimates (`L = log X`, `Z = X^(η²)`, dyadic
blocks `(X, 2X]`).  The formalization follows the same proof, but in a discrete form that uses
only `ℕ` and `ℚ`:

* integers `n ∈ [1, N]` are counted directly (no dyadic blocks);
* all parameters are natural numbers (`Z`, `κ`, `Y₁`, `Y₂`, `Θ`, `Ω`, `β`, `γ`, `R₁`, `R₂`, `W`,
  `μ`, `K`), and `log₂ N` is `Nat.log 2 N`;
* each proposition is proved for parameters satisfying explicit inequalities between integers;
  the choice of parameters for large `N` is a separate, final step;
* the classical inputs are `Prop`-valued definitions; one is proved, two are explicit
  hypotheses of the final theorems:

  | Hypothesis | Statement | Used in | How to discharge |
  |---|---|---|---|
  | `ChebyshevDyadic` | `#{t < p ≤ 2t prime} · log₂ t ≤ 2t` for all `t` | (G3), (G4) | **proved** (`chebyshevDyadic`): `∏_{t<p≤2t} p ∣ C(2t, t) ≤ 4^t` |
  | `BrunTitchmarsh C` | `#{p ≤ y prime, p ≡ a (M)} · φ(M) · log₂ y ≤ C·y` for `gcd(a, M) = 1`, `M⁴ ≤ y` | Prop. 6.2 | Selberg sieve; Mathlib has `Mathlib/NumberTheory/SelbergSieve.lean` (definitions and the fundamental inequality), not the Brun–Titchmarsh corollary; Pollack's `amicable-numbers-lean` has `ProgressionSieve.lean` (Lean 4.35, MIT/Apache) to port |
  | `DirichletDivergence` | for `q ≥ 1` and `B`, a finite set of primes `ℓ ≡ -1 (mod q)` with `∑ 1/ℓ ≥ B` | small primes | from Mathlib's `PrimesInAP.lean` (see the plan for stage 7 below) |

## Conditions (G1) to (G4) in integer form (`IsGood Z Y₁ Y₂ Θ Ω n`, file `Choice.lean`)

* (G1) no prime `p ≥ Z` with `p² ∣ n`;
* (G2) `Θ ≤ ∏ (primes ≥ Z dividing n)`;
* (G3) no prime factor of `n` in `[Y₁, Y₂]`;
* (G4) no prime `q ≥ Z` of `n` and set `S` of other primes `≥ Z` of `n` with `q < Ω·∏S` and
  `∏S < Ω·q`.

## Stages

| Stage | Content | File | Status |
|---|---|---|---|
| 0 | combinatorial core (area lemma, slopes, selection, reductions) | `Basic`, `Slopes`, `Area`, `Counting`, `Selection`, `Reductions` | done (first delivery) |
| 1 | Prop. 6.1, counting for primes `r ≥ R₁` given a factorization | `LargePrimes.lean` | **done** |
| 2 | Lemma 5.1 for finite sets, Prop. 5.3 (choice of `A`), Prop. 6.1 for good integers | `SelectionFinset.lean`, `Choice.lean`, `Sums.lean`, `PropLarge.lean` | **done** |
| 3 | Lemma 4.1, counting of the failures of (G1) to (G4) | `Exceptional.lean` | **done** (no analytic input; (G4) under a hypothesis `∑ 1/q ≤ ε`) |
| 4 | Prop. 6.2, primes `K < r < R₁`, under `BrunTitchmarsh C` | `MediumPrimes.lean` | **done** |
| 5 | Chebyshev's bound (proved) and sums of `1/p`, assembly of the tail bound, choice of parameters, Theorem 1.3 under `BrunTitchmarsh C` | `Chebyshev.lean`, `Tail.lean`, `Parameters.lean` | **done** |
| 6 | small primes (Lemma 2.4(ii), Legendre's sieve) and Theorem 1.1 under `BrunTitchmarsh C` and `DirichletDivergence` | `SmallPrimes.lean`, `Main.lean` | **done** |
| 7a | Chebyshev's bound in dyadic intervals | `Chebyshev.lean` (`chebyshevDyadic`) | **done** |
| 7b | `DirichletDivergence` from Mathlib's `PrimesInAP.lean` | | pending |
| 7c | `BrunTitchmarsh C` (Selberg sieve) | | pending |

## Differences from the paper (all are simplifications of the counting, not of the idea)

1. `r ≤ R₂` from `r² ≤ s(n) ≤ n·log₂ n` (`Sums.lean`), with `R₂ = ⌊√(N·log₂ N)⌋`.
2. (G2): no Mertens.  `μ · #{n ≤ N : Z-smooth part of n > Z^μ} ≤ 4N + 4Z`, because the product of
   those smooth parts divides `N!`, is `Z`-smooth, and so divides `(Z!)^(4(⌊N/Z⌋+1))` by
   Legendre's formula (`card_smoothPart_gt_le`).
3. (G4): no Mertens product.  `∑_R ⌊N/R⌋ ≤ 2^κ·N` over squarefree `Z`-rough `R ≤ N`, by counting
   for each `x ≤ N` its squarefree `Z`-rough divisors (at most `2^κ`); the sum over the primes
   `q` near `R` is the hypothesis `hε` of `card_not_g4_le`, to be supplied from `ChebyshevDyadic`.
4. Prop. 6.2: any prime `P ≥ Z` of `n` is used (not the largest); the class of `P` modulo
   `r²/gcd(s(m), r²)`; `gcd(s(m), r²) ≤ gcd(m, r²)`; `∑_m gcd(m, r²)/m ≤ 3(log₂ N + 1)`.
5. Small primes: Legendre's sieve by induction on the set of primes instead of the Chinese
   remainder theorem (`abs_card_unsifted_sub_le`).

## Choice of parameters (file `Parameters.lean`)

For `m ≥ 8` (`η = 1/m`), `ℓ = log₂ N`, `ζ = ⌊ℓ/m²⌋`, `b = ℓ + 1`, `u = ζ·m`:

`Z = 2^ζ`, `κ = 2m²`, `μ = W = m`, `Θ = ⌊N/(Z^m·m)⌋`, `β = m·b`, `γ = 2m·b²`,
`R₁ = 2κγ = 8m³b²`, `Ω = 2κβγ = 8m⁴b³`, `R₂ = ⌊√(N·ℓ)⌋`, `Y₁ = 2^(⌊ℓ/2⌋ − 2u)`,
`Y₂ = 2^(⌊ℓ/2⌋ + u)`.

Result (`tail_bound`): `#{n ≤ N : r² ∣ s(n) for some prime r > K} ≤ (80/m + 12·C·m²/K)·N` for
`N ≥ N₀(m, K)`; then `m ≈ K^(1/3)` gives `TailEstimate`, and `m = 640·M`,
`K = 96·C·M·m² + 8M + 2` give the main theorem.

"`N` large" enters only through `(a(ζ+1))^e ≤ 2^(ζ/c)` for `ζ ≥ 2ec·2aec`
(`pow_le_two_pow_div`).

## Plan for stage 7

**7b, Dirichlet.**  Target: `DirichletDivergence`, that is, for `q ≥ 1` the sum of `1/ℓ` over the
primes `ℓ ≡ -1 (mod q)` is unbounded.  Mathlib gives, for a unit `a : ZMod q`,
`LSeries_residueClass_lower_bound : ∃ C, ∀ x ∈ (1, 2], φ(q)⁻¹/(x-1) - C ≤ ∑' n, residueClass a n / n^x`
and `summable_residueClass_non_primes_div`.  Proposed argument, with no integrals: let
`F(x) = ∑_{p ≡ a} (log p)/p^x` and `H(x) = ∑_{p ≡ a} p^(-x)`.  From `t^(y-x) ≥ 1 + (y-x)·log t`
one gets `H(x) - H(y) ≥ (y-x)·F(y)` for `1 < x < y`.  With `x_k = 1 + 2^(-k)`:
`H(x_{k+1}) - H(x_k) ≥ 2^(-k-1)·F(x_k) ≥ c/2 - C'·2^(-k-1)`, so `H(x_J) ≥ J·c/2 - C''`.  If
`∑ 1/ℓ` were bounded by `T`, then `H(x) ≤ T` for all `x > 1`, a contradiction.

**7c, Brun–Titchmarsh.**  Target: `BrunTitchmarsh C` for some `C` (the statement allows any
constant, and only moduli `M ≤ y^(1/4)`).  Route: Selberg's `Λ²` sieve for the integers
`n ≤ y`, `n ≡ a (mod M)`, sifted by the primes `p ≤ z`, `p ∤ M`, with `z = y^(1/4)`; main term
`y / (M·S)` with `S = ∑_{d ≤ z, (d, M) = 1} μ²(d)/φ(d) ≥ (φ(M)/M)·log z`; remainder `≤ z²`.
Sources to port: Mathlib's `SelbergSieve.lean` (setup), PrimeNumberTheoremAnd's sieve files, or
`ProgressionSieve.lean` of Pollack's `amicable-numbers-lean` (which proves
`primeCount N q a ≤ 2N/(φ(q) log z) + 3z(1 + log z)³`).

## Build notes

* Lean 4.37.0, Mathlib v4.37.0 compiled from source in the working container (no cache reachable).
* Extra Mathlib modules needed beyond the first delivery: `Mathlib.Data.Nat.Choose.Factorization`,
  `Mathlib.Data.Nat.Totient`, `Mathlib.Data.Nat.ModEq` (built); for stage 7,
  `Mathlib.NumberTheory.LSeries.PrimesInAP` (large: about 2600 modules) and
  `Mathlib.NumberTheory.SelbergSieve`.
