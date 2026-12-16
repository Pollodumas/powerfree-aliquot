/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Formal statements of the main results

This file contains only definitions: it records, in Lean 4 with Mathlib, the exact statements of
the main results of the paper, so that a reader can check that the formal statements mean what
they should.

"Density zero" is stated with natural numbers only:
a set `E ⊆ ℕ` has natural density zero iff for every `M ≥ 1` there is `N₀` such that
`M · #(E ∩ [1, N]) ≤ N` for all `N ≥ N₀`.

Where the statements are proved:

* `MainTheorem` (Theorem 1.1): `mainTheorem_of_hypotheses` in `Main.lean`, under the two explicit
  hypotheses `BrunTitchmarsh C` (file `MediumPrimes.lean`) and `DirichletDivergence`
  (file `SmallPrimes.lean`);
* `PollackSinghaRoyConjecture k` for `k ≥ 2` (Corollary 1.2): `conjecture_of_hypotheses` in
  `Main.lean`, under the same hypotheses;
* `TailEstimate` (Theorem 1.3): `tailEstimate_of_brunTitchmarsh` in `Parameters.lean`, under
  `BrunTitchmarsh C` alone.

The two hypotheses are classical theorems (the Brun–Titchmarsh inequality and Dirichlet's theorem
on primes in arithmetic progressions, in the form "`∑ 1/ℓ` diverges over the primes
`ℓ ≡ -1 (mod q)`").  They are not proved in this repository; they are hypotheses of the final
theorems, not axioms.
-/
import PowerfreeAliquot.Basic

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- `n` is `k`-free: no `k`-th power of a prime divides `n`. -/
def IsPowerFree (k n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n

/-- Sanity check: `2`-free is Mathlib's `Squarefree`. -/
theorem isPowerFree_two_iff (n : ℕ) : IsPowerFree 2 n ↔ Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hd
    exact h p hp (by rw [pow_two]; exact hd)
  · intro h p hp hd
    exact h p hp (by rw [← pow_two]; exact hd)

/-- The powerful (squarefull) part of `n`: the product of `p ^ v_p(n)` over the primes `p` with
`v_p(n) ≥ 2`. -/
def powerfulPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ n.factorization p

open scoped Classical in
/-- The `n ≤ N` with `𝒫(s(n)) ≠ 𝒫(n)`. -/
noncomputable def mainExceptions (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => powerfulPart (s n) ≠ powerfulPart n)

open scoped Classical in
/-- The `n ≤ N` for which "`n` is `k`-free" and "`s(n)` is `k`-free" disagree. -/
noncomputable def conjectureExceptions (k N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ¬ (IsPowerFree k n ↔ IsPowerFree k (s n)))

open scoped Classical in
/-- The `n ≤ N` such that `r² ∣ s(n)` for some prime `r > K`. -/
noncomputable def tailSet (K N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∃ r : ℕ, r.Prime ∧ K < r ∧ r ^ 2 ∣ s n)

theorem mem_mainExceptions {N n : ℕ} :
    n ∈ mainExceptions N ↔ (1 ≤ n ∧ n ≤ N) ∧ powerfulPart (s n) ≠ powerfulPart n := by
  simp [mainExceptions]

theorem mem_conjectureExceptions {k N n : ℕ} :
    n ∈ conjectureExceptions k N ↔
      (1 ≤ n ∧ n ≤ N) ∧ ¬ (IsPowerFree k n ↔ IsPowerFree k (s n)) := by
  simp [conjectureExceptions]

theorem mem_tailSet {K N n : ℕ} :
    n ∈ tailSet K N ↔ (1 ≤ n ∧ n ≤ N) ∧ ∃ r : ℕ, r.Prime ∧ K < r ∧ r ^ 2 ∣ s n := by
  simp [tailSet]

/-- **Theorem 1.1 (statement).**  `𝒫(s(n)) = 𝒫(n)` for all `n` outside a set of density zero. -/
def MainTheorem : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M * (mainExceptions N).card ≤ N

/-- **The conjecture of Pollack and Singha Roy for the exponent `k` (statement).**
Outside a set of density zero, `n` is `k`-free if and only if `s(n)` is `k`-free. -/
def PollackSinghaRoyConjecture (k : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M * (conjectureExceptions k N).card ≤ N

/-- **Theorem 1.3 (statement).**  The number of `n ≤ N` such that `r² ∣ s(n)` for some prime
`r > K` is at most `c · K^(-1/3) · N` once `N ≥ N₀(K)`.  Written without real powers:
`K · #³ ≤ C · N³`, where `C` plays the role of `c³`. -/
def TailEstimate : Prop :=
  ∃ C : ℕ, ∀ K : ℕ, 2 ≤ K → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    K * (tailSet K N).card ^ 3 ≤ C * N ^ 3

end PowerfreeAliquot
