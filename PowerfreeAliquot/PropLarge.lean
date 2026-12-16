/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Proposition 6.1 for integers satisfying (G1)–(G4)

`card_good_large_primes_le` combines Proposition 5.3 (`exists_factorization`) with the counting of
`LargePrimes.lean`: the number of integers `2 ≤ n ≤ N` that satisfy (G1)–(G4) and for which
`r² ∣ s(n)` for some prime `r ≥ R₁` is at most `largePrimeBound N R₁ β γ`.

The hypotheses on the parameters are inequalities between integers.  No analytic input is used.
-/
import PowerfreeAliquot.LargePrimes
import PowerfreeAliquot.Choice
import PowerfreeAliquot.Sums

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- An integer `1 ≤ n ≤ N < Z^(κ+1)` has at most `κ` prime factors `≥ Z`. -/
theorem card_largePrimes_le {Z κ N n : ℕ} (hn : n ≠ 0) (hnN : n ≤ N) (hNZ : N < Z ^ (κ + 1)) :
    (largePrimes Z n).card ≤ κ := by
  by_contra h
  have h1 : κ + 1 ≤ (largePrimes Z n).card := by omega
  have hZpos : 0 < Z := by
    rcases Nat.eq_zero_or_pos Z with h0 | h0
    · subst h0
      simp at hNZ
    · exact h0
  have h2 : Z ^ (largePrimes Z n).card ≤ ∏ p ∈ largePrimes Z n, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (mem_largePrimes.1 hp).2.2.2)
  have h3 : ∏ p ∈ largePrimes Z n, p ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (mem_largePrimes.1 hp).1.prime)
      (fun p hp => (mem_largePrimes.1 hp).2.1)
  have h4 : ∏ p ∈ largePrimes Z n, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h3
  have h5 : Z ^ (κ + 1) ≤ Z ^ (largePrimes Z n).card := Nat.pow_le_pow_right hZpos h1
  omega

/-- **Proposition 6.1.**  The number of `2 ≤ n ≤ N` satisfying (G1)–(G4) such that `r² ∣ s(n)` for
some prime `r ≥ R₁` is at most `largePrimeBound N R₁ β γ`. -/
theorem card_good_large_primes_le {N Z Y₁ Y₂ Θ Ω κ β γ R₁ R₂ : ℕ}
    (hZ : 2 < Z) (hκ : 2 * κ ≤ Z) (hβ : 0 < β) (hγ : 0 < γ) (hΘ : 1 < Θ)
    (hΩ : 2 * κ * β * γ ≤ Ω) (hR₁pos : 0 < R₁) (hR₁ : 2 * κ * γ ≤ R₁)
    (hR₂ : N * Nat.log 2 N < (R₂ + 1) ^ 2)
    (hY₂ : R₂ * β ≤ Y₂) (hY₁ : Y₁ * R₂ ≤ Θ * (2 * κ * γ))
    (hNZ : N < Z ^ (κ + 1))
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ N ∧ IsGood Z Y₁ Y₂ Θ Ω n ∧
      ∃ r, r.Prime ∧ R₁ ≤ r ∧ r ^ 2 ∣ s n) :
    S.card ≤ largePrimeBound N R₁ β γ := by
  apply card_large_primes_le hR₁pos hβ hγ S
  intro n hn
  obtain ⟨h2, hnN, hgood, r, hr, hRr, hr2⟩ := hS n hn
  refine ⟨h2, hnN, r, hr, hRr, hr2, fun _ => ?_⟩
  have hn0 : n ≠ 0 := by omega
  -- `r ≤ R₂`, because `r² ≤ s(n) ≤ n·log₂ n`
  have hrR₂ : r ≤ R₂ := by
    have h3 : r ^ 2 ≤ s n := Nat.le_of_dvd (s_pos (by omega)) hr2
    have h4 : s n ≤ n * Nat.log 2 n := s_le_mul_log n
    have h5 : n * Nat.log 2 n ≤ N * Nat.log 2 N :=
      Nat.mul_le_mul hnN (Nat.log_mono_right hnN)
    by_contra hlt
    have h6 : R₂ + 1 ≤ r := by omega
    have h7 : (R₂ + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h6 2
    omega
  exact exists_factorization hZ hκ hγ hΘ hΩ hgood (card_largePrimes_le hn0 hnN hNZ)
    (le_trans hR₁ hRr) (le_trans (Nat.mul_le_mul_right β hrR₂) hY₂)
    (le_trans (Nat.mul_le_mul_left Y₁ hrR₂) hY₁)

end PowerfreeAliquot
