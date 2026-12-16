/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Theorem 1.1 implies the conjecture of Pollack and Singha Roy

`conjecture_of_mainTheorem : MainTheorem → ∀ k ≥ 2, PollackSinghaRoyConjecture k`.

This is Corollary 1.2 of the paper, as an implication between the two formal statements of
`Statements.lean`.  `MainTheorem` is proved in `Main.lean` under two explicit hypotheses
(Brun–Titchmarsh and Dirichlet).
-/
import PowerfreeAliquot.Statements

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

theorem powerfulPart_dvd {n : ℕ} (hn : n ≠ 0) : powerfulPart n ∣ n := by
  have h := Finset.prod_dvd_prod_of_subset
    (n.primeFactors.filter (fun p => 2 ≤ n.factorization p)) n.primeFactors
    (fun p => p ^ n.factorization p) (Finset.filter_subset _ _)
  rw [← Nat.prod_primeFactors_pow_factorization hn] at h
  exact h

/-- For `k ≥ 2`, a prime power `p^k` divides `n` iff it divides the powerful part of `n`. -/
theorem pow_dvd_powerfulPart_iff {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hk : 2 ≤ k) :
    p ^ k ∣ powerfulPart n ↔ p ^ k ∣ n := by
  constructor
  · intro h
    exact Dvd.dvd.trans h (powerfulPart_dvd hn)
  · intro h
    have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).1 h
    have hpn : p ∣ n := Dvd.dvd.trans (dvd_pow_self p (by omega)) h
    have hmem : p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p) :=
      Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩, by omega⟩
    exact Dvd.dvd.trans (pow_dvd_pow p hle)
      (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hmem)

/-- If two nonzero integers have the same powerful part, then for every `k ≥ 2` one is `k`-free
iff the other is. -/
theorem isPowerFree_iff_of_powerfulPart_eq {n m k : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hk : 2 ≤ k)
    (h : powerfulPart m = powerfulPart n) : IsPowerFree k n ↔ IsPowerFree k m := by
  unfold IsPowerFree
  constructor
  · intro H p hp hd
    apply H p hp
    rw [← pow_dvd_powerfulPart_iff hn hp hk, ← h]
    exact (pow_dvd_powerfulPart_iff hm hp hk).2 hd
  · intro H p hp hd
    apply H p hp
    rw [← pow_dvd_powerfulPart_iff hm hp hk, h]
    exact (pow_dvd_powerfulPart_iff hn hp hk).2 hd

/-- **Corollary 1.2.**  Theorem 1.1 implies the conjecture of Pollack and Singha Roy for every
exponent `k ≥ 2`. -/
theorem conjecture_of_mainTheorem (h : MainTheorem) (k : ℕ) (hk : 2 ≤ k) :
    PollackSinghaRoyConjecture k := by
  intro M hM
  obtain ⟨N₀, hN₀⟩ := h (2 * M) (by omega)
  refine ⟨max N₀ (2 * M), fun N hN => ?_⟩
  have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 * M ≤ N := le_trans (le_max_right _ _) hN
  have hmain := hN₀ N hN1
  have hsub : conjectureExceptions k N ⊆ insert 1 (mainExceptions N) := by
    intro n hn
    obtain ⟨hnI, hnot⟩ := mem_conjectureExceptions.1 hn
    by_cases h1 : n = 1
    · subst h1
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine mem_mainExceptions.2 ⟨hnI, fun heq => hnot ?_⟩
      have hn0 : n ≠ 0 := by omega
      have hs0 : s n ≠ 0 := (s_pos (by omega)).ne'
      exact isPowerFree_iff_of_powerfulPart_eq hn0 hs0 hk heq
  have hcard : (conjectureExceptions k N).card ≤ (mainExceptions N).card + 1 :=
    le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have h3 : M * (conjectureExceptions k N).card ≤ M * ((mainExceptions N).card + 1) :=
    Nat.mul_le_mul_left M hcard
  nlinarith [h3, hmain, hN2]

end PowerfreeAliquot
