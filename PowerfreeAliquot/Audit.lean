/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Axiom audit and sanity checks

Running `lake build` prints, for every main theorem of the development, the axioms it depends on.
The expected output is a subset of the three standard axioms of Lean 4 / Mathlib:
`propext`, `Classical.choice`, `Quot.sound`.  No `sorryAx`, no `native_decide`
(`Lean.ofReduceBool`), no additional axioms.

The two classical results that are NOT proved here appear as explicit hypotheses of the final
theorems (`BrunTitchmarsh C` and `DirichletDivergence`), not as axioms.
-/
import PowerfreeAliquot.Selection
import PowerfreeAliquot.Main

open PowerfreeAliquot

-- Sanity checks of the definition of `s` on small values (kernel evaluation, no axioms).
example : s 6 = 6 := by decide
example : s 10 = 8 := by decide
example : s 12 = 16 := by decide
example : s 28 = 28 := by decide

-- Section 3 of the paper: the area argument.
#print axioms PowerfreeAliquot.sigma_one_eq_s_add
#print axioms PowerfreeAliquot.s_mul_of_coprime
#print axioms PowerfreeAliquot.det_dvd_of_dvd
#print axioms PowerfreeAliquot.not_dvd_sigma_one_of_primeFactors_le
#print axioms PowerfreeAliquot.eq_of_mul_sigma_eq
#print axioms PowerfreeAliquot.eq_of_mul_s_eq
#print axioms PowerfreeAliquot.G_nonneg
#print axioms PowerfreeAliquot.G_le
#print axioms PowerfreeAliquot.det_le_G_sub
#print axioms PowerfreeAliquot.card_le_of_det
#print axioms PowerfreeAliquot.card_mul_sq_le

-- Section 5: the selection.
#print axioms PowerfreeAliquot.exists_selection
#print axioms PowerfreeAliquot.s_mul_succ_le
#print axioms PowerfreeAliquot.s_mul_le_two_mul

-- Sections 2 and 6: the elementary reductions.
#print axioms PowerfreeAliquot.succ_dvd_sigma_one
#print axioms PowerfreeAliquot.pow_dvd_s_iff
#print axioms PowerfreeAliquot.dvd_sigma_of_dvd_s_prime_mul
#print axioms PowerfreeAliquot.not_dvd_sigma_of_dvd_s
#print axioms PowerfreeAliquot.not_dvd_sigma_right
#print axioms PowerfreeAliquot.s_mul_prime
#print axioms PowerfreeAliquot.dvd_of_dvd_s_of_dvd
#print axioms PowerfreeAliquot.dvd_sub_of_dvd_linear

-- Corollary 1.2 as an implication between the formal statements.
#print axioms PowerfreeAliquot.isPowerFree_two_iff
#print axioms PowerfreeAliquot.pow_dvd_powerfulPart_iff
#print axioms PowerfreeAliquot.conjecture_of_mainTheorem

-- Proposition 5.3 (choice of `A`) and Proposition 6.1 (primes `r ≥ R₁`).  No hypothesis.
#print axioms PowerfreeAliquot.exists_selection_finset
#print axioms PowerfreeAliquot.exists_factorization
#print axioms PowerfreeAliquot.card_large_primes_le
#print axioms PowerfreeAliquot.card_good_large_primes_le

-- Lemma 4.1 (the exceptional set).  No hypothesis.
#print axioms PowerfreeAliquot.card_smoothPart_gt_le
#print axioms PowerfreeAliquot.card_not_g2_le
#print axioms PowerfreeAliquot.card_not_g3_le
#print axioms PowerfreeAliquot.card_not_g4_le

-- Chebyshev's bound (proved) and its consequences.
#print axioms PowerfreeAliquot.chebyshevDyadic
#print axioms PowerfreeAliquot.sum_inv_primes_Icc_le
#print axioms PowerfreeAliquot.sum_inv_nearPrimes_le

-- Proposition 6.2 (primes `K < r < R₁`), under `BrunTitchmarsh C`.
#print axioms PowerfreeAliquot.card_admissiblePrimes_mul_le
#print axioms PowerfreeAliquot.card_medium_primes_le

-- Proposition 6.3 and Theorem 1.3, under `BrunTitchmarsh C`.
#print axioms PowerfreeAliquot.card_tailSet_le
#print axioms PowerfreeAliquot.tail_bound
#print axioms PowerfreeAliquot.tailEstimate_of_brunTitchmarsh

-- Lemma 2.4(ii) (Legendre's sieve).  No hypothesis.
#print axioms PowerfreeAliquot.abs_card_unsifted_sub_le
#print axioms PowerfreeAliquot.card_no_exact_prime_le

-- Theorem 1.1 and Corollary 1.2, under `BrunTitchmarsh C` and `DirichletDivergence`.
#print axioms PowerfreeAliquot.mainTheorem_of_hypotheses
#print axioms PowerfreeAliquot.conjecture_of_hypotheses

-- The hypotheses are not vacuous restrictions on `C`: the Brun–Titchmarsh statement fails for
-- `C = 0` (there is a prime `≤ 2`).
example : ¬ PowerfreeAliquot.BrunTitchmarsh 0 := by
  intro h
  have h1 := h 1 0 2 (by norm_num) (by decide) (by norm_num)
  have h2 : ((Finset.Icc 1 2).filter (fun p => p.Prime ∧ p % 1 = 0 % 1)).card = 1 := by decide
  rw [h2] at h1
  have h3 : Nat.log 2 2 = 1 := by decide
  rw [h3] at h1
  simp at h1
