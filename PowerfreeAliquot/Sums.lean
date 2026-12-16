/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Elementary sums

The harmonic sum with base-2 logarithms, and the bounds `σ(n) ≤ n·(log₂ n + 1)` and
`s(n) ≤ n·log₂ n` (Lemma 2.1 of the paper, with `log₂` in place of `log`).  Here `log₂ n` is
`Nat.log 2 n`, the integer part of the base-2 logarithm.
-/
import PowerfreeAliquot.Basic

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- `∑_{1 ≤ j < 2^k} 1/j ≤ k`. -/
theorem harmonic_Ico_two_pow (k : ℕ) :
    ∑ j ∈ Ico 1 (2 ^ k), (1 : ℚ) / ((j : ℕ) : ℚ) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    rw [← Finset.sum_Ico_consecutive _ h1 h2]
    have h3 : ∑ j ∈ Ico (2 ^ k) (2 ^ (k + 1)), (1 : ℚ) / ((j : ℕ) : ℚ) ≤ 1 := by
      calc ∑ j ∈ Ico (2 ^ k) (2 ^ (k + 1)), (1 : ℚ) / ((j : ℕ) : ℚ)
          ≤ ∑ _j ∈ Ico (2 ^ k) (2 ^ (k + 1)), (1 : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj1 : 2 ^ k ≤ j := (Finset.mem_Ico.1 hj).1
            apply one_div_le_one_div_of_le
            · have : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
              exact_mod_cast this
            · exact_mod_cast hj1
        _ = 1 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have h4 : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
            rw [h4]
            have hne : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp
    push_cast
    linarith

/-- `∑_{j ≤ n} 1/j ≤ log₂ n + 1`. -/
theorem harmonic_le (n : ℕ) : ∑ j ∈ Icc 1 n, (1 : ℚ) / j ≤ (Nat.log 2 n : ℚ) + 1 := by
  have hsub : Icc 1 n ⊆ Ico 1 (2 ^ (Nat.log 2 n + 1)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    exact Finset.mem_Ico.2 ⟨h1, lt_of_le_of_lt h2 (Nat.lt_pow_succ_log_self (by norm_num) n)⟩
  calc ∑ j ∈ Icc 1 n, (1 : ℚ) / j ≤
        ∑ j ∈ Ico 1 (2 ^ (Nat.log 2 n + 1)), (1 : ℚ) / ((j : ℕ) : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℚ) := harmonic_Ico_two_pow _
    _ = (Nat.log 2 n : ℚ) + 1 := by push_cast; ring

/-- `σ(n) ≤ n·(log₂ n + 1)`. -/
theorem sigma_one_le_mul_log (n : ℕ) : σ 1 n ≤ n * (Nat.log 2 n + 1) := by
  rcases Nat.eq_zero_or_pos n with h | hn
  · subst h; simp
  have h1 : σ 1 n = ∑ d ∈ n.divisors, n / d := by
    rw [sigma_one_apply]
    exact (Nat.sum_div_divisors n (fun d => d)).symm
  have h2 : ((σ 1 n : ℕ) : ℚ) ≤ (n : ℚ) * ((Nat.log 2 n : ℚ) + 1) := by
    rw [h1, Nat.cast_sum]
    calc ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) ≤ ∑ d ∈ n.divisors, (n : ℚ) * ((1 : ℚ) / d) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hd0 : (d : ℚ) ≠ 0 := by
            have : 0 < d := Nat.pos_of_mem_divisors hd
            exact_mod_cast this.ne'
          have h3 : ((n / d : ℕ) : ℚ) * (d : ℚ) = (n : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdn
          rw [← h3]
          field_simp
          exact le_refl _
      _ ≤ ∑ d ∈ Icc 1 n, (n : ℚ) * ((1 : ℚ) / d) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
          · intro d _ _
            positivity
      _ = (n : ℚ) * ∑ d ∈ Icc 1 n, (1 : ℚ) / d := by rw [Finset.mul_sum]
      _ ≤ (n : ℚ) * ((Nat.log 2 n : ℚ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le n) (Nat.cast_nonneg n)
  exact_mod_cast h2

/-- `s(n) ≤ n·log₂ n`. -/
theorem s_le_mul_log (n : ℕ) : s n ≤ n * Nat.log 2 n := by
  have h1 := sigma_one_le_mul_log n
  rw [sigma_one_eq_s_add] at h1
  have h2 : n * (Nat.log 2 n + 1) = n * Nat.log 2 n + n := by ring
  omega

end PowerfreeAliquot
