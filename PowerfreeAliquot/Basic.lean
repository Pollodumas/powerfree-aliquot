/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The sum of proper divisors: basic identities

`s n` is the sum of the proper divisors of `n`, written exactly as in Mathlib:
`∑ d ∈ n.properDivisors, d`.  This file proves

* `sigma_one_eq_s_add`     : `σ(n) = s(n) + n`;
* `s_mul_of_coprime`       : `s(AB) = A·s(B) + s(A)·σ(B)` for coprime `A`, `B`;
* `det_dvd_of_dvd`         : the determinant step: if `D` divides `a₁x + s₁y` and
                             `a₂x + s₂y` and `y` is coprime to `D`, then `D ∣ a₁s₂ - a₂s₁`.

These are Section 3.1 of the paper.
-/
import PowerfreeAliquot.Imports

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- The sum of the proper divisors of `n`. -/
def s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

theorem sigma_one_eq_s_add (n : ℕ) : σ 1 n = s n + n := by
  rw [sigma_one_apply, s]
  exact Nat.sum_divisors_eq_sum_properDivisors_add_self

theorem s_le_sigma_one (n : ℕ) : s n ≤ σ 1 n := by
  rw [sigma_one_eq_s_add]; exact Nat.le_add_right _ _

@[simp] theorem s_one : s 1 = 0 := by simp [s]

theorem s_prime {p : ℕ} (hp : p.Prime) : s p = 1 := by
  simp [s, hp.properDivisors]

theorem s_pos {n : ℕ} (hn : 1 < n) : 0 < s n := by
  have h1 : (1 : ℕ) ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hn
  have : (1 : ℕ) ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h1
  exact this

/-- `σ(p·a) = (p+1)·σ(a)` when the prime `p` does not divide `a`. -/
theorem sigma_one_prime_mul {p a : ℕ} (hp : p.Prime) (h : ¬ p ∣ a) :
    σ 1 (p * a) = (p + 1) * σ 1 a := by
  have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).2 h
  have hp1 : σ 1 p = p + 1 := by
    rw [sigma_one_eq_s_add, s_prime hp, Nat.add_comm]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hp1]

/-- **The splitting identity.** For coprime `A` and `B`,
`s(AB) = A·s(B) + s(A)·σ(B)`. -/
theorem s_mul_of_coprime {A B : ℕ} (h : A.Coprime B) :
    s (A * B) = A * s B + s A * σ 1 B := by
  have hAB := sigma_one_eq_s_add (A * B)
  have hA := sigma_one_eq_s_add A
  have hB := sigma_one_eq_s_add B
  have hm : σ 1 (A * B) = σ 1 A * σ 1 B := isMultiplicative_sigma.map_mul_of_coprime h
  have key : s (A * B) + A * B = A * s B + s A * σ 1 B + A * B := by
    rw [← hAB, hm, hA, hB]; ring
  exact Nat.add_right_cancel key

/-- **The determinant step.**  If `D` divides both `a₁·x + s₁·y` and `a₂·x + s₂·y`, and `y` is
coprime to `D`, then `D` divides the determinant `a₁·s₂ - a₂·s₁`. -/
theorem det_dvd_of_dvd {a₁ s₁ a₂ s₂ x y D : ℤ}
    (h₁ : D ∣ a₁ * x + s₁ * y) (h₂ : D ∣ a₂ * x + s₂ * y)
    (hy : IsCoprime y D) : D ∣ a₁ * s₂ - a₂ * s₁ := by
  have h : D ∣ y * (a₁ * s₂ - a₂ * s₁) := by
    have e : y * (a₁ * s₂ - a₂ * s₁) = a₁ * (a₂ * x + s₂ * y) - a₂ * (a₁ * x + s₁ * y) := by
      ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left h₂ _) (Dvd.dvd.mul_left h₁ _)
  exact hy.symm.dvd_of_dvd_mul_left h

end PowerfreeAliquot
