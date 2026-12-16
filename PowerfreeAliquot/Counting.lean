/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The counting proposition

Fix a prime `r`, an integer `B` with `r ∤ σ(B)`, and bounds `U`, `V`.  Let `𝒜` be any finite set
of integers `A` with

  `1 < A ≤ U`,  `A` odd and squarefree,  `gcd(A, B) = 1`,  `s(A) ≤ V`,  `r² ∣ s(A·B)`.

Then `#𝒜 · r² ≤ 2·U·V + r²`, that is, `#𝒜 ≤ 1 + 2UV/r²`.

This is Proposition 3.4 of the paper.
-/
import PowerfreeAliquot.Slopes
import PowerfreeAliquot.Area

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- **Proposition 3.4 (counting by area).** -/
theorem card_mul_sq_le {r B U V : ℕ} (hr : r.Prime) (hB : ¬ r ∣ σ 1 B) (𝒜 : Finset ℕ)
    (h𝒜 : ∀ A ∈ 𝒜, 1 < A ∧ A ≤ U ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ s A ≤ V ∧
      r ^ 2 ∣ s (A * B)) :
    𝒜.card * r ^ 2 ≤ 2 * U * V + r ^ 2 := by
  -- the points `(A, s(A))`
  set f : ℕ → ℤ × ℤ := fun A => ((A : ℤ), (s A : ℤ)) with hf
  have hinj : Function.Injective f := by
    intro A₁ A₂ h
    have : (A₁ : ℤ) = (A₂ : ℤ) := congrArg Prod.fst h
    exact_mod_cast this
  have hcard : (𝒜.image f).card = 𝒜.card := Finset.card_image_of_injective 𝒜 hinj
  have hD : (0 : ℤ) < (r : ℤ) ^ 2 := by
    have : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.pos
    positivity
  have hcop : IsCoprime (σ 1 B : ℤ) ((r : ℤ) ^ 2) := by
    have h1 : Nat.Coprime (σ 1 B) (r ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hr).2 hB).symm
    have h2 := Nat.isCoprime_iff_coprime.2 h1
    simpa using h2
  have hbox : ∀ p ∈ 𝒜.image f, 0 < p.1 ∧ p.1 ≤ (U : ℤ) ∧ 0 < p.2 ∧ p.2 ≤ (V : ℤ) := by
    intro p hp
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, hU, -, -, -, hV, -⟩ := h𝒜 A hA
    have hs : 0 < s A := s_pos h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (0 : ℤ) < (A : ℤ); exact_mod_cast (by omega : 0 < A)
    · show (A : ℤ) ≤ (U : ℤ); exact_mod_cast hU
    · show (0 : ℤ) < (s A : ℤ); exact_mod_cast hs
    · show (s A : ℤ) ≤ (V : ℤ); exact_mod_cast hV
  have hdet : ∀ p ∈ 𝒜.image f, ∀ q ∈ 𝒜.image f, p ≠ q →
      p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ (r : ℤ) ^ 2 ∣ p.1 * q.2 - q.1 * p.2 := by
    intro p hp q hq hpq
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨-, -, o₁, sq₁, c₁, -, d₁⟩ := h𝒜 A₁ hA₁
    obtain ⟨-, -, o₂, sq₂, c₂, -, d₂⟩ := h𝒜 A₂ hA₂
    have hne : A₁ ≠ A₂ := fun h => hpq (by rw [h])
    refine ⟨?_, ?_⟩
    · -- nonzero: distinct slopes
      show (A₁ : ℤ) * (s A₂ : ℤ) - (A₂ : ℤ) * (s A₁ : ℤ) ≠ 0
      intro h0
      have h1 : (A₁ : ℤ) * (s A₂ : ℤ) = (A₂ : ℤ) * (s A₁ : ℤ) := by linarith
      have h2 : A₁ * s A₂ = A₂ * s A₁ := by exact_mod_cast h1
      exact hne (eq_of_mul_s_eq sq₁ o₁ sq₂ o₂ h2)
    · -- divisible by `r²`: the determinant step
      show (r : ℤ) ^ 2 ∣ (A₁ : ℤ) * (s A₂ : ℤ) - (A₂ : ℤ) * (s A₁ : ℤ)
      have e₁ : ((r : ℤ) ^ 2) ∣ (A₁ : ℤ) * (s B : ℤ) + (s A₁ : ℤ) * (σ 1 B : ℤ) := by
        have := Int.natCast_dvd_natCast.2 d₁
        rw [s_mul_of_coprime c₁] at this
        simpa using this
      have e₂ : ((r : ℤ) ^ 2) ∣ (A₂ : ℤ) * (s B : ℤ) + (s A₂ : ℤ) * (σ 1 B : ℤ) := by
        have := Int.natCast_dvd_natCast.2 d₂
        rw [s_mul_of_coprime c₂] at this
        simpa using this
      exact det_dvd_of_dvd e₁ e₂ hcop
  have hmain := card_le_of_det (𝒜.image f) (U : ℤ) (V : ℤ) ((r : ℤ) ^ 2) hD
    (by positivity) (by positivity) hbox hdet
  rw [hcard] at hmain
  have : (𝒜.card : ℤ) * (r : ℤ) ^ 2 ≤ 2 * (U : ℤ) * (V : ℤ) + (r : ℤ) ^ 2 := by linarith
  exact_mod_cast this

end PowerfreeAliquot
