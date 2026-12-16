/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The choice of `A` (Proposition 5.3)

The conditions (G1)–(G4) of Section 4 are stated here for integer parameters

  `Z`      (the primes `≥ Z` are the "large" primes),
  `Y₁, Y₂` (no prime factor in `[Y₁, Y₂]`),
  `Θ`      (the product of the large primes of `n` is at least `Θ`),
  `Ω`      (no large prime `q` of `n` and product `R` of other large primes of `n` with
            `q < Ω·R` and `R < Ω·q`).

`exists_factorization` is Proposition 5.3: if `n` satisfies them, has at most `κ` large primes, and
`r` satisfies `2κγ ≤ r`, `r·β ≤ Y₂` and `Y₁·r ≤ Θ·2κγ`, then `n = A·B` with `A > 1` odd and
squarefree, `gcd(A, B) = 1`, `A > r·β` and `s(A)·γ ≤ r`.

In the paper `β = L⁸`, `γ = L⁶`, `Ω = L¹⁶` and `κ = 2/η²`; the proof is the same.
-/
import PowerfreeAliquot.SelectionFinset
import PowerfreeAliquot.Reductions

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- The primes `≥ Z` dividing `n`. -/
def largePrimes (Z n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => Z ≤ p)

theorem mem_largePrimes {Z n p : ℕ} :
    p ∈ largePrimes Z n ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ Z ≤ p := by
  simp [largePrimes, Nat.mem_primeFactors, and_assoc]

/-- The conditions (G1)–(G4) of Section 4, for integer parameters. -/
structure IsGood (Z Y₁ Y₂ Θ Ω n : ℕ) : Prop where
  /-- (G1) every prime `≥ Z` divides `n` at most once -/
  g1 : ∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n
  /-- (G2) the product of the primes `≥ Z` dividing `n` is at least `Θ` -/
  g2 : Θ ≤ ∏ p ∈ largePrimes Z n, p
  /-- (G3) no prime factor of `n` lies in `[Y₁, Y₂]` -/
  g3 : ∀ p, p.Prime → p ∣ n → Y₁ ≤ p → Y₂ < p
  /-- (G4) no large prime `q` of `n` is within a factor `Ω` of a product of other large primes -/
  g4 : ∀ q ∈ largePrimes Z n, ∀ S, S ⊆ (largePrimes Z n).erase q →
        ¬ (q < Ω * ∏ p ∈ S, p ∧ ∏ p ∈ S, p < Ω * q)

/-- A product `A` of distinct large primes of `n` is odd, squarefree, and coprime to `n / A`. -/
theorem prod_largePrimes_subset {Z n : ℕ} (hZ : 2 < Z)
    (hG1 : ∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) {J : Finset ℕ} (hJ : J ⊆ largePrimes Z n)
    (hJne : J.Nonempty) :
    (∏ p ∈ J, p) ∣ n ∧ 1 < ∏ p ∈ J, p ∧ Odd (∏ p ∈ J, p) ∧ Squarefree (∏ p ∈ J, p) ∧
      (∏ p ∈ J, p).Coprime (n / ∏ p ∈ J, p) ∧ (∏ p ∈ J, p).primeFactors = J := by
  have hprime : ∀ p ∈ J, p.Prime := fun p hp => (mem_largePrimes.1 (hJ hp)).1
  have hdvdn : ∀ p ∈ J, p ∣ n := fun p hp => (mem_largePrimes.1 (hJ hp)).2.1
  have hZle : ∀ p ∈ J, Z ≤ p := fun p hp => (mem_largePrimes.1 (hJ hp)).2.2.2
  have hAdvd : (∏ p ∈ J, p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hprime p hp).prime) hdvdn
  have hApos : 0 < ∏ p ∈ J, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hPF : (∏ p ∈ J, p).primeFactors = J := Nat.primeFactors_prod hprime
  have hmemJ : ∀ x, x.Prime → x ∣ ∏ p ∈ J, p → x ∈ J := by
    intro x hx hxA
    rw [← hPF]
    exact Nat.mem_primeFactors.2 ⟨hx, hxA, hApos.ne'⟩
  obtain ⟨p₀, hp₀⟩ := hJne
  have h1 : 1 < ∏ p ∈ J, p := by
    have h2 : p₀ ≤ ∏ p ∈ J, p := Nat.le_of_dvd hApos (Finset.dvd_prod_of_mem _ hp₀)
    have h3 := hZle p₀ hp₀
    omega
  have hodd : Odd (∏ p ∈ J, p) := by
    apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
    intro p hp
    have h3 := hZle p hp
    exact (hprime p hp).odd_of_ne_two (by omega)
  have hsq : Squarefree (∏ p ∈ J, p) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxJ : x ∈ J := hmemJ x hx (Dvd.dvd.trans (dvd_mul_right x x) hxx)
    refine hG1 x hx (hZle x hxJ) ?_
    rw [pow_two]
    exact hxx.trans hAdvd
  have hcop : (∏ p ∈ J, p).Coprime (n / ∏ p ∈ J, p) := by
    apply Nat.coprime_of_dvd
    intro x hx hxA hxB
    have hxJ : x ∈ J := hmemJ x hx hxA
    refine hG1 x hx (hZle x hxJ) ?_
    rw [pow_two]
    have h2 : x * x ∣ (∏ p ∈ J, p) * (n / ∏ p ∈ J, p) := Nat.mul_dvd_mul hxA hxB
    rwa [Nat.mul_div_cancel' hAdvd] at h2
  exact ⟨hAdvd, h1, hodd, hsq, hcop, hPF⟩

/-- **Proposition 5.3.**  See the header of this file. -/
theorem exists_factorization {Z Y₁ Y₂ Θ Ω κ β γ n r : ℕ}
    (hZ : 2 < Z) (hκ : 2 * κ ≤ Z) (hγ : 0 < γ) (hΘ : 1 < Θ)
    (hΩ : 2 * κ * β * γ ≤ Ω)
    (hgood : IsGood Z Y₁ Y₂ Θ Ω n)
    (hcard : (largePrimes Z n).card ≤ κ)
    (hr₁ : 2 * κ * γ ≤ r) (hr₂ : r * β ≤ Y₂) (hr₃ : Y₁ * r ≤ Θ * (2 * κ * γ)) :
    ∃ A B, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ r * β < A ∧
      s A * γ ≤ r := by
  classical
  have hPne : (largePrimes Z n).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h2 := hgood.g2
    rw [h, Finset.prod_empty] at h2
    omega
  have hκpos : 0 < κ := lt_of_lt_of_le (Finset.card_pos.2 hPne) hcard
  have hc0 : 0 < 2 * κ * γ := by positivity
  have hrpos : 0 < r := lt_of_lt_of_le hc0 hr₁
  have hprime : ∀ p ∈ largePrimes Z n, p.Prime := fun p hp => (mem_largePrimes.1 hp).1
  have hZle : ∀ p ∈ largePrimes Z n, Z ≤ p := fun p hp => (mem_largePrimes.1 hp).2.2.2
  have hdvd : ∀ p ∈ largePrimes Z n, p ∣ n := fun p hp => (mem_largePrimes.1 hp).2.1
  by_cases hbig : ∃ q ∈ largePrimes Z n, Y₂ < q
  · -- Case 1: a large prime above `Y₂`; take `A = q`
    obtain ⟨q, hqP, hq⟩ := hbig
    have hJ : ({q} : Finset ℕ) ⊆ largePrimes Z n := Finset.singleton_subset_iff.2 hqP
    obtain ⟨hAdvd, h1, hodd, hsq, hcop, -⟩ :=
      prod_largePrimes_subset hZ hgood.g1 hJ (Finset.singleton_nonempty q)
    rw [Finset.prod_singleton] at hAdvd h1 hodd hsq hcop
    refine ⟨q, n / q, (Nat.mul_div_cancel' hAdvd).symm, h1, hodd, hsq, hcop, by omega, ?_⟩
    rw [s_prime (hprime q hqP), one_mul]
    calc γ = 1 * γ := (one_mul γ).symm
      _ ≤ (2 * κ) * γ := Nat.mul_le_mul_right γ (by omega)
      _ ≤ r := hr₁
  · -- Case 2: all large primes are below `Y₁`; two-step selection
    push Not at hbig
    have hsmall : ∀ q ∈ largePrimes Z n, q < Y₁ := by
      intro q hq
      by_contra hge
      have h2 := hgood.g3 q (hprime q hq) (hdvd q hq) (not_lt.1 hge)
      have h3 := hbig q hq
      omega
    have hcQ : (0 : ℚ) < 2 * (κ : ℚ) * (γ : ℚ) := by
      have : (0 : ℚ) < ((2 * κ * γ : ℕ) : ℚ) := by exact_mod_cast hc0
      push_cast at this
      exact this
    have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrpos
    have ha1 : (1 : ℚ) ≤ (r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)) := by
      rw [le_div_iff₀ hcQ, one_mul]
      have : ((2 * κ * γ : ℕ) : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr₁
      push_cast at this
      exact this
    have hmass : ∀ q ∈ largePrimes Z n,
        (r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)) < ∏ p ∈ (largePrimes Z n).erase q, (p : ℚ) := by
      intro q hq
      have hqpos : 0 < q := (hprime q hq).pos
      have hprod : q * ∏ p ∈ (largePrimes Z n).erase q, p = ∏ p ∈ largePrimes Z n, p :=
        Finset.mul_prod_erase (largePrimes Z n) (fun p => p) hq
      have key : r < (∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ) := by
        have h1 : q * r < Y₁ * r := Nat.mul_lt_mul_of_pos_right (hsmall q hq) hrpos
        have h2 : Y₁ * r ≤ (q * ∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ) := by
          rw [hprod]
          exact le_trans hr₃ (Nat.mul_le_mul_right _ hgood.g2)
        have h3 : q * r < q * ((∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ)) := by
          calc q * r < Y₁ * r := h1
            _ ≤ (q * ∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ) := h2
            _ = q * ((∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ)) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      rw [div_lt_iff₀ hcQ]
      have h4 : (r : ℚ) < ((((∏ p ∈ (largePrimes Z n).erase q, p) * (2 * κ * γ) : ℕ)) : ℚ) := by
        exact_mod_cast key
      push_cast at h4
      exact h4
    have hgap : ∀ q ∈ largePrimes Z n, ∀ t ∈ largePrimes Z n, t < q →
        ¬ ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)) * q <
              (r : ℚ) * (β : ℚ) *
                ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) ∧
           (r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)) *
                ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) <
              (r : ℚ) * (β : ℚ) * q) := by
      intro q hq t _ _
      rintro ⟨h1, h2⟩
      have hSsub : (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q) ⊆
          (largePrimes Z n).erase q := by
        intro p hp
        have h3 := Finset.mem_filter.1 hp
        exact Finset.mem_erase.2 ⟨by omega, h3.1⟩
      have hΩQ : (2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) ≤ (Ω : ℚ) := by
        have : ((2 * κ * β * γ : ℕ) : ℚ) ≤ (Ω : ℚ) := by exact_mod_cast hΩ
        push_cast at this
        exact this
      have hRnn : (0 : ℚ) ≤ ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) :=
        Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      rw [div_mul_eq_mul_div, div_lt_iff₀ hcQ] at h1 h2
      refine hgood.g4 q hq _ hSsub ⟨?_, ?_⟩
      · have h3 : (r : ℚ) * (q : ℚ) < (r : ℚ) * ((2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) *
            ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) := by
          calc (r : ℚ) * (q : ℚ) < (r : ℚ) * (β : ℚ) *
                (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) *
                  (2 * (κ : ℚ) * (γ : ℚ)) := h1
            _ = _ := by ring
        have h4 : (q : ℚ) < (2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) *
            ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) :=
          lt_of_mul_lt_mul_left h3 hrQ.le
        have h5 : (q : ℚ) < (Ω : ℚ) *
            ∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ) :=
          lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right hΩQ hRnn)
        rw [← Nat.cast_prod] at h5
        exact_mod_cast h5
      · have h3 : (r : ℚ) * (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) <
            (r : ℚ) * ((2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) * (q : ℚ)) := by
          calc (r : ℚ) * (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) <
                (r : ℚ) * (β : ℚ) * (q : ℚ) * (2 * (κ : ℚ) * (γ : ℚ)) := h2
            _ = _ := by ring
        have h4 : (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) <
            (2 * (κ : ℚ) * (β : ℚ) * (γ : ℚ)) * (q : ℚ) :=
          lt_of_mul_lt_mul_left h3 hrQ.le
        have h5 : (∏ p ∈ (largePrimes Z n).filter (fun p => t ≤ p ∧ p < q), (p : ℚ)) <
            (Ω : ℚ) * (q : ℚ) :=
          lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right hΩQ hqnn)
        rw [← Nat.cast_prod] at h5
        exact_mod_cast h5
    obtain ⟨J, hJP, l, hlJ, hlmin, hbJ, haJ⟩ :=
      exists_selection_finset (largePrimes Z n) ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ)))
        ((r : ℚ) * (β : ℚ)) (fun p hp => (hprime p hp).two_le) ha1 hPne hmass hgap
    obtain ⟨hAdvd, h1, hodd, hsq, hcop, hPF⟩ :=
      prod_largePrimes_subset hZ hgood.g1 hJP ⟨l, hlJ⟩
    refine ⟨∏ p ∈ J, p, n / ∏ p ∈ J, p, (Nat.mul_div_cancel' hAdvd).symm, h1, hodd, hsq, hcop,
      ?_, ?_⟩
    · -- `A > r·β`
      rw [← Nat.cast_prod] at hbJ
      exact_mod_cast hbJ
    · -- thinness: `s(A)·γ ≤ r`
      have hlZ : Z ≤ l := hZle l (hJP hlJ)
      have hlpos : 0 < l := by omega
      have hkκ : J.card ≤ κ := le_trans (Finset.card_le_card hJP) hcard
      have hQ : ∀ p, p.Prime → p ∣ ∏ p ∈ J, p → l ≤ p := by
        intro p hp hpA
        apply hlmin
        rw [← hPF]
        exact Nat.mem_primeFactors.2 ⟨hp, hpA, by omega⟩
      have hthin : s (∏ p ∈ J, p) * l ≤ 2 * (∏ p ∈ J, p).primeFactors.card * ∏ p ∈ J, p :=
        s_mul_le_two_mul hsq hQ (by rw [hPF]; omega)
      rw [hPF] at hthin
      have hAl : l * ∏ p ∈ J.erase l, p = ∏ p ∈ J, p :=
        Finset.mul_prod_erase J (fun p => p) hlJ
      have h2 : s (∏ p ∈ J, p) ≤ 2 * J.card * ∏ p ∈ J.erase l, p := by
        have h3 : s (∏ p ∈ J, p) * l ≤ (2 * J.card * ∏ p ∈ J.erase l, p) * l := by
          calc s (∏ p ∈ J, p) * l ≤ 2 * J.card * ∏ p ∈ J, p := hthin
            _ = 2 * J.card * (l * ∏ p ∈ J.erase l, p) := by rw [hAl]
            _ = (2 * J.card * ∏ p ∈ J.erase l, p) * l := by ring
        exact Nat.le_of_mul_le_mul_right h3 hlpos
      have h3 : ((s (∏ p ∈ J, p) : ℕ) : ℚ) ≤
          2 * (κ : ℚ) * ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ))) := by
        have h4 : ((s (∏ p ∈ J, p) : ℕ) : ℚ) ≤
            (((2 * J.card * ∏ p ∈ J.erase l, p : ℕ)) : ℚ) := by exact_mod_cast h2
        push_cast at h4
        have hkq : (J.card : ℚ) ≤ (κ : ℚ) := by exact_mod_cast hkκ
        have hE0 : (0 : ℚ) ≤ ∏ p ∈ J.erase l, (p : ℚ) :=
          Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
        have h5 : (J.card : ℚ) * ∏ p ∈ J.erase l, (p : ℚ) ≤
            (κ : ℚ) * ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ))) :=
          mul_le_mul hkq haJ hE0 (Nat.cast_nonneg κ)
        linarith
      have h6 : 2 * (κ : ℚ) * ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ))) * (γ : ℚ) = (r : ℚ) := by
        have hκQ : (κ : ℚ) ≠ 0 := by exact_mod_cast hκpos.ne'
        have hγQ : (γ : ℚ) ≠ 0 := by exact_mod_cast hγ.ne'
        field_simp
      have h7 : (((s (∏ p ∈ J, p) * γ : ℕ)) : ℚ) ≤ (r : ℚ) := by
        push_cast
        calc ((s (∏ p ∈ J, p) : ℕ) : ℚ) * (γ : ℚ) ≤
              2 * (κ : ℚ) * ((r : ℚ) / (2 * (κ : ℚ) * (γ : ℚ))) * (γ : ℚ) :=
              mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg γ)
          _ = (r : ℚ) := h6
      exact_mod_cast h7

end PowerfreeAliquot
