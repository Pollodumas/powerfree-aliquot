/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The tail bound for explicit parameters (Proposition 6.3)

`card_tailSet_le` assembles the previous files.  For integer parameters satisfying a list of
inequalities, the number of `n ≤ N` such that `r² ∣ s(n)` for some prime `r > K` is at most the
sum of

  `1`                                     (the integer `n = 1`),
  `N/W`                                   (the integers `n ≤ N/W`),
  `∑_{d ≥ Z} ⌊N/d²⌋`                       (failure of (G1)),
  `(4N + 4Z)/μ`                           (failure of (G2)),
  `∑_{p ∈ [Y₁, Y₂]} ⌊N/p⌋`                 (failure of (G3)),
  `ε·2^κ·N`                               (failure of (G4)),
  `largePrimeBound N R₁ β γ`              (primes `r ≥ R₁`, Proposition 6.1),
  `6·C·N·(log₂ N + 1)/(K·log₂ Z)`          (primes `K < r < R₁`, Proposition 6.2).

The second half of the file bounds the three finite sums by closed expressions.
-/
import PowerfreeAliquot.Statements
import PowerfreeAliquot.MediumPrimes
import PowerfreeAliquot.Chebyshev

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- **Proposition 6.3 for explicit parameters.**  See the header of this file. -/
theorem card_tailSet_le {N Z κ μ W Θ β γ R₁ R₂ Ω Y₁ Y₂ K C : ℕ} {ε : ℚ}
    (hBT : BrunTitchmarsh C)
    (hZ : 2 < Z) (hκ : 2 * κ ≤ Z) (hβ : 0 < β) (hγ : 0 < γ) (hΘ : 1 < Θ)
    (hΩ : 2 * κ * β * γ ≤ Ω) (hR₁pos : 0 < R₁) (hR₁ : 2 * κ * γ ≤ R₁)
    (hR₂ : N * Nat.log 2 N < (R₂ + 1) ^ 2) (hY₂ : R₂ * β ≤ Y₂)
    (hY₁ : Y₁ * R₂ ≤ Θ * (2 * κ * γ)) (hNZ : N < Z ^ (κ + 1))
    (hΘN : Θ * Z ^ μ * W ≤ N) (hR₁Z : R₁ ^ 8 ≤ Z) (hK : 1 ≤ K) (hμ : 0 < μ) (hW : 0 < W)
    (hε : ∀ R, 1 ≤ R → R ≤ N → ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q ≤ ε) :
    ((tailSet K N).card : ℚ) ≤
      1 + (N : ℚ) / W + ((∑ d ∈ Icc Z N, N / d ^ 2 : ℕ) : ℚ) + (4 * (N : ℚ) + 4 * Z) / μ +
        ((∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p : ℕ) : ℚ) + ε * 2 ^ κ * N +
        ((largePrimeBound N R₁ β γ : ℕ) : ℚ) +
        6 * C * N * ((Nat.log 2 N : ℚ) + 1) / (K * Nat.log 2 Z) := by
  classical
  obtain ⟨A₀, hA₀⟩ : ∃ A, A = (tailSet K N).filter (fun n => n * W ≤ N) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => ∃ p, p.Prime ∧ Z ≤ p ∧ p ^ 2 ∣ n) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => N < n * W ∧ (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
        ∏ p ∈ largePrimes Z n, p < Θ) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => ∃ p, p.Prime ∧ p ∣ n ∧ Y₁ ≤ p ∧ p ≤ Y₂) := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
        ∃ q ∈ largePrimes Z n, ∃ T, T ⊆ (largePrimes Z n).erase q ∧
          q < Ω * ∏ p ∈ T, p ∧ ∏ p ∈ T, p < Ω * q) := ⟨_, rfl⟩
  obtain ⟨A₅, hA₅⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => 2 ≤ n ∧ IsGood Z Y₁ Y₂ Θ Ω n ∧ ∃ r, r.Prime ∧ R₁ ≤ r ∧ r ^ 2 ∣ s n) :=
    ⟨_, rfl⟩
  obtain ⟨A₆, hA₆⟩ : ∃ A, A = (tailSet K N).filter
      (fun n => (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧ (largePrimes Z n).Nonempty ∧
        ∃ r, r.Prime ∧ K < r ∧ r < R₁ ∧ r ^ 2 ∣ s n) := ⟨_, rfl⟩
  -- the cover
  have hcover : tailSet K N ⊆ {1} ∪ A₀ ∪ A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ := by
    intro n hn
    obtain ⟨⟨hn1, hnN⟩, r, hr, hKr, hr2⟩ := mem_tailSet.1 hn
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases h1 : n = 1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))
    by_cases h0 : n * W ≤ N
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))))
      rw [hA₀]
      exact Finset.mem_filter.2 ⟨hn, h0⟩
    by_cases hg1 : ∃ p, p.Prime ∧ Z ≤ p ∧ p ^ 2 ∣ n
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
      rw [hA₁]
      exact Finset.mem_filter.2 ⟨hn, hg1⟩
    have hG1 : ∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n := fun p hp hZp hpn => hg1 ⟨p, hp, hZp, hpn⟩
    by_cases hg2 : ∏ p ∈ largePrimes Z n, p < Θ
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
      rw [hA₂]
      exact Finset.mem_filter.2 ⟨hn, not_le.1 h0, hG1, hg2⟩
    by_cases hg3 : ∃ p, p.Prime ∧ p ∣ n ∧ Y₁ ≤ p ∧ p ≤ Y₂
    · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      rw [hA₃]
      exact Finset.mem_filter.2 ⟨hn, hg3⟩
    by_cases hg4 : ∃ q ∈ largePrimes Z n, ∃ T, T ⊆ (largePrimes Z n).erase q ∧
        q < Ω * ∏ p ∈ T, p ∧ ∏ p ∈ T, p < Ω * q
    · refine Or.inl (Or.inl (Or.inr ?_))
      rw [hA₄]
      exact Finset.mem_filter.2 ⟨hn, hG1, hg4⟩
    have hgood : IsGood Z Y₁ Y₂ Θ Ω n :=
      { g1 := hG1
        g2 := not_lt.1 hg2
        g3 := fun p hp hpn hY => by
          by_contra hle
          exact hg3 ⟨p, hp, hpn, hY, not_lt.1 hle⟩
        g4 := fun q hq T hT hqT => hg4 ⟨q, hq, T, hT, hqT.1, hqT.2⟩ }
    by_cases hrR : R₁ ≤ r
    · refine Or.inl (Or.inr ?_)
      rw [hA₅]
      exact Finset.mem_filter.2 ⟨hn, by omega, hgood, r, hr, hrR, hr2⟩
    · refine Or.inr ?_
      rw [hA₆]
      have hne : (largePrimes Z n).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h2 := hgood.g2
        rw [hemp, Finset.prod_empty] at h2
        omega
      exact Finset.mem_filter.2 ⟨hn, hG1, hne, r, hr, hKr, not_le.1 hrR, hr2⟩
  have hcardN : (tailSet K N).card ≤
      1 + A₀.card + A₁.card + A₂.card + A₃.card + A₄.card + A₅.card + A₆.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) A₆
    have h3 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
    have h4 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁ ∪ A₂ ∪ A₃) A₄
    have h5 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁ ∪ A₂) A₃
    have h6 := Finset.card_union_le ({1} ∪ A₀ ∪ A₁) A₂
    have h7 := Finset.card_union_le ({1} ∪ A₀) A₁
    have h8 := Finset.card_union_le ({1} : Finset ℕ) A₀
    have h9 : ({1} : Finset ℕ).card = 1 := Finset.card_singleton 1
    omega
  -- the individual bounds
  have hmem : ∀ n ∈ tailSet K N, 1 ≤ n ∧ n ≤ N := fun n hn => (mem_tailSet.1 hn).1
  have hc0 : (A₀.card : ℚ) ≤ (N : ℚ) / W := by
    have h1 : A₀ ⊆ Icc 1 (N / W) := by
      intro n hn
      rw [hA₀] at hn
      obtain ⟨hnT, hnW⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨(hmem n hnT).1, (Nat.le_div_iff_mul_le hW).2 hnW⟩
    have h2 : A₀.card ≤ N / W := by
      have h3 := Finset.card_le_card h1
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h3
      exact h3
    calc (A₀.card : ℚ) ≤ ((N / W : ℕ) : ℚ) := by exact_mod_cast h2
      _ ≤ (N : ℚ) * ((1 : ℚ) / W) := cast_div_le_mul_one_div N W
      _ = (N : ℚ) / W := by rw [mul_one_div]
  have hc1 : A₁.card ≤ ∑ d ∈ Icc Z N, N / d ^ 2 := by
    apply card_le_of_sq_dvd N Z A₁
    intro n hn
    rw [hA₁] at hn
    obtain ⟨hnT, p, -, hZp, hpn⟩ := Finset.mem_filter.1 hn
    exact ⟨(hmem n hnT).1, (hmem n hnT).2, p, hZp, hpn⟩
  have hc2 : (A₂.card : ℚ) ≤ (4 * (N : ℚ) + 4 * Z) / μ := by
    have h1 : μ * A₂.card ≤ 4 * N + 4 * Z := by
      apply card_not_g2_le (by omega : 2 ≤ Z) hΘN A₂
      intro n hn
      rw [hA₂] at hn
      obtain ⟨hnT, hW', hG1, hT⟩ := Finset.mem_filter.1 hn
      exact ⟨(hmem n hnT).1, (hmem n hnT).2, hW', hG1, hT⟩
    have hμQ : (0 : ℚ) < (μ : ℚ) := by exact_mod_cast hμ
    rw [le_div_iff₀ hμQ]
    have h2 : ((μ * A₂.card : ℕ) : ℚ) ≤ ((4 * N + 4 * Z : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hc3 : A₃.card ≤ ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p := by
    apply card_not_g3_le N Y₁ Y₂ A₃
    intro n hn
    rw [hA₃] at hn
    obtain ⟨hnT, h⟩ := Finset.mem_filter.1 hn
    exact ⟨(hmem n hnT).1, (hmem n hnT).2, h⟩
  have hc4 : (A₄.card : ℚ) ≤ ε * 2 ^ κ * N := by
    apply card_not_g4_le hZ hNZ hε A₄
    intro n hn
    rw [hA₄] at hn
    obtain ⟨hnT, hG1, h⟩ := Finset.mem_filter.1 hn
    exact ⟨(hmem n hnT).1, (hmem n hnT).2, hG1, h⟩
  have hc5 : A₅.card ≤ largePrimeBound N R₁ β γ := by
    apply card_good_large_primes_le hZ hκ hβ hγ hΘ hΩ hR₁pos hR₁ hR₂ hY₂ hY₁ hNZ A₅
    intro n hn
    rw [hA₅] at hn
    obtain ⟨hnT, h2, hgood, h⟩ := Finset.mem_filter.1 hn
    exact ⟨h2, (hmem n hnT).2, hgood, h⟩
  have hc6 : (A₆.card : ℚ) ≤ 6 * C * N * ((Nat.log 2 N : ℚ) + 1) / (K * Nat.log 2 Z) := by
    apply card_medium_primes_le hBT (by omega : 2 ≤ Z) hR₁Z hK A₆
    intro n hn
    rw [hA₆] at hn
    obtain ⟨hnT, hG1, hne, h⟩ := Finset.mem_filter.1 hn
    exact ⟨(hmem n hnT).1, (hmem n hnT).2, hG1, hne, h⟩
  have hcardQ : ((tailSet K N).card : ℚ) ≤
      1 + (A₀.card : ℚ) + A₁.card + A₂.card + A₃.card + A₄.card + A₅.card + A₆.card := by
    exact_mod_cast hcardN
  have hc1Q : (A₁.card : ℚ) ≤ ((∑ d ∈ Icc Z N, N / d ^ 2 : ℕ) : ℚ) := by exact_mod_cast hc1
  have hc3Q : (A₃.card : ℚ) ≤ ((∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p : ℕ) : ℚ) := by
    exact_mod_cast hc3
  have hc5Q : (A₅.card : ℚ) ≤ ((largePrimeBound N R₁ β γ : ℕ) : ℚ) := by exact_mod_cast hc5
  linarith

/-! ### Closed bounds for the finite sums -/

/-- `∑_{d = Z}^{N} ⌊N/d²⌋ ≤ 2N/Z` for `Z ≥ 2`. -/
theorem sum_div_sq_le (N : ℕ) {Z : ℕ} (hZ : 2 ≤ Z) :
    ((∑ d ∈ Icc Z N, N / d ^ 2 : ℕ) : ℚ) ≤ 2 * (N : ℚ) / Z := by
  have hset : Icc Z N = Ioc (Z - 1) N := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hZ1 : (0 : ℚ) < ((Z - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < Z - 1)
  have hZQ : (0 : ℚ) < (Z : ℚ) := by exact_mod_cast (by omega : 0 < Z)
  have h1 : ∑ d ∈ Ioc (Z - 1) N, (1 : ℚ) / ((d : ℚ) ^ 2) ≤ 1 / ((Z - 1 : ℕ) : ℚ) :=
    sum_inv_sq_Ioc_le (Z - 1) N (by omega)
  have h2 : (1 : ℚ) / ((Z - 1 : ℕ) : ℚ) ≤ 2 / (Z : ℚ) := by
    rw [div_le_div_iff₀ hZ1 hZQ]
    have h3 : (Z : ℚ) ≤ 2 * ((Z - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : Z ≤ 2 * (Z - 1))
    linarith
  rw [Nat.cast_sum, hset]
  calc ∑ d ∈ Ioc (Z - 1) N, ((N / d ^ 2 : ℕ) : ℚ)
      ≤ ∑ d ∈ Ioc (Z - 1) N, (N : ℚ) * ((1 : ℚ) / ((d : ℚ) ^ 2)) := by
        apply Finset.sum_le_sum
        intro d _
        have h4 := cast_div_le_mul_one_div N (d ^ 2)
        push_cast at h4
        exact h4
    _ = (N : ℚ) * ∑ d ∈ Ioc (Z - 1) N, (1 : ℚ) / ((d : ℚ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ (N : ℚ) * (2 / (Z : ℚ)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)
    _ = 2 * (N : ℚ) / Z := by ring

/-- `∑_{p ∈ P} ⌊N/p⌋ ≤ N · ∑_{p ∈ P} 1/p`. -/
theorem sum_div_le_mul_sum_inv (N : ℕ) (P : Finset ℕ) :
    ((∑ p ∈ P, N / p : ℕ) : ℚ) ≤ (N : ℚ) * ∑ p ∈ P, (1 : ℚ) / p := by
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun p _ => cast_div_le_mul_one_div N p)

/-- A closed bound for `largePrimeBound`. -/
theorem largePrimeBound_le {N R₁ β γ : ℕ} (hR₁ : 2 ≤ R₁) (hβ : 0 < β) (hγ : 0 < γ) :
    ((largePrimeBound N R₁ β γ : ℕ) : ℚ) ≤
      2 * (N : ℚ) / R₁ + (N : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2) / R₁ +
        (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
          ((Nat.log 2 N : ℚ) + 1) := by
  have hR₁Q : (0 : ℚ) < (R₁ : ℚ) := by exact_mod_cast (by omega : 0 < R₁)
  have hβQ : (0 : ℚ) < (β : ℚ) := by exact_mod_cast hβ
  have hγQ : (0 : ℚ) < (γ : ℚ) := by exact_mod_cast hγ
  have hL : (0 : ℚ) ≤ (Nat.log 2 N : ℚ) := Nat.cast_nonneg _
  have hN : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg _
  unfold largePrimeBound
  push_cast
  -- first term
  have h1 : ((∑ d ∈ Icc R₁ N, N / d ^ 2 : ℕ) : ℚ) ≤ 2 * (N : ℚ) / R₁ := sum_div_sq_le N hR₁
  rw [Nat.cast_sum] at h1
  -- second term
  have h2 : ((N / R₁ : ℕ) : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2) ≤
      (N : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2) / R₁ := by
    have h3 := cast_div_le_mul_one_div N R₁
    calc ((N / R₁ : ℕ) : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2)
        ≤ ((N : ℚ) * ((1 : ℚ) / R₁)) * (2 * (Nat.log 2 N : ℚ) + 2) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (N : ℚ) * (2 * (Nat.log 2 N : ℚ) + 2) / R₁ := by ring
  -- third term: the inner sum for a fixed `r`
  have hinner : ∀ r ∈ Icc R₁ N,
      ∑ B ∈ Icc 1 (N / (r * β)), (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1) ≤
        (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) * ((1 : ℚ) / r) := by
    intro r hr
    have hr1 : R₁ ≤ r := (Finset.mem_Icc.1 hr).1
    have hrQ : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    have hterm : ∀ B ∈ Icc 1 (N / (r * β)),
        (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1) ≤
          2 * (N : ℚ) / (γ * r) * ((1 : ℚ) / B) + 1 := by
      intro B hB
      have hB1 : 1 ≤ B := (Finset.mem_Icc.1 hB).1
      have hBQ : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB1
      have e1 := cast_div_le_mul_one_div (2 * (N / B) * (r / γ)) (r ^ 2)
      have e2 := cast_div_le_mul_one_div N B
      have e3 := cast_div_le_mul_one_div r γ
      have e2' : (0 : ℚ) ≤ ((N / B : ℕ) : ℚ) := Nat.cast_nonneg _
      have e3' : (0 : ℚ) ≤ ((r / γ : ℕ) : ℚ) := Nat.cast_nonneg _
      have e4 : ((N / B : ℕ) : ℚ) * ((r / γ : ℕ) : ℚ) ≤
          ((N : ℚ) * ((1 : ℚ) / B)) * ((r : ℚ) * ((1 : ℚ) / γ)) :=
        mul_le_mul e2 e3 e3' (by positivity)
      push_cast at e1
      have e5 : 2 * ((N / B : ℕ) : ℚ) * ((r / γ : ℕ) : ℚ) * ((1 : ℚ) / (r : ℚ) ^ 2) ≤
          2 * (((N : ℚ) * ((1 : ℚ) / B)) * ((r : ℚ) * ((1 : ℚ) / γ))) * ((1 : ℚ) / (r : ℚ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      have e6 : 2 * (((N : ℚ) * ((1 : ℚ) / B)) * ((r : ℚ) * ((1 : ℚ) / γ))) *
          ((1 : ℚ) / (r : ℚ) ^ 2) = 2 * (N : ℚ) / (γ * r) * ((1 : ℚ) / B) := by
        field_simp
      linarith
    calc ∑ B ∈ Icc 1 (N / (r * β)), (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1)
        ≤ ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N : ℚ) / (γ * r) * ((1 : ℚ) / B) + 1) :=
          Finset.sum_le_sum hterm
      _ = 2 * (N : ℚ) / (γ * r) * ∑ B ∈ Icc 1 (N / (r * β)), (1 : ℚ) / B +
            ((N / (r * β) : ℕ) : ℚ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul, mul_one]
          simp
      _ ≤ 2 * (N : ℚ) / (γ * r) * ((Nat.log 2 N : ℚ) + 1) + (N : ℚ) * ((1 : ℚ) / (r * β : ℕ)) := by
          have h3 : ∑ B ∈ Icc 1 (N / (r * β)), (1 : ℚ) / B ≤ (Nat.log 2 N : ℚ) + 1 := by
            have h4 := harmonic_le (N / (r * β))
            have h5 : Nat.log 2 (N / (r * β)) ≤ Nat.log 2 N :=
              Nat.log_mono_right (Nat.div_le_self N _)
            have h6 : ((Nat.log 2 (N / (r * β)) : ℕ) : ℚ) ≤ (Nat.log 2 N : ℚ) := by
              exact_mod_cast h5
            linarith
          have h7 := cast_div_le_mul_one_div N (r * β)
          have h8 : (0 : ℚ) ≤ 2 * (N : ℚ) / (γ * r) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h3 h8]
      _ = (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) * ((1 : ℚ) / r) := by
          push_cast
          field_simp
  have h3 : ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)),
      (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1) ≤
        (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
          ((Nat.log 2 N : ℚ) + 1) := by
    calc ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)),
          (((2 * (N / B) * (r / γ) / r ^ 2 : ℕ) : ℚ) + 1)
        ≤ ∑ r ∈ Icc R₁ N, (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
            ((1 : ℚ) / r) := Finset.sum_le_sum hinner
      _ = (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
            ∑ r ∈ Icc R₁ N, (1 : ℚ) / r := by rw [Finset.mul_sum]
      _ ≤ (2 * (N : ℚ) * ((Nat.log 2 N : ℚ) + 1) / γ + (N : ℚ) / β) *
            ((Nat.log 2 N : ℚ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ r ∈ Icc R₁ N, (1 : ℚ) / r ≤ ∑ r ∈ Icc 1 N, (1 : ℚ) / r :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun r hr => by
                    obtain ⟨h4, h5⟩ := Finset.mem_Icc.1 hr
                    exact Finset.mem_Icc.2 ⟨by omega, h5⟩)
                  (fun r _ _ => by positivity)
            _ ≤ (Nat.log 2 N : ℚ) + 1 := harmonic_le N
  linarith

end PowerfreeAliquot
