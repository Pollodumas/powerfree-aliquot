/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Theorem 1.1, assuming Brun–Titchmarsh and Dirichlet

`mainTheorem_of_hypotheses` : `BrunTitchmarsh C → DirichletDivergence → MainTheorem`.

This is Section 7 of the paper.  Given `M`, choose `m = 640·M`, `K = 96·C·M·m² + 8M + 2` and
`t = 4·M·K`.  An integer `n ≥ 2` with `𝒫(s(n)) ≠ 𝒫(n)` lies in one of four sets, each of which
contains at most `N/(4M)` integers `≤ N` for large `N`:

* `E₁` : for some prime `p ≤ K`, no prime `ℓ ≡ -1 (mod p^t)` of a fixed finite set divides `n`
  exactly once (`SmallPrimes.lean`, with `DirichletDivergence`);
* `E₂` : `p^t ∣ n` for some prime `p ≤ K`;
* `E₃` : `r² ∣ n` for some `r > K`;
* `E₄` : `r² ∣ s(n)` for some prime `r > K` (`tail_bound`, with `BrunTitchmarsh C`).

`conjecture_of_hypotheses` is the conjecture of Pollack and Singha Roy for every `k ≥ 2`, under
the same two hypotheses.
-/
import PowerfreeAliquot.Parameters
import PowerfreeAliquot.SmallPrimes
import PowerfreeAliquot.Corollary

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- Two integers have the same powerful part if their `p`-adic valuations agree at every prime
where one of them is at least `2`. -/
theorem powerfulPart_eq_of_factorization {a b : ℕ}
    (h : ∀ p, p.Prime → (2 ≤ a.factorization p ∨ 2 ≤ b.factorization p) →
      a.factorization p = b.factorization p) :
    powerfulPart a = powerfulPart b := by
  unfold powerfulPart
  have hmem : ∀ c : ℕ, ∀ p, p ∈ c.primeFactors.filter (fun p => 2 ≤ c.factorization p) ↔
      p.Prime ∧ 2 ≤ c.factorization p := by
    intro c p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, h2⟩
      exact ⟨Nat.prime_of_mem_primeFactors hp, h2⟩
    · rintro ⟨_, h2⟩
      refine ⟨?_, h2⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
  have hset : a.primeFactors.filter (fun p => 2 ≤ a.factorization p) =
      b.primeFactors.filter (fun p => 2 ≤ b.factorization p) := by
    ext p
    rw [hmem a p, hmem b p]
    constructor
    · rintro ⟨hp, h2⟩
      exact ⟨hp, by rw [← h p hp (Or.inl h2)]; exact h2⟩
    · rintro ⟨hp, h2⟩
      exact ⟨hp, by rw [h p hp (Or.inr h2)]; exact h2⟩
  rw [hset]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hpp, h2⟩ := (hmem b p).1 hp
  rw [h p hpp (Or.inr h2)]

/-- **Lemma 2.4(i).**  If a prime `ℓ ≡ -1 (mod p^t)` divides `n ≥ 2` exactly once and
`p^t ∤ n`, then `v_p(s(n)) = v_p(n)`. -/
theorem factorization_s_eq {p t ℓ n : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hmod : p ^ t ∣ ℓ + 1)
    (h1 : ℓ ∣ n) (h2 : ¬ ℓ ^ 2 ∣ n) (hn : 2 ≤ n) (hpt : ¬ p ^ t ∣ n) :
    (s n).factorization p = n.factorization p := by
  have hn0 : n ≠ 0 := by omega
  have hs0 : s n ≠ 0 := (s_pos (by omega)).ne'
  have hiff : ∀ j, j ≤ t → (p ^ j ∣ s n ↔ p ^ j ∣ n) :=
    fun j hj => pow_dvd_s_iff hℓ hmod h1 h2 hj
  have hlt : n.factorization p < t := by
    by_contra hge
    exact hpt ((hp.pow_dvd_iff_le_factorization hn0).2 (not_lt.1 hge))
  apply le_antisymm
  · by_contra hgt
    have h3 : n.factorization p + 1 ≤ (s n).factorization p := by omega
    have h4 : p ^ (n.factorization p + 1) ∣ s n := (hp.pow_dvd_iff_le_factorization hs0).2 h3
    have h5 : p ^ (n.factorization p + 1) ∣ n := (hiff _ (by omega)).1 h4
    have h6 := (hp.pow_dvd_iff_le_factorization hn0).1 h5
    omega
  · have h3 : p ^ (n.factorization p) ∣ n := (hp.pow_dvd_iff_le_factorization hn0).2 (le_refl _)
    have h4 : p ^ (n.factorization p) ∣ s n := (hiff _ hlt.le).2 h3
    exact (hp.pow_dvd_iff_le_factorization hs0).1 h4

/-- The integers `n ≤ N` divisible by `p^t` for some `2 ≤ p ≤ K`. -/
theorem card_le_of_small_prime_pow_dvd (N K t : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∃ p, 2 ≤ p ∧ p ≤ K ∧ p ^ t ∣ n) :
    S.card ≤ K * (N / 2 ^ t) := by
  classical
  have hsub : S ⊆ (Icc 2 K).biUnion (fun p => (Ioc 0 N).filter (fun x => p ^ t ∣ x)) := by
    intro n hn
    obtain ⟨h1, h2, p, hp2, hpK, hd⟩ := hS n hn
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_Icc.2 ⟨hp2, hpK⟩,
      Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, h2⟩, hd⟩⟩
  calc S.card ≤ ((Icc 2 K).biUnion (fun p => (Ioc 0 N).filter (fun x => p ^ t ∣ x))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Icc 2 K, ((Ioc 0 N).filter (fun x => p ^ t ∣ x)).card := Finset.card_biUnion_le
    _ = ∑ p ∈ Icc 2 K, N / p ^ t :=
        Finset.sum_congr rfl (fun p _ => Nat.Ioc_filter_dvd_card_eq_div N (p ^ t))
    _ ≤ ∑ _p ∈ Icc 2 K, N / 2 ^ t := by
        apply Finset.sum_le_sum
        intro p hp
        have h2p : 2 ≤ p := (Finset.mem_Icc.1 hp).1
        exact Nat.div_le_div_left (Nat.pow_le_pow_left h2p t) (by positivity)
    _ = (K + 1 - 2) * (N / 2 ^ t) := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    _ ≤ K * (N / 2 ^ t) := Nat.mul_le_mul_right _ (by omega)

/-- **Theorem 1.1**, assuming the Brun–Titchmarsh inequality and Dirichlet's theorem in the
form of `DirichletDivergence`. -/
theorem mainTheorem_of_hypotheses {C : ℕ} (hBT : BrunTitchmarsh C) (hD : DirichletDivergence) :
    MainTheorem := by
  classical
  intro M hM
  obtain ⟨m, hmdef⟩ : ∃ m, m = 640 * M := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = 96 * C * M * m ^ 2 + 8 * M + 2 := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t, t = 4 * M * K := ⟨_, rfl⟩
  have hm8 : 8 ≤ m := by omega
  have hK2 : 2 ≤ K := by omega
  obtain ⟨N₁, hN₁⟩ := tail_bound hBT m K hm8 (by omega)
  have hL : ∀ p : ℕ, ∃ 𝓛 : Finset ℕ, 0 < p →
      (∀ ℓ ∈ 𝓛, ℓ.Prime ∧ p ^ t ∣ ℓ + 1 ∧ 16 * M * K + 2 ≤ ℓ) ∧
        ((16 * M * K : ℕ) : ℚ) ≤ ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ := by
    intro p
    by_cases hp : 0 < p
    · obtain ⟨𝓛, h1, h2⟩ :=
        exists_large_primes hD (p ^ t) (pow_pos hp t) (16 * M * K) (16 * M * K + 2)
      exact ⟨𝓛, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose 𝓛 h𝓛 using hL
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ p ∈ Icc 1 K, 2 ^ (𝓛 p).card := ⟨_, rfl⟩
  refine ⟨max N₁ (16 * M * K * G), fun N hN => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNG : 16 * M * K * G ≤ N := le_trans (le_max_right _ _) hN
  have hMQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hNQ : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have h16 : (0 : ℚ) < 16 * (M : ℚ) * K := by positivity
  -- the sets
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℕ → Finset ℕ, E₁ = fun p => (mainExceptions N).filter
      (fun n => ∀ ℓ ∈ 𝓛 p, ¬ (ℓ ∣ n ∧ ¬ ℓ ^ 2 ∣ n)) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = (mainExceptions N).filter
      (fun n => ∃ p, 2 ≤ p ∧ p ≤ K ∧ p ^ t ∣ n) := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ E₃, E₃ = (mainExceptions N).filter
      (fun n => ∃ d, K + 1 ≤ d ∧ d ^ 2 ∣ n) := ⟨_, rfl⟩
  have hmemE : ∀ n ∈ mainExceptions N, 2 ≤ n ∧ n ≤ N := by
    intro n hn
    obtain ⟨⟨h1, h2⟩, hne⟩ := mem_mainExceptions.1 hn
    refine ⟨?_, h2⟩
    by_contra hlt
    have h3 : n = 1 := by omega
    subst h3
    apply hne
    simp [powerfulPart, s_one]
  -- the cover
  have hcover : mainExceptions N ⊆
      ((Icc 1 K).filter Nat.Prime).biUnion E₁ ∪ E₂ ∪ E₃ ∪ tailSet K N := by
    intro n hn
    obtain ⟨hn2, hnN⟩ := hmemE n hn
    obtain ⟨-, hne⟩ := mem_mainExceptions.1 hn
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hn1, hn2'⟩, hn3⟩, hn4⟩ := hnot
    apply hne
    apply powerfulPart_eq_of_factorization
    intro p hp hor
    have hn0 : n ≠ 0 := by omega
    have hs0 : s n ≠ 0 := (s_pos (by omega)).ne'
    by_cases hpK : p ≤ K
    · have hpt : ¬ p ^ t ∣ n := by
        intro hd
        apply hn2'
        rw [hE₂]
        exact Finset.mem_filter.2 ⟨hn, p, hp.two_le, hpK, hd⟩
      have hex : ∃ ℓ ∈ 𝓛 p, ℓ ∣ n ∧ ¬ ℓ ^ 2 ∣ n := by
        by_contra hno
        apply hn1
        refine Finset.mem_biUnion.2
          ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.pos, hpK⟩, hp⟩, ?_⟩
        rw [hE₁]
        exact Finset.mem_filter.2 ⟨hn, fun ℓ hℓ hd => hno ⟨ℓ, hℓ, hd⟩⟩
      obtain ⟨ℓ, hℓ, hℓn, hℓ2⟩ := hex
      obtain ⟨hℓp, hmod, -⟩ := (h𝓛 p hp.pos).1 ℓ hℓ
      exact factorization_s_eq hp hℓp hmod hℓn hℓ2 hn2 hpt
    · exfalso
      have hpK' : K < p := not_le.1 hpK
      rcases hor with h2 | h2
      · apply hn4
        exact mem_tailSet.2 ⟨⟨by omega, hnN⟩, p, hp, hpK',
          (hp.pow_dvd_iff_le_factorization hs0).2 h2⟩
      · apply hn3
        rw [hE₃]
        exact Finset.mem_filter.2
          ⟨hn, p, by omega, (hp.pow_dvd_iff_le_factorization hn0).2 h2⟩
  have hcardN : (mainExceptions N).card ≤
      ∑ p ∈ (Icc 1 K).filter Nat.Prime, (E₁ p).card + E₂.card + E₃.card +
        (tailSet K N).card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (((Icc 1 K).filter Nat.Prime).biUnion E₁ ∪ E₂ ∪ E₃)
      (tailSet K N)
    have h3 := Finset.card_union_le (((Icc 1 K).filter Nat.Prime).biUnion E₁ ∪ E₂) E₃
    have h4 := Finset.card_union_le (((Icc 1 K).filter Nat.Prime).biUnion E₁) E₂
    have h5 : (((Icc 1 K).filter Nat.Prime).biUnion E₁).card ≤
        ∑ p ∈ (Icc 1 K).filter Nat.Prime, (E₁ p).card := Finset.card_biUnion_le
    omega
  -- E₁
  have hc1 : ∀ p ∈ (Icc 1 K).filter Nat.Prime,
      ((E₁ p).card : ℚ) ≤ (N : ℚ) / (4 * M * K) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    obtain ⟨h𝓛1, h𝓛2⟩ := h𝓛 p hpp.pos
    have h1 := card_no_exact_prime_le (N := N) (by omega : 2 ≤ 16 * M * K + 2) (𝓛 p)
      (fun ℓ hℓ => ⟨(h𝓛1 ℓ hℓ).1, (h𝓛1 ℓ hℓ).2.2⟩) (E₁ p)
      (by
        intro n hn
        rw [hE₁] at hn
        obtain ⟨hnE, hno⟩ := Finset.mem_filter.1 hn
        have h2 := (hmemE n hnE).1
        exact ⟨by omega, (hmemE n hnE).2, hno⟩)
    have hS : (16 : ℚ) * M * K ≤ 1 + ∑ ℓ ∈ 𝓛 p, (1 : ℚ) / ℓ := by
      have h2 := h𝓛2
      push_cast at h2
      linarith
    have hi : (N : ℚ) / (1 + ∑ ℓ ∈ 𝓛 p, (1 : ℚ) / ℓ) ≤ (N : ℚ) / (16 * M * K) :=
      div_le_div_of_nonneg_left hNQ h16 hS
    have hii : (2 : ℚ) ^ (𝓛 p).card ≤ (N : ℚ) / (16 * M * K) := by
      rw [le_div_iff₀ h16]
      have h2 : 2 ^ (𝓛 p).card ≤ G := by
        rw [hG]
        exact Finset.single_le_sum (f := fun p => 2 ^ (𝓛 p).card)
          (fun _ _ => Nat.zero_le _) hpI
      have h3 : 2 ^ (𝓛 p).card * (16 * M * K) ≤ N := by
        calc 2 ^ (𝓛 p).card * (16 * M * K) ≤ G * (16 * M * K) := Nat.mul_le_mul_right _ h2
          _ = 16 * M * K * G := by ring
          _ ≤ N := hNG
      exact_mod_cast h3
    have hiii : 2 * (N : ℚ) / ((16 * M * K + 2 : ℕ) : ℚ) ≤ 2 * (N : ℚ) / (16 * M * K) := by
      apply div_le_div_of_nonneg_left (by positivity) h16
      push_cast
      linarith
    have hsum : (N : ℚ) / (16 * M * K) + (N : ℚ) / (16 * M * K) + 2 * (N : ℚ) / (16 * M * K) =
        (N : ℚ) / (4 * M * K) := by
      field_simp
      ring
    linarith
  have hc1sum : ((∑ p ∈ (Icc 1 K).filter Nat.Prime, (E₁ p).card : ℕ) : ℚ) ≤
      (N : ℚ) / (4 * M) := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ (Icc 1 K).filter Nat.Prime, ((E₁ p).card : ℚ)
        ≤ ∑ _p ∈ (Icc 1 K).filter Nat.Prime, (N : ℚ) / (4 * M * K) := Finset.sum_le_sum hc1
      _ = (((Icc 1 K).filter Nat.Prime).card : ℚ) * ((N : ℚ) / (4 * M * K)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℚ) * ((N : ℚ) / (4 * M * K)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : ((Icc 1 K).filter Nat.Prime).card ≤ K := by
            have h2 := Finset.card_le_card (Finset.filter_subset Nat.Prime (Icc 1 K))
            rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
            exact h2
          exact_mod_cast h1
      _ = (N : ℚ) / (4 * M) := by
          field_simp
  -- E₂
  have hc2 : (E₂.card : ℚ) ≤ (N : ℚ) / (4 * M) := by
    have h1 : E₂.card ≤ K * (N / 2 ^ t) := by
      apply card_le_of_small_prime_pow_dvd N K t E₂
      intro n hn
      rw [hE₂] at hn
      obtain ⟨hnE, h⟩ := Finset.mem_filter.1 hn
      have h2 := (hmemE n hnE).1
      exact ⟨by omega, (hmemE n hnE).2, h⟩
    have h2 : (4 : ℚ) * M * K ≤ ((2 ^ t : ℕ) : ℚ) := by
      have h3 : 4 * M * K ≤ 2 ^ t := by
        rw [htdef]
        exact Nat.lt_two_pow_self.le
      exact_mod_cast h3
    have hT : (0 : ℚ) < ((2 ^ t : ℕ) : ℚ) := by exact_mod_cast (by positivity : 0 < 2 ^ t)
    have h4 := cast_div_le_mul_one_div N (2 ^ t)
    calc (E₂.card : ℚ) ≤ ((K * (N / 2 ^ t) : ℕ) : ℚ) := by exact_mod_cast h1
      _ = (K : ℚ) * ((N / 2 ^ t : ℕ) : ℚ) := by rw [Nat.cast_mul]
      _ ≤ (K : ℚ) * ((N : ℚ) * (1 / ((2 ^ t : ℕ) : ℚ))) :=
          mul_le_mul_of_nonneg_left h4 hKQ.le
      _ ≤ (N : ℚ) / (4 * M) := by
          rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ hT (by positivity)]
          have h5 := mul_le_mul_of_nonneg_left h2 hNQ
          linarith
  -- E₃
  have hc3 : (E₃.card : ℚ) ≤ (N : ℚ) / (4 * M) := by
    have h1 : E₃.card ≤ ∑ d ∈ Icc (K + 1) N, N / d ^ 2 := by
      apply card_le_of_sq_dvd N (K + 1) E₃
      intro n hn
      rw [hE₃] at hn
      obtain ⟨hnE, h⟩ := Finset.mem_filter.1 hn
      have h2 := (hmemE n hnE).1
      exact ⟨by omega, (hmemE n hnE).2, h⟩
    have h2 := sum_div_sq_le N (Z := K + 1) (by omega)
    have h3 : (8 : ℚ) * M ≤ ((K + 1 : ℕ) : ℚ) := by
      have h4 : 8 * M ≤ K + 1 := by omega
      exact_mod_cast h4
    have hK1 : (0 : ℚ) < ((K + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < K + 1)
    calc (E₃.card : ℚ) ≤ ((∑ d ∈ Icc (K + 1) N, N / d ^ 2 : ℕ) : ℚ) := by exact_mod_cast h1
      _ ≤ 2 * (N : ℚ) / ((K + 1 : ℕ) : ℚ) := h2
      _ ≤ (N : ℚ) / (4 * M) := by
          rw [div_le_div_iff₀ hK1 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_left h3 hNQ
          linarith
  -- E₄
  have hc4 : ((tailSet K N).card : ℚ) ≤ (N : ℚ) / (4 * M) := by
    have h1 := hN₁ N hNN₁
    have hmQ' : (m : ℚ) = 640 * M := by
      rw [hmdef]
      push_cast
      ring
    have h80 : 80 / (m : ℚ) = 1 / (8 * M) := by
      rw [hmQ']
      field_simp
      ring
    have h96 : 12 * (C : ℚ) * (m : ℚ) ^ 2 / K ≤ 1 / (8 * M) := by
      rw [div_le_div_iff₀ hKQ (by positivity)]
      have h2 : 96 * C * M * m ^ 2 ≤ K := by omega
      have h3 : (96 : ℚ) * C * M * (m : ℚ) ^ 2 ≤ K := by exact_mod_cast h2
      linarith
    calc ((tailSet K N).card : ℚ) ≤ (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N := h1
      _ ≤ (1 / (8 * M) + 1 / (8 * M)) * N := by
          apply mul_le_mul_of_nonneg_right _ hNQ
          linarith [h80.le]
      _ = (N : ℚ) / (4 * M) := by
          field_simp
          ring
  -- conclusion
  have hfinalQ : ((mainExceptions N).card : ℚ) ≤ 4 * ((N : ℚ) / (4 * M)) := by
    have h1 : ((mainExceptions N).card : ℚ) ≤
        ((∑ p ∈ (Icc 1 K).filter Nat.Prime, (E₁ p).card : ℕ) : ℚ) + E₂.card + E₃.card +
          (tailSet K N).card := by exact_mod_cast hcardN
    linarith
  have h4 : 4 * ((N : ℚ) / (4 * M)) = (N : ℚ) / M := by
    field_simp
  rw [h4] at hfinalQ
  have hres : (M : ℚ) * ((mainExceptions N).card : ℚ) ≤ N := by
    calc (M : ℚ) * ((mainExceptions N).card : ℚ) ≤ (M : ℚ) * ((N : ℚ) / M) :=
          mul_le_mul_of_nonneg_left hfinalQ hMQ.le
      _ = N := by
          field_simp
  exact_mod_cast hres

/-- **The conjecture of Pollack and Singha Roy** for every `k ≥ 2`, assuming the
Brun–Titchmarsh inequality and Dirichlet's theorem. -/
theorem conjecture_of_hypotheses {C : ℕ} (hBT : BrunTitchmarsh C) (hD : DirichletDivergence)
    (k : ℕ) (hk : 2 ≤ k) : PollackSinghaRoyConjecture k :=
  conjecture_of_mainTheorem (mainTheorem_of_hypotheses hBT hD) k hk

end PowerfreeAliquot
