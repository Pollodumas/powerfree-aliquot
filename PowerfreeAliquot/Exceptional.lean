/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The exceptional set (Lemma 4.1), counting part

Bounds for the number of integers `1 ≤ n ≤ N` at which one of the conditions (G1)–(G4) fails.

* (G1) fails:  `card_le_of_sq_dvd` (file `LargePrimes.lean`).
* (G2) fails:  `card_not_g2_le`.  For `Θ·Z^μ·W ≤ N`, the `n > N/W` satisfying (G1) whose large
  primes have product `< Θ` have `Z`-smooth part `> Z^μ`, and
  `μ · #{n ≤ N : smooth part of n > Z^μ} ≤ 4N + 4Z` (`card_smoothPart_gt_le`).
  The proof compares the `Z`-smooth part of `N!` with a power of `Z!`, by Legendre's formula.
  It replaces the use of Mertens' theorem in the paper.
* (G3) fails:  `card_not_g3_le`, a sum of `⌊N/p⌋` over the primes `p ∈ [Y₁, Y₂]`.
* (G4) fails:  `card_not_g4_le`.  If `∑ 1/q ≤ ε` over the primes `q ≥ Z` with `R/Ω < q < Ω·R`,
  uniformly in `R`, the number of such `n` is at most `ε·2^κ·N`, where `κ` bounds the number of
  primes `≥ Z` dividing an integer `≤ N`.  The factor `2^κ` comes from counting, for each `n`,
  the squarefree divisors of `n` with all prime factors `≥ Z`; it replaces the bound for
  `∑ 1/R` obtained in the paper from Mertens' theorem.

No analytic input is used in this file.
-/
import Mathlib.Data.Nat.Choose.Factorization
import PowerfreeAliquot.PropLarge

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-! ### The smooth part -/

/-- The `Z`-smooth part of `n`: the product of `p ^ v_p(n)` over the primes `p < Z`. -/
def smoothPart (Z n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p < Z), p ^ n.factorization p

theorem smoothPart_pos (Z n : ℕ) : 0 < smoothPart Z n :=
  Finset.prod_pos (fun _ hp => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _)

theorem smoothPart_mul_rough {Z n : ℕ} (hn : n ≠ 0) :
    n = smoothPart Z n * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < Z), p ^ n.factorization p := by
  unfold smoothPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_primeFactors_pow_factorization hn

theorem smoothPart_dvd {Z n : ℕ} (hn : n ≠ 0) : smoothPart Z n ∣ n :=
  Dvd.intro _ (smoothPart_mul_rough hn).symm

/-- Under (G1), `n` is its `Z`-smooth part times the product of its primes `≥ Z`. -/
theorem eq_smoothPart_mul_prod_largePrimes {Z n : ℕ} (hn : n ≠ 0)
    (hG1 : ∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) :
    n = smoothPart Z n * ∏ p ∈ largePrimes Z n, p := by
  have h2 : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < Z), p ^ n.factorization p =
      ∏ p ∈ largePrimes Z n, p := by
    have hset : n.primeFactors.filter (fun p => ¬ p < Z) = largePrimes Z n := by
      ext p
      simp [largePrimes, not_lt]
    rw [hset]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpp, hpn, -, hZp⟩ := mem_largePrimes.1 hp
    have h3 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn).1 hpn
    have h4 : ¬ 2 ≤ n.factorization p := fun h5 =>
      hG1 p hpp hZp ((hpp.pow_dvd_iff_le_factorization hn).2 h5)
    have h6 : n.factorization p = 1 := by omega
    rw [h6, pow_one]
  calc n = smoothPart Z n * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < Z),
        p ^ n.factorization p := smoothPart_mul_rough hn
    _ = smoothPart Z n * ∏ p ∈ largePrimes Z n, p := by rw [h2]

/-- **Markov's inequality for the smooth part.**  At most `(4N + 4Z)/μ` integers `n ≤ N` have
`Z`-smooth part larger than `Z^μ`. -/
theorem card_smoothPart_gt_le {N Z μ : ℕ} (hZ : 2 ≤ Z) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ Z ^ μ < smoothPart Z n) :
    μ * S.card ≤ 4 * N + 4 * Z := by
  classical
  have hDpos : 0 < ∏ n ∈ S, smoothPart Z n := Finset.prod_pos (fun n _ => smoothPart_pos Z n)
  -- lower bound for the product of the smooth parts
  have hlow : (Z ^ μ) ^ S.card ≤ ∏ n ∈ S, smoothPart Z n :=
    Finset.pow_card_le_prod _ _ _ (fun n hn => (hS n hn).2.2.le)
  -- it divides `N!`
  have hDfact : (∏ n ∈ S, smoothPart Z n) ∣ N.factorial := by
    have h1 : (∏ n ∈ S, smoothPart Z n) ∣ ∏ n ∈ S, n :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun n hn => smoothPart_dvd (by
        have h2 := (hS n hn).1
        omega))
    have hsub : S ⊆ Ico 1 (N + 1) := by
      intro n hn
      obtain ⟨h3, h4, -⟩ := hS n hn
      exact Finset.mem_Ico.2 ⟨h3, by omega⟩
    have h2 : (∏ n ∈ S, n) ∣ ∏ n ∈ Ico 1 (N + 1), n :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_Ico_id_eq_factorial] at h2
    exact h1.trans h2
  -- it divides a power of `Z!`
  have hDdvd : (∏ n ∈ S, smoothPart Z n) ∣ Z.factorial ^ (4 * (N / Z + 1)) := by
    rw [← Nat.factorization_prime_le_iff_dvd hDpos.ne' (pow_ne_zero _ (Nat.factorial_ne_zero Z))]
    intro p hp
    rw [Nat.factorization_pow]
    change (∏ n ∈ S, smoothPart Z n).factorization p ≤
      4 * (N / Z + 1) * Z.factorial.factorization p
    by_cases hpZ : p < Z
    · have h1 : (∏ n ∈ S, smoothPart Z n).factorization p ≤ N.factorial.factorization p :=
        (Nat.factorization_prime_le_iff_dvd hDpos.ne' (Nat.factorial_ne_zero N)).2 hDfact p hp
      have h2 : N.factorial.factorization p ≤ N / (p - 1) :=
        Nat.factorization_factorial_le_div_pred hp N
      have h3 : Z / p ≤ Z.factorial.factorization p := by
        rw [Nat.factorization_factorial hp (b := Nat.log p Z + 2) (by omega)]
        have hmem : 1 ∈ Finset.Ico 1 (Nat.log p Z + 2) := Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩
        calc Z / p = Z / p ^ 1 := by rw [pow_one]
          _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p Z + 2), Z / p ^ i :=
              Finset.single_le_sum (f := fun i => Z / p ^ i) (fun i _ => Nat.zero_le _) hmem
      have h4 : N / (p - 1) ≤ 4 * (N / Z + 1) * (Z / p) := by
        apply Nat.div_le_of_le_mul
        obtain ⟨c, hc⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
        have hc1 : 1 ≤ c := by have := hp.two_le; omega
        have hf : 1 ≤ Z / p := Nat.div_pos hpZ.le hp.pos
        have ha : N < Z * (N / Z + 1) := Nat.lt_mul_div_succ N (by omega)
        have hb : Z < p * (Z / p + 1) := Nat.lt_mul_div_succ Z hp.pos
        have hcsub : p - 1 = c := by omega
        rw [hcsub]
        obtain ⟨f, hfeq⟩ : ∃ f, f = Z / p := ⟨_, rfl⟩
        obtain ⟨a, haeq⟩ : ∃ a, a = N / Z + 1 := ⟨_, rfl⟩
        rw [← hfeq] at hf hb ⊢
        rw [← haeq] at ha ⊢
        rw [hc] at hb
        have hcf : 1 ≤ c * f := Nat.mul_pos hc1 hf
        have hcf1 : c ≤ c * f := Nat.le_mul_of_pos_right c hf
        have hcf2 : f ≤ c * f := Nat.le_mul_of_pos_left f hc1
        have h10 : Z ≤ 4 * (c * f) := by nlinarith
        calc N ≤ Z * a := ha.le
          _ ≤ 4 * (c * f) * a := Nat.mul_le_mul_right a h10
          _ = c * (4 * a * f) := by ring
      calc (∏ n ∈ S, smoothPart Z n).factorization p ≤ N / (p - 1) := h1.trans h2
        _ ≤ 4 * (N / Z + 1) * (Z / p) := h4
        _ ≤ 4 * (N / Z + 1) * Z.factorial.factorization p := Nat.mul_le_mul_left _ h3
    · have h1 : (∏ n ∈ S, smoothPart Z n).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpD
        obtain ⟨n, -, hpn⟩ := hp.prime.exists_mem_finset_dvd hpD
        obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpn
        have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
        have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
        have h2 : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).1 hpq'
        have h3 := (Finset.mem_filter.1 hq).2
        omega
      rw [h1]
      exact Nat.zero_le _
  have h5 : ∏ n ∈ S, smoothPart Z n ≤ Z.factorial ^ (4 * (N / Z + 1)) :=
    Nat.le_of_dvd (pow_pos (Nat.factorial_pos Z) _) hDdvd
  have h6 : Z.factorial ^ (4 * (N / Z + 1)) ≤ (Z ^ Z) ^ (4 * (N / Z + 1)) :=
    Nat.pow_le_pow_left (Nat.factorial_le_pow Z) _
  have h7 : Z ^ (μ * S.card) ≤ Z ^ (Z * (4 * (N / Z + 1))) := by
    calc Z ^ (μ * S.card) = (Z ^ μ) ^ S.card := by rw [pow_mul]
      _ ≤ ∏ n ∈ S, smoothPart Z n := hlow
      _ ≤ Z.factorial ^ (4 * (N / Z + 1)) := h5
      _ ≤ (Z ^ Z) ^ (4 * (N / Z + 1)) := h6
      _ = Z ^ (Z * (4 * (N / Z + 1))) := by rw [← pow_mul]
  have h8 : μ * S.card ≤ Z * (4 * (N / Z + 1)) := (Nat.pow_le_pow_iff_right (by omega)).1 h7
  have h9 : Z * (N / Z) ≤ N := Nat.mul_div_le N Z
  nlinarith

/-! ### Failure of (G2) -/

/-- **(G2).**  Assume `Θ·Z^μ·W ≤ N`.  At most `(4N + 4Z)/μ` integers `N/W < n ≤ N` satisfy (G1) and
have large primes with product `< Θ`. -/
theorem card_not_g2_le {N Z Θ W μ : ℕ} (hZ : 2 ≤ Z) (hΘ : Θ * Z ^ μ * W ≤ N) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ N < n * W ∧ (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
      ∏ p ∈ largePrimes Z n, p < Θ) :
    μ * S.card ≤ 4 * N + 4 * Z := by
  apply card_smoothPart_gt_le hZ S
  intro n hn
  obtain ⟨hn1, hnN, hW, hG1, hT⟩ := hS n hn
  refine ⟨hn1, hnN, ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hfac := eq_smoothPart_mul_prod_largePrimes hn0 hG1
  by_contra hle
  have hle' : smoothPart Z n ≤ Z ^ μ := not_lt.1 hle
  have h1 : n ≤ Z ^ μ * ∏ p ∈ largePrimes Z n, p := by
    calc n = smoothPart Z n * ∏ p ∈ largePrimes Z n, p := hfac
      _ ≤ Z ^ μ * ∏ p ∈ largePrimes Z n, p := Nat.mul_le_mul_right _ hle'
  have h2 : Z ^ μ * ∏ p ∈ largePrimes Z n, p ≤ Z ^ μ * Θ := Nat.mul_le_mul_left _ hT.le
  have h3 : n * W ≤ Z ^ μ * Θ * W := Nat.mul_le_mul_right W (h1.trans h2)
  have h4 : Z ^ μ * Θ * W = Θ * Z ^ μ * W := by ring
  omega

/-! ### Failure of (G3) -/

/-- **(G3).**  The integers `n ≤ N` with a prime factor in `[Y₁, Y₂]`. -/
theorem card_not_g3_le (N Y₁ Y₂ : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∃ p, p.Prime ∧ p ∣ n ∧ Y₁ ≤ p ∧ p ≤ Y₂) :
    S.card ≤ ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p := by
  classical
  have hsub : S ⊆ ((Icc Y₁ Y₂).filter Nat.Prime).biUnion
      (fun p => (Ioc 0 N).filter (fun x => p ∣ x)) := by
    intro n hn
    obtain ⟨hn1, hnN, p, hp, hpn, h1, h2⟩ := hS n hn
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hp⟩,
      Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hnN⟩, hpn⟩⟩
  calc S.card ≤ (((Icc Y₁ Y₂).filter Nat.Prime).biUnion
        (fun p => (Ioc 0 N).filter (fun x => p ∣ x))).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, ((Ioc 0 N).filter (fun x => p ∣ x)).card :=
        Finset.card_biUnion_le
    _ = ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, N / p :=
        Finset.sum_congr rfl (fun p _ => Nat.Ioc_filter_dvd_card_eq_div N p)

/-! ### Failure of (G4) -/

/-- The primes `q` with `Z ≤ q ≤ N`, `R < Ω·q` and `q < Ω·R`. -/
def nearPrimes (Z N Ω R : ℕ) : Finset ℕ :=
  (Icc Z N).filter (fun q => q.Prime ∧ R < Ω * q ∧ q < Ω * R)

/-- `⌊a/q⌋ ≤ a·(1/q)` in `ℚ`. -/
theorem cast_div_le_mul_one_div (a q : ℕ) : ((a / q : ℕ) : ℚ) ≤ (a : ℚ) * ((1 : ℚ) / q) := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    simp
  · have h1 : ((a / q * q : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast Nat.div_mul_le_self a q
    have hq : (0 : ℚ) < (q : ℚ) := by exact_mod_cast h
    rw [mul_one_div, le_div_iff₀ hq]
    push_cast at h1
    exact h1

/-- An integer `1 ≤ x ≤ N < Z^(κ+1)` has at most `2^κ` squarefree divisors all of whose prime
factors are `≥ Z`. -/
theorem card_rough_squarefree_divisors_le {N Z κ x : ℕ} (hNZ : N < Z ^ (κ + 1))
    (hx : x ≠ 0) (hxN : x ≤ N) (D : Finset ℕ)
    (hD : ∀ R ∈ D, R ∣ x ∧ Squarefree R ∧ ∀ p, p.Prime → p ∣ R → Z ≤ p) :
    D.card ≤ 2 ^ κ := by
  classical
  have hmaps : Set.MapsTo (fun R : ℕ => R.primeFactors) (D : Set ℕ)
      ((largePrimes Z x).powerset : Set (Finset ℕ)) := by
    intro R hR
    obtain ⟨hRx, -, hRZ⟩ := hD R hR
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpR : p ∣ R := Nat.dvd_of_mem_primeFactors hp
    exact mem_largePrimes.2 ⟨hpp, hpR.trans hRx, hx, hRZ p hpp hpR⟩
  have hinj : Set.InjOn (fun R : ℕ => R.primeFactors) (D : Set ℕ) := by
    intro R₁ h₁ R₂ h₂ heq
    have e₁ := Nat.prod_primeFactors_of_squarefree (hD R₁ h₁).2.1
    have e₂ := Nat.prod_primeFactors_of_squarefree (hD R₂ h₂).2.1
    have heq' : R₁.primeFactors = R₂.primeFactors := heq
    rw [← e₁, ← e₂, heq']
  calc D.card ≤ ((largePrimes Z x).powerset).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 ^ (largePrimes Z x).card := Finset.card_powerset _
    _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (card_largePrimes_le hx hxN hNZ)

/-- **(G4).**  Assume that `∑ 1/q ≤ ε` over the primes `q ∈ [Z, N]` with `R/Ω < q < Ω·R`, for every
`1 ≤ R ≤ N`.  Then at most `ε·2^κ·N` integers `n ≤ N` satisfy (G1) and violate (G4). -/
theorem card_not_g4_le {N Z Ω κ : ℕ} {ε : ℚ} (hZ : 2 < Z) (hNZ : N < Z ^ (κ + 1))
    (hε : ∀ R, 1 ≤ R → R ≤ N → ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q ≤ ε)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
      ∃ q ∈ largePrimes Z n, ∃ T, T ⊆ (largePrimes Z n).erase q ∧
        q < Ω * ∏ p ∈ T, p ∧ ∏ p ∈ T, p < Ω * q) :
    (S.card : ℚ) ≤ ε * 2 ^ κ * N := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hSe : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨h2, h3, -⟩ := hS n hn
      omega
    rw [hSe, hN0]
    simp
  have hε0 : 0 ≤ ε :=
    le_trans (Finset.sum_nonneg (fun q _ => by positivity)) (hε 1 (le_refl 1) hNpos)
  -- the squarefree integers `≤ N` with all prime factors `≥ Z`
  set 𝓡 : Finset ℕ :=
    (Icc 1 N).filter (fun R => Squarefree R ∧ ∀ p, p.Prime → p ∣ R → Z ≤ p) with h𝓡
  -- Step 1: the union bound
  have hsub : S ⊆ 𝓡.biUnion (fun R => (nearPrimes Z N Ω R).biUnion
      (fun q => (Ioc 0 N).filter (fun x => q * R ∣ x))) := by
    intro n hn
    obtain ⟨hn1, hnN, hG1, q, hq, T, hT, h1, h2⟩ := hS n hn
    have hn0 : n ≠ 0 := by omega
    obtain ⟨hqp, hqn, -, hZq⟩ := mem_largePrimes.1 hq
    have hTsub : T ⊆ largePrimes Z n := fun p hp => (Finset.mem_erase.1 (hT hp)).2
    have hqT : q ∉ T := fun h => (Finset.mem_erase.1 (hT h)).1 rfl
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (mem_largePrimes.1 (hTsub hp)).1
    have hRpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hTprime p hp).pos)
    -- `q·R ∣ n`
    have hqR : q * ∏ p ∈ T, p ∣ n := by
      have h3 : ∏ p ∈ insert q T, p ∣ n :=
        Finset.prod_primes_dvd n
          (fun p hp => by
            rcases Finset.mem_insert.1 hp with h | h
            · rw [h]; exact hqp.prime
            · exact (hTprime p h).prime)
          (fun p hp => by
            rcases Finset.mem_insert.1 hp with h | h
            · rw [h]; exact hqn
            · exact (mem_largePrimes.1 (hTsub h)).2.1)
      rwa [Finset.prod_insert hqT] at h3
    have hRn : ∏ p ∈ T, p ∣ n := (dvd_mul_left _ _).trans hqR
    have hRN : ∏ p ∈ T, p ≤ N := le_trans (Nat.le_of_dvd (by omega) hRn) hnN
    -- `R` is squarefree with all prime factors `≥ Z`
    have hRsq : Squarefree (∏ p ∈ T, p) := by
      rcases T.eq_empty_or_nonempty with h0 | hne
      · rw [h0, Finset.prod_empty]
        exact squarefree_one
      · exact (prod_largePrimes_subset hZ hG1 hTsub hne).2.2.2.1
    have hRZ : ∀ p, p.Prime → p ∣ ∏ p ∈ T, p → Z ≤ p := by
      intro p hp hpR
      have h3 : p ∈ (∏ p ∈ T, p).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpR, hRpos.ne'⟩
      rw [Nat.primeFactors_prod hTprime] at h3
      exact (mem_largePrimes.1 (hTsub h3)).2.2.2
    refine Finset.mem_biUnion.2 ⟨∏ p ∈ T, p, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hRpos, hRN⟩, hRsq, hRZ⟩
    · refine Finset.mem_biUnion.2 ⟨q, ?_, ?_⟩
      · have hqN : q ≤ N := le_trans (Nat.le_of_dvd (by omega) hqn) hnN
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hZq, hqN⟩, hqp, h2, h1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hnN⟩, hqR⟩
  have hcard : S.card ≤ ∑ R ∈ 𝓡, ∑ q ∈ nearPrimes Z N Ω R, N / (q * R) := by
    calc S.card ≤ (𝓡.biUnion (fun R => (nearPrimes Z N Ω R).biUnion
          (fun q => (Ioc 0 N).filter (fun x => q * R ∣ x)))).card := Finset.card_le_card hsub
      _ ≤ ∑ R ∈ 𝓡, ((nearPrimes Z N Ω R).biUnion
          (fun q => (Ioc 0 N).filter (fun x => q * R ∣ x))).card := Finset.card_biUnion_le
      _ ≤ ∑ R ∈ 𝓡, ∑ q ∈ nearPrimes Z N Ω R, N / (q * R) := by
          apply Finset.sum_le_sum
          intro R _
          calc ((nearPrimes Z N Ω R).biUnion
                (fun q => (Ioc 0 N).filter (fun x => q * R ∣ x))).card
              ≤ ∑ q ∈ nearPrimes Z N Ω R, ((Ioc 0 N).filter (fun x => q * R ∣ x)).card :=
                Finset.card_biUnion_le
            _ = ∑ q ∈ nearPrimes Z N Ω R, N / (q * R) :=
                Finset.sum_congr rfl (fun q _ => Nat.Ioc_filter_dvd_card_eq_div N (q * R))
  -- Step 2: for each `R`, sum over `q`
  have hinner : ∀ R ∈ 𝓡, ((∑ q ∈ nearPrimes Z N Ω R, N / (q * R) : ℕ) : ℚ) ≤
      ((N / R : ℕ) : ℚ) * ε := by
    intro R hR
    obtain ⟨hR1, -⟩ := Finset.mem_filter.1 hR
    obtain ⟨hR1', hRN⟩ := Finset.mem_Icc.1 hR1
    rw [Nat.cast_sum]
    calc ∑ q ∈ nearPrimes Z N Ω R, ((N / (q * R) : ℕ) : ℚ)
        ≤ ∑ q ∈ nearPrimes Z N Ω R, ((N / R : ℕ) : ℚ) * ((1 : ℚ) / q) := by
          apply Finset.sum_le_sum
          intro q _
          have h3 : N / (q * R) = N / R / q := by
            rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
          rw [h3]
          exact cast_div_le_mul_one_div _ _
      _ = ((N / R : ℕ) : ℚ) * ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q := by
          rw [Finset.mul_sum]
      _ ≤ ((N / R : ℕ) : ℚ) * ε :=
          mul_le_mul_of_nonneg_left (hε R hR1' hRN) (Nat.cast_nonneg _)
  -- Step 3: double counting
  have hdouble : ∑ R ∈ 𝓡, N / R ≤ 2 ^ κ * N := by
    have h1 : ∑ R ∈ 𝓡, N / R = ∑ R ∈ 𝓡, ∑ x ∈ Ioc 0 N, (if R ∣ x then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro R _
      rw [← Finset.card_filter]
      exact (Nat.Ioc_filter_dvd_card_eq_div N R).symm
    rw [h1, Finset.sum_comm]
    calc ∑ x ∈ Ioc 0 N, ∑ R ∈ 𝓡, (if R ∣ x then 1 else 0)
        ≤ ∑ _x ∈ Ioc 0 N, 2 ^ κ := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨hx0, hxN⟩ := Finset.mem_Ioc.1 hx
          rw [← Finset.card_filter]
          apply card_rough_squarefree_divisors_le hNZ (by omega) hxN
          intro R hR
          obtain ⟨hR𝓡, hRx⟩ := Finset.mem_filter.1 hR
          obtain ⟨-, hsq, hRZ⟩ := Finset.mem_filter.1 hR𝓡
          exact ⟨hRx, hsq, hRZ⟩
      _ = 2 ^ κ * N := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Ioc, Nat.mul_comm]
          simp
  -- conclusion
  calc (S.card : ℚ) ≤ ((∑ R ∈ 𝓡, ∑ q ∈ nearPrimes Z N Ω R, N / (q * R) : ℕ) : ℚ) := by
        exact_mod_cast hcard
    _ = ∑ R ∈ 𝓡, ((∑ q ∈ nearPrimes Z N Ω R, N / (q * R) : ℕ) : ℚ) := by rw [Nat.cast_sum]
    _ ≤ ∑ R ∈ 𝓡, ((N / R : ℕ) : ℚ) * ε := Finset.sum_le_sum hinner
    _ = ((∑ R ∈ 𝓡, N / R : ℕ) : ℚ) * ε := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ((2 ^ κ * N : ℕ) : ℚ) * ε := by
        apply mul_le_mul_of_nonneg_right _ hε0
        exact_mod_cast hdouble
    _ = ε * 2 ^ κ * N := by push_cast; ring

end PowerfreeAliquot
