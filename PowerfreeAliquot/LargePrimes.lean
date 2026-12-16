/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Large primes (Proposition 6.1)

Let `S` be a finite set of integers `2 ≤ n ≤ N` such that every `n ∈ S` has a prime `r ≥ R₁` with
`r² ∣ s(n)` and, whenever `r ∤ n`, a factorization `n = A·B` with

  `A > 1` odd and squarefree,  `gcd(A, B) = 1`,  `A > r·β`,  `s(A)·γ ≤ r`.

Then `#S` is at most

  `∑_{d = R₁}^{N} ⌊N/d²⌋`                                         (case `r² ∣ n`)
  `+ ⌊N/R₁⌋ · (2·log₂ N + 2)`                                     (case `r ∥ n`)
  `+ ∑_{r = R₁}^{N} ∑_{B = 1}^{⌊N/(rβ)⌋} (⌊2·⌊N/B⌋·⌊r/γ⌋ / r²⌋ + 1)`   (case `r ∤ n`).

This is the counting part of the proof of Proposition 6.1.  The existence of the factorization is
Proposition 5.3 (file `Choice.lean`).  No analytic input is used here.
-/
import PowerfreeAliquot.Counting
import PowerfreeAliquot.Reductions

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- `σ(n) ≤ n²`. -/
theorem sigma_one_le_mul_self (n : ℕ) : σ 1 n ≤ n * n := by
  rw [sigma_one_apply]
  calc ∑ d ∈ n.divisors, d ≤ ∑ _d ∈ n.divisors, n :=
        Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
    _ = n.divisors.card * n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n (Nat.card_divisors_le_self n)

/-- The number of distinct prime factors of `M ≠ 0` is at most `log₂ M`. -/
theorem card_primeFactors_le_log {M : ℕ} (hM : M ≠ 0) : M.primeFactors.card ≤ Nat.log 2 M := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.prod_primeFactors_dvd M)

/-- `log₂ (N²) ≤ 2·log₂ N + 1`. -/
theorem log_two_mul_self_le (N : ℕ) : Nat.log 2 (N * N) ≤ 2 * Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h2 : N * N < 2 ^ (2 * Nat.log 2 N + 2) := by
      calc N * N < 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) := Nat.mul_lt_mul'' h1 h1
        _ = 2 ^ (2 * Nat.log 2 N + 2) := by rw [← pow_add]; congr 1; ring
    have h3 := Nat.log_lt_of_lt_pow (Nat.mul_pos h h).ne' h2
    omega

/-- **Case (i).**  Integers `n ≤ N` divisible by `d²` for some `d ≥ R`. -/
theorem card_le_of_sq_dvd (N R : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∃ d, R ≤ d ∧ d ^ 2 ∣ n) :
    S.card ≤ ∑ d ∈ Icc R N, N / d ^ 2 := by
  classical
  have hsub : S ⊆ (Icc R N).biUnion (fun d => (Ioc 0 N).filter (fun x => d ^ 2 ∣ x)) := by
    intro n hn
    obtain ⟨h1, hN, d, hRd, hd⟩ := hS n hn
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
      omega
    have hdn : d ≤ n := by
      have h2 : d ^ 2 ≤ n := Nat.le_of_dvd (by omega) hd
      have h3 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
      omega
    refine Finset.mem_biUnion.2 ⟨d, Finset.mem_Icc.2 ⟨hRd, by omega⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hN⟩, hd⟩
  calc S.card ≤ ((Icc R N).biUnion (fun d => (Ioc 0 N).filter (fun x => d ^ 2 ∣ x))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Icc R N, ((Ioc 0 N).filter (fun x => d ^ 2 ∣ x)).card := Finset.card_biUnion_le
    _ = ∑ d ∈ Icc R N, N / d ^ 2 := by
        apply Finset.sum_congr rfl
        intro d _
        exact Nat.Ioc_filter_dvd_card_eq_div N (d ^ 2)

/-- **Case (ii).**  Integers `n ≤ N` with a prime `r ≥ R`, `r ∥ n`, `r ∣ s(n)`. -/
theorem card_le_of_prime_dvd_once (N R : ℕ) (hR : 0 < R) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧
      ∃ r, r.Prime ∧ R ≤ r ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n ∧ r ∣ s n) :
    S.card ≤ (N / R) * (2 * Nat.log 2 N + 2) := by
  classical
  set T : Finset ℕ :=
    (Icc 1 (N / R)).biUnion (fun m => (σ 1 m).primeFactors.image (fun r => r * m)) with hT
  have hsub : S ⊆ T := by
    intro n hn
    obtain ⟨h1, hN, r, hr, hRr, hrn, hr2, hrs⟩ := hS n hn
    obtain ⟨m, rfl⟩ := hrn
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at h1
    have hrm : ¬ r ∣ m := by
      rintro ⟨c, rfl⟩
      exact hr2 ⟨c, by ring⟩
    have hsig : r ∣ σ 1 m := dvd_sigma_of_dvd_s_prime_mul hr hrm hrs
    have hmle : m ≤ N / R := by
      rw [Nat.le_div_iff_mul_le hR]
      calc m * R ≤ m * r := Nat.mul_le_mul_left m hRr
        _ = r * m := Nat.mul_comm m r
        _ ≤ N := hN
    refine Finset.mem_biUnion.2 ⟨m, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, hmle⟩, ?_⟩
    refine Finset.mem_image.2 ⟨r, ?_, rfl⟩
    exact Nat.mem_primeFactors.2 ⟨hr, hsig, (sigma_pos 1 m hm0).ne'⟩
  have hcardT : T.card ≤ ∑ _m ∈ Icc 1 (N / R), (2 * Nat.log 2 N + 2) := by
    calc T.card ≤ ∑ m ∈ Icc 1 (N / R), ((σ 1 m).primeFactors.image (fun r => r * m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Icc 1 (N / R), (2 * Nat.log 2 N + 2) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨hm1, hmle⟩ := Finset.mem_Icc.1 hm
          have hm0 : m ≠ 0 := by omega
          have hmN : m ≤ N := le_trans hmle (Nat.div_le_self N R)
          have h1 : ((σ 1 m).primeFactors.image (fun r => r * m)).card ≤ (σ 1 m).primeFactors.card :=
            Finset.card_image_le
          have h2 : (σ 1 m).primeFactors.card ≤ Nat.log 2 (σ 1 m) :=
            card_primeFactors_le_log (sigma_pos 1 m hm0).ne'
          have h3 : Nat.log 2 (σ 1 m) ≤ Nat.log 2 (N * N) :=
            Nat.log_mono_right (le_trans (sigma_one_le_mul_self m) (Nat.mul_le_mul hmN hmN))
          have h4 := log_two_mul_self_le N
          omega
  calc S.card ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ _m ∈ Icc 1 (N / R), (2 * Nat.log 2 N + 2) := hcardT
    _ = (N / R) * (2 * Nat.log 2 N + 2) := by
        rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
        simp

/-- **Case (iii), fixed `r` and `B`.**  Integers `n = A·B ≤ N` with `r ∤ n`, `r² ∣ s(n)` and `A` as
in Proposition 3.4. -/
theorem card_le_of_factorization_fixed {N r B γ : ℕ} (hr : r.Prime) (hB : 0 < B) (hγ : 0 < γ)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ ¬ r ∣ n ∧ r ^ 2 ∣ s n ∧
      ∃ A, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ s A * γ ≤ r) :
    S.card ≤ 2 * (N / B) * (r / γ) / r ^ 2 + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with hS0 | ⟨n₀, hn₀⟩
  · subst hS0; simp
  -- `r ∤ σ(B)`
  have hσB : ¬ r ∣ σ 1 B := by
    obtain ⟨-, hrn, hr2, A, hnA, -, -, -, hcop, -⟩ := hS n₀ hn₀
    have hrs : r ∣ s n₀ := Dvd.dvd.trans (dvd_pow_self r (by norm_num)) hr2
    have h1 : ¬ r ∣ σ 1 n₀ := not_dvd_sigma_of_dvd_s hrs hrn
    rw [hnA] at h1
    exact not_dvd_sigma_right hcop h1
  -- the map `n ↦ n / B` is injective on `S`
  have hinj : Set.InjOn (fun n => n / B) (S : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ heq
    obtain ⟨-, -, -, A₁, hA₁, -⟩ := hS n₁ h₁
    obtain ⟨-, -, -, A₂, hA₂, -⟩ := hS n₂ h₂
    have e1 : n₁ / B = A₁ := by rw [hA₁]; exact Nat.mul_div_cancel A₁ hB
    have e2 : n₂ / B = A₂ := by rw [hA₂]; exact Nat.mul_div_cancel A₂ hB
    have : A₁ = A₂ := by
      have h := heq
      simp only [] at h
      rw [e1, e2] at h
      exact h
    rw [hA₁, hA₂, this]
  have hcard : (S.image (fun n => n / B)).card = S.card := Finset.card_image_of_injOn hinj
  have hprop : ∀ A ∈ S.image (fun n => n / B),
      1 < A ∧ A ≤ N / B ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ s A ≤ r / γ ∧
        r ^ 2 ∣ s (A * B) := by
    intro A hA
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨hnN, -, hr2, A', hnA, h1, hodd, hsq, hcop, hsA⟩ := hS n hn
    have e : n / B = A' := by rw [hnA]; exact Nat.mul_div_cancel A' hB
    simp only [e]
    refine ⟨h1, ?_, hodd, hsq, hcop, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hB, ← hnA]; exact hnN
    · rw [Nat.le_div_iff_mul_le hγ]; exact hsA
    · rw [← hnA]; exact hr2
  have hmain := card_mul_sq_le hr hσB (S.image (fun n => n / B)) hprop
  rw [hcard] at hmain
  have hr2pos : 0 < r ^ 2 := pow_pos hr.pos 2
  have : S.card ≤ (2 * (N / B) * (r / γ) + r ^ 2) / r ^ 2 := by
    rw [Nat.le_div_iff_mul_le hr2pos]; exact hmain
  rwa [Nat.add_div_right _ hr2pos] at this

/-- **Case (iii), fixed `r`.** -/
theorem card_le_of_factorization {N r β γ : ℕ} (hr : r.Prime) (hβ : 0 < β) (hγ : 0 < γ)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ¬ r ∣ n ∧ r ^ 2 ∣ s n ∧
      ∃ A B, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ r * β < A ∧
        s A * γ ≤ r) :
    S.card ≤ ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) := by
  classical
  set F : ℕ → Finset ℕ := fun B => S.filter (fun n =>
    ∃ A, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ s A * γ ≤ r) with hF
  have hrβ : 0 < r * β := Nat.mul_pos hr.pos hβ
  have hsub : S ⊆ (Icc 1 (N / (r * β))).biUnion F := by
    intro n hn
    obtain ⟨h1, hN, -, -, A, B, hnA, hA1, hodd, hsq, hcop, hAβ, hsA⟩ := hS n hn
    have hB0 : B ≠ 0 := by
      rintro rfl
      simp at hnA
      omega
    have hBle : B ≤ N / (r * β) := by
      rw [Nat.le_div_iff_mul_le hrβ]
      calc B * (r * β) ≤ B * A := Nat.mul_le_mul_left B hAβ.le
        _ = A * B := Nat.mul_comm B A
        _ = n := hnA.symm
        _ ≤ N := hN
    refine Finset.mem_biUnion.2 ⟨B, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hB0, hBle⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨hn, A, hnA, hA1, hodd, hsq, hcop, hsA⟩
  calc S.card ≤ ((Icc 1 (N / (r * β))).biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ B ∈ Icc 1 (N / (r * β)), (F B).card := Finset.card_biUnion_le
    _ ≤ ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro B hB
        have hBpos : 0 < B := (Finset.mem_Icc.1 hB).1
        apply card_le_of_factorization_fixed hr hBpos hγ (F B)
        intro n hn
        obtain ⟨hnS, hex⟩ := Finset.mem_filter.1 hn
        obtain ⟨-, hN, hrn, hr2, -⟩ := hS n hnS
        exact ⟨hN, hrn, hr2, hex⟩

/-- The bound of Proposition 6.1, as a function of the parameters. -/
def largePrimeBound (N R₁ β γ : ℕ) : ℕ :=
  (∑ d ∈ Icc R₁ N, N / d ^ 2) + (N / R₁) * (2 * Nat.log 2 N + 2)
    + ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1)

/-- **Proposition 6.1 (counting part).**  See the header of this file. -/
theorem card_large_primes_le {N R₁ β γ : ℕ} (hR₁ : 0 < R₁) (hβ : 0 < β) (hγ : 0 < γ)
    (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ N ∧ ∃ r, r.Prime ∧ R₁ ≤ r ∧ r ^ 2 ∣ s n ∧
      (¬ r ∣ n → ∃ A B, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ r * β < A ∧
        s A * γ ≤ r)) :
    S.card ≤ largePrimeBound N R₁ β γ := by
  classical
  -- the three cases
  set S₁ : Finset ℕ := S.filter (fun n => ∃ d, R₁ ≤ d ∧ d ^ 2 ∣ n) with hS₁
  set S₂ : Finset ℕ := S.filter (fun n =>
    ∃ r, r.Prime ∧ R₁ ≤ r ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n ∧ r ∣ s n) with hS₂
  set S₃ : ℕ → Finset ℕ := fun r => S.filter (fun n => ¬ r ∣ n ∧ r ^ 2 ∣ s n ∧
    ∃ A B, n = A * B ∧ 1 < A ∧ Odd A ∧ Squarefree A ∧ A.Coprime B ∧ r * β < A ∧
      s A * γ ≤ r) with hS₃
  set P : Finset ℕ := (Icc R₁ N).filter Nat.Prime with hP
  have hsub : S ⊆ S₁ ∪ S₂ ∪ P.biUnion S₃ := by
    intro n hn
    obtain ⟨h2, hN, r, hr, hRr, hr2, hfac⟩ := hS n hn
    by_cases hc1 : r ^ 2 ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hn, r, hRr, hc1⟩))
    · by_cases hc2 : r ∣ n
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn, ?_⟩))
        exact ⟨r, hr, hRr, hc2, hc1, Dvd.dvd.trans (dvd_pow_self r (by norm_num)) hr2⟩
      · -- `r ≤ N`, because `r² ≤ s(n) ≤ σ(n) ≤ n² ≤ N²`
        have hspos : 0 < s n := s_pos (by omega)
        have h1 : r ^ 2 ≤ s n := Nat.le_of_dvd hspos hr2
        have h3 : s n ≤ N * N :=
          le_trans (s_le_sigma_one n) (le_trans (sigma_one_le_mul_self n) (Nat.mul_le_mul hN hN))
        have hrN : r ≤ N := by
          by_contra hlt
          have hlt' : N < r := not_le.1 hlt
          have : N * N < r * r := Nat.mul_lt_mul'' hlt' hlt'
          nlinarith
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, ?_, ?_⟩)
        · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hRr, hrN⟩, hr⟩
        · exact Finset.mem_filter.2 ⟨hn, hc2, hr2, hfac hc2⟩
  have hc1 : S₁.card ≤ ∑ d ∈ Icc R₁ N, N / d ^ 2 := by
    apply card_le_of_sq_dvd N R₁ S₁
    intro n hn
    obtain ⟨hnS, hex⟩ := Finset.mem_filter.1 hn
    obtain ⟨h2, hN, -⟩ := hS n hnS
    exact ⟨by omega, hN, hex⟩
  have hc2 : S₂.card ≤ (N / R₁) * (2 * Nat.log 2 N + 2) := by
    apply card_le_of_prime_dvd_once N R₁ hR₁ S₂
    intro n hn
    obtain ⟨hnS, hex⟩ := Finset.mem_filter.1 hn
    obtain ⟨h2, hN, -⟩ := hS n hnS
    exact ⟨by omega, hN, hex⟩
  have hc3 : (P.biUnion S₃).card ≤
      ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) := by
    calc (P.biUnion S₃).card ≤ ∑ r ∈ P, (S₃ r).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ P, ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) := by
          apply Finset.sum_le_sum
          intro r hrP
          have hr : r.Prime := (Finset.mem_filter.1 hrP).2
          apply card_le_of_factorization hr hβ hγ (S₃ r)
          intro n hn
          obtain ⟨hnS, hrn, hr2, hex⟩ := Finset.mem_filter.1 hn
          obtain ⟨h2, hN, -⟩ := hS n hnS
          exact ⟨by omega, hN, hrn, hr2, hex⟩
      _ ≤ ∑ r ∈ Icc R₁ N, ∑ B ∈ Icc 1 (N / (r * β)), (2 * (N / B) * (r / γ) / r ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  unfold largePrimeBound
  calc S.card ≤ (S₁ ∪ S₂ ∪ P.biUnion S₃).card := Finset.card_le_card hsub
    _ ≤ (S₁ ∪ S₂).card + (P.biUnion S₃).card := Finset.card_union_le _ _
    _ ≤ S₁.card + S₂.card + (P.biUnion S₃).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hc1 hc2) hc3

end PowerfreeAliquot
