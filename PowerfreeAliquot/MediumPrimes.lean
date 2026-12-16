/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Primes of intermediate size (Proposition 6.2)

Let `n ≤ N` satisfy (G1) and have a prime factor `P ≥ Z`, and let `r` be a prime with
`K < r < R₁` and `r² ∣ s(n)`.  Writing `n = m·P` we have `s(n) = s(m)·P + σ(m)`, so for given
`r` and `m` the admissible primes `P` lie in one residue class modulo `M = r²/gcd(s(m), r²)`,
and `gcd(s(m), r²)` divides `m`.

The only analytic input is the Brun–Titchmarsh inequality, which enters as the explicit
hypothesis `BrunTitchmarsh C`:

  `#{p ≤ y prime : p ≡ a (mod M)} · φ(M) · log₂ y ≤ C·y`   for `gcd(a, M) = 1` and `M⁴ ≤ y`.

`card_medium_primes_le` then bounds the number of such `n` by
`6·C·N·(log₂ N + 1) / (K·log₂ Z)`.
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import PowerfreeAliquot.Choice
import PowerfreeAliquot.Sums

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- **Hypothesis (Brun–Titchmarsh).**  For `gcd(a, M) = 1` and `M⁴ ≤ y`, the number of primes
`p ≤ y` with `p ≡ a (mod M)` is at most `C·y / (φ(M)·log₂ y)`. -/
def BrunTitchmarsh (C : ℕ) : Prop :=
  ∀ M a y : ℕ, 0 < M → a.Coprime M → M ^ 4 ≤ y →
    ((Icc 1 y).filter (fun p => p.Prime ∧ p % M = a % M)).card * M.totient * Nat.log 2 y ≤ C * y

/-- `M ≤ 2·φ(M)` for `M ∈ {1, r, r²}`, `r` prime. -/
theorem le_two_mul_totient_of_dvd_prime_sq {r M : ℕ} (hr : r.Prime) (hM : M ∣ r ^ 2) :
    M ≤ 2 * M.totient := by
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hr).1 hM
  have h2 := hr.two_le
  interval_cases j
  · simp
  · rw [pow_one, Nat.totient_prime hr]
    omega
  · rw [Nat.totient_prime_pow hr (by norm_num : 0 < 2)]
    have h4 : r ^ (2 - 1) = r := by norm_num
    rw [h4]
    have h5 : r ≤ 2 * (r - 1) := by omega
    calc r ^ 2 = r * r := by ring
      _ ≤ r * (2 * (r - 1)) := Nat.mul_le_mul_left r h5
      _ = 2 * (r * (r - 1)) := by ring

/-- `∑_{m ≤ N, d ∣ m} d/m ≤ log₂ N + 1`. -/
theorem sum_multiples_le (N d : ℕ) (hd : 0 < d) :
    ∑ m ∈ (Icc 1 N).filter (fun m => d ∣ m), (d : ℚ) / m ≤ (Nat.log 2 N : ℚ) + 1 := by
  classical
  have hset : (Icc 1 N).filter (fun m => d ∣ m) = (Icc 1 (N / d)).image (fun j => d * j) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with h | h
        · subst h
          simp at h1
        · exact h
      · rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
        exact h2
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd h1, ?_⟩, dvd_mul_right d j⟩
      calc d * j ≤ d * (N / d) := Nat.mul_le_mul_left d h2
        _ ≤ N := Nat.mul_div_le N d
  rw [hset, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  calc ∑ j ∈ Icc 1 (N / d), (d : ℚ) / ((d * j : ℕ) : ℚ)
      = ∑ j ∈ Icc 1 (N / d), (1 : ℚ) / j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj1 := (Finset.mem_Icc.1 hj).1
        have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        push_cast
        field_simp
    _ ≤ (Nat.log 2 (N / d) : ℚ) + 1 := harmonic_le _
    _ ≤ (Nat.log 2 N : ℚ) + 1 := by
        have h3 : Nat.log 2 (N / d) ≤ Nat.log 2 N := Nat.log_mono_right (Nat.div_le_self N d)
        have h4 : ((Nat.log 2 (N / d) : ℕ) : ℚ) ≤ (Nat.log 2 N : ℚ) := by exact_mod_cast h3
        linarith

/-- `∑_{m ≤ N} gcd(m, r²)/m ≤ 3·(log₂ N + 1)` for `r` prime. -/
theorem sum_gcd_sq_div_le {r : ℕ} (N : ℕ) (hr : r.Prime) :
    ∑ m ∈ Icc 1 N, ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m ≤ 3 * ((Nat.log 2 N : ℚ) + 1) := by
  classical
  have hterm : ∀ m ∈ Icc 1 N, ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m ≤
      (1 : ℚ) / m + (if r ∣ m then (r : ℚ) / m else 0) +
        (if r ^ 2 ∣ m then ((r ^ 2 : ℕ) : ℚ) / m else 0) := by
    intro m _
    obtain ⟨j, hj, hg⟩ := (Nat.dvd_prime_pow hr).1 (Nat.gcd_dvd_right m (r ^ 2))
    have hgm : Nat.gcd m (r ^ 2) ∣ m := Nat.gcd_dvd_left m (r ^ 2)
    have hnn1 : (0 : ℚ) ≤ (1 : ℚ) / m := by positivity
    have hnn2 : (0 : ℚ) ≤ (if r ∣ m then (r : ℚ) / m else 0) := by
      split_ifs <;> positivity
    have hnn3 : (0 : ℚ) ≤ (if r ^ 2 ∣ m then ((r ^ 2 : ℕ) : ℚ) / m else 0) := by
      split_ifs <;> positivity
    rw [hg] at hgm ⊢
    interval_cases j
    · simp only [pow_zero, Nat.cast_one]
      linarith
    · rw [pow_one] at hgm ⊢
      simp only [hgm, ↓reduceIte]
      linarith
    · simp only [hgm, ↓reduceIte]
      linarith
  calc ∑ m ∈ Icc 1 N, ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m
      ≤ ∑ m ∈ Icc 1 N, ((1 : ℚ) / m + (if r ∣ m then (r : ℚ) / m else 0) +
          (if r ^ 2 ∣ m then ((r ^ 2 : ℕ) : ℚ) / m else 0)) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ Icc 1 N, (1 : ℚ) / m + ∑ m ∈ (Icc 1 N).filter (fun m => r ∣ m), (r : ℚ) / m +
          ∑ m ∈ (Icc 1 N).filter (fun m => r ^ 2 ∣ m), ((r ^ 2 : ℕ) : ℚ) / m := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    _ ≤ ((Nat.log 2 N : ℚ) + 1) + ((Nat.log 2 N : ℚ) + 1) + ((Nat.log 2 N : ℚ) + 1) :=
        add_le_add (add_le_add (harmonic_le N) (sum_multiples_le N r hr.pos))
          (sum_multiples_le N (r ^ 2) (pow_pos hr.pos 2))
    _ = 3 * ((Nat.log 2 N : ℚ) + 1) := by ring

/-- `∑_{K < r ≤ R} 1/r² ≤ 1/K`. -/
theorem sum_inv_sq_Ioc_le (K R : ℕ) (hK : 1 ≤ K) :
    ∑ r ∈ Ioc K R, (1 : ℚ) / ((r : ℚ) ^ 2) ≤ 1 / K := by
  have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  rcases Nat.lt_or_ge R K with h | h
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have key : ∀ R, K ≤ R →
        ∑ r ∈ Ioc K R, (1 : ℚ) / ((r : ℚ) ^ 2) ≤ 1 / (K : ℚ) - 1 / (R : ℚ) := by
      intro R hR
      induction R, hR using Nat.le_induction with
      | base => simp
      | succ R hR ih =>
        rw [Finset.sum_Ioc_succ_top hR]
        have hRpos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast (by omega : 0 < R)
        have h2 : (1 : ℚ) / R - 1 / ((R : ℚ) + 1) - 1 / ((R : ℚ) + 1) ^ 2 =
            1 / (R * ((R : ℚ) + 1) ^ 2) := by
          field_simp
          ring
        have h3 : (0 : ℚ) ≤ 1 / (R * ((R : ℚ) + 1) ^ 2) := by positivity
        push_cast
        linarith
    have h2 := key R h
    have h3 : (0 : ℚ) ≤ 1 / (R : ℚ) := by positivity
    linarith

/-- The primes `P` with `Z ≤ P ≤ N/m` and `r² ∣ s(m)·P + σ(m)`. -/
def admissiblePrimes (N Z r m : ℕ) : Finset ℕ :=
  (Icc 1 (N / m)).filter (fun P => P.Prime ∧ Z ≤ P ∧ r ^ 2 ∣ s m * P + σ 1 m)

/-- For fixed `r` and `m`, the admissible primes lie in one reduced residue class modulo
`r²/gcd(s(m), r²)`; Brun–Titchmarsh bounds their number. -/
theorem card_admissiblePrimes_mul_le {N Z R₁ C r m : ℕ} (hBT : BrunTitchmarsh C)
    (hR₁Z : R₁ ^ 8 ≤ Z) (hr : r.Prime) (hrR : r < R₁) :
    (admissiblePrimes N Z r m).card * (m * r ^ 2 * Nat.log 2 Z) ≤
      2 * C * N * Nat.gcd m (r ^ 2) := by
  classical
  rcases (admissiblePrimes N Z r m).eq_empty_or_nonempty with h0 | ⟨P₀, hP₀⟩
  · rw [h0]
    simp
  obtain ⟨hP₀mem, hP₀prime, hZP₀, hP₀dvd⟩ := Finset.mem_filter.1 hP₀
  obtain ⟨-, hP₀le⟩ := Finset.mem_Icc.1 hP₀mem
  have hr2pos : 0 < r ^ 2 := pow_pos hr.pos 2
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (s m) (r ^ 2) := ⟨_, rfl⟩
  have hgpos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ hr2pos
  have hgs : g ∣ s m := hg ▸ Nat.gcd_dvd_left _ _
  have hgr : g ∣ r ^ 2 := hg ▸ Nat.gcd_dvd_right _ _
  obtain ⟨M, hM⟩ := hgr
  obtain ⟨u, hu⟩ := hgs
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, Nat.mul_zero] at hM
      omega
    · exact h
  have hcop : Nat.Coprime u M := by
    have h1 := Nat.coprime_div_gcd_div_gcd (m := s m) (n := r ^ 2) (hg ▸ hgpos)
    rw [← hg] at h1
    have e1 : s m / g = u := by rw [hu]; exact Nat.mul_div_cancel_left u hgpos
    have e2 : r ^ 2 / g = M := by rw [hM]; exact Nat.mul_div_cancel_left M hgpos
    rwa [e1, e2] at h1
  have hgs' : g ∣ s m := Dvd.intro u hu.symm
  have hgr' : g ∣ r ^ 2 := Dvd.intro M hM.symm
  have hMdvd : M ∣ r ^ 2 := Dvd.intro_left g hM.symm
  -- `g ∣ m`
  have hgm : g ∣ m := dvd_of_dvd_s_of_dvd hgs' (hgr'.trans hP₀dvd)
  have hgG : g ≤ Nat.gcd m (r ^ 2) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hr2pos) (Nat.dvd_gcd hgm hgr')
  -- every admissible prime is congruent to `P₀` modulo `M`
  have hlin : ∀ P : ℕ, r ^ 2 ∣ s m * P + σ 1 m →
      (g : ℤ) * (M : ℤ) ∣ (g : ℤ) * (u : ℤ) * (P : ℤ) + ((σ 1 m : ℕ) : ℤ) := by
    intro P hP
    have h1 : ((r ^ 2 : ℕ) : ℤ) ∣ ((s m * P + σ 1 m : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hP
    rw [hM, hu] at h1
    push_cast at h1
    exact h1
  have hcong : ∀ P ∈ admissiblePrimes N Z r m, P % M = P₀ % M := by
    intro P hP
    obtain ⟨-, -, -, hPdvd⟩ := Finset.mem_filter.1 hP
    have key : (M : ℤ) ∣ (P : ℤ) - (P₀ : ℤ) :=
      dvd_sub_of_dvd_linear (g := (g : ℤ)) (u := (u : ℤ)) (c := ((σ 1 m : ℕ) : ℤ))
        (by exact_mod_cast hgpos.ne') (Nat.isCoprime_iff_coprime.2 hcop)
        (hlin P hPdvd) (hlin P₀ hP₀dvd)
    have h2 : P₀ ≡ P [MOD M] := Nat.modEq_iff_dvd.2 key
    exact h2.symm
  -- `P₀` is coprime to `M`
  have hR₁le : R₁ ≤ R₁ ^ 8 := Nat.le_self_pow (by norm_num) R₁
  have hP₀r : P₀ ≠ r := by omega
  have hcopP₀ : Nat.Coprime P₀ M :=
    Nat.Coprime.coprime_dvd_right hMdvd
      (Nat.Coprime.pow_right 2 ((Nat.coprime_primes hP₀prime hr).2 hP₀r))
  -- `M⁴ ≤ N/m`
  have hMle : M ≤ r ^ 2 := Nat.le_of_dvd hr2pos hMdvd
  have hM4 : M ^ 4 ≤ N / m := by
    calc M ^ 4 ≤ (r ^ 2) ^ 4 := Nat.pow_le_pow_left hMle 4
      _ = r ^ 8 := by rw [← pow_mul]
      _ ≤ R₁ ^ 8 := Nat.pow_le_pow_left hrR.le 8
      _ ≤ Z := hR₁Z
      _ ≤ P₀ := hZP₀
      _ ≤ N / m := hP₀le
  have hBT' := hBT M P₀ (N / m) hMpos hcopP₀ hM4
  have hsub : admissiblePrimes N Z r m ⊆
      (Icc 1 (N / m)).filter (fun p => p.Prime ∧ p % M = P₀ % M) := by
    intro P hP
    obtain ⟨hP1, hPp, -, -⟩ := Finset.mem_filter.1 hP
    exact Finset.mem_filter.2 ⟨hP1, hPp, hcong P hP⟩
  have hcard := Finset.card_le_card hsub
  have htot : M ≤ 2 * M.totient := le_two_mul_totient_of_dvd_prime_sq hr hMdvd
  have hlog : Nat.log 2 Z ≤ Nat.log 2 (N / m) := Nat.log_mono_right (hZP₀.trans hP₀le)
  have hdiv : N / m * m ≤ N := Nat.div_mul_le_self N m
  have h1 : (admissiblePrimes N Z r m).card * M * Nat.log 2 Z ≤
      2 * (((Icc 1 (N / m)).filter (fun p => p.Prime ∧ p % M = P₀ % M)).card * M.totient *
        Nat.log 2 (N / m)) := by
    calc (admissiblePrimes N Z r m).card * M * Nat.log 2 Z
        ≤ ((Icc 1 (N / m)).filter (fun p => p.Prime ∧ p % M = P₀ % M)).card * (2 * M.totient) *
            Nat.log 2 (N / m) := Nat.mul_le_mul (Nat.mul_le_mul hcard htot) hlog
      _ = _ := by ring
  have h2 : (admissiblePrimes N Z r m).card * M * Nat.log 2 Z ≤ 2 * (C * (N / m)) :=
    le_trans h1 (Nat.mul_le_mul_left 2 hBT')
  calc (admissiblePrimes N Z r m).card * (m * r ^ 2 * Nat.log 2 Z)
      = ((admissiblePrimes N Z r m).card * M * Nat.log 2 Z) * (g * m) := by rw [hM]; ring
    _ ≤ (2 * (C * (N / m))) * (g * m) := Nat.mul_le_mul_right _ h2
    _ = 2 * C * (N / m * m) * g := by ring
    _ ≤ 2 * C * N * g := Nat.mul_le_mul_right g (Nat.mul_le_mul_left (2 * C) hdiv)
    _ ≤ 2 * C * N * Nat.gcd m (r ^ 2) := Nat.mul_le_mul_left _ hgG

/-- **Proposition 6.2.**  See the header of this file. -/
theorem card_medium_primes_le {N Z K R₁ C : ℕ} (hBT : BrunTitchmarsh C) (hZ : 2 ≤ Z)
    (hR₁Z : R₁ ^ 8 ≤ Z) (hK : 1 ≤ K) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ (∀ p, p.Prime → Z ≤ p → ¬ p ^ 2 ∣ n) ∧
      (largePrimes Z n).Nonempty ∧ ∃ r, r.Prime ∧ K < r ∧ r < R₁ ∧ r ^ 2 ∣ s n) :
    (S.card : ℚ) ≤ 6 * C * N * ((Nat.log 2 N : ℚ) + 1) / (K * Nat.log 2 Z) := by
  classical
  have hsub : S ⊆ ((Ioo K R₁).filter Nat.Prime).biUnion (fun r => (Icc 1 N).biUnion (fun m =>
      (admissiblePrimes N Z r m).image (fun P => m * P))) := by
    intro n hn
    obtain ⟨hn1, hnN, hG1, ⟨P, hP⟩, r, hr, hKr, hrR, hr2⟩ := hS n hn
    obtain ⟨hPp, hPn, -, hZP⟩ := mem_largePrimes.1 hP
    obtain ⟨m, rfl⟩ := hPn
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hn1
    have hPm : ¬ P ∣ m := by
      rintro ⟨c, rfl⟩
      exact hG1 P hPp hZP ⟨c, by ring⟩
    have hs : s (m * P) = s m * P + σ 1 m := s_mul_prime hPp hPm
    have hmN : m ≤ N := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ P * m := Nat.mul_le_mul_right m hPp.pos
        _ ≤ N := hnN
    refine Finset.mem_biUnion.2
      ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hKr, hrR⟩, hr⟩, ?_⟩
    refine Finset.mem_biUnion.2
      ⟨m, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, hmN⟩, ?_⟩
    refine Finset.mem_image.2 ⟨P, Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 ⟨hPp.pos, ?_⟩, hPp, hZP, ?_⟩, Nat.mul_comm m P⟩
    · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm0)]
      exact hnN
    · rw [← hs, Nat.mul_comm m P]
      exact hr2
  have hcard : S.card ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
      (admissiblePrimes N Z r m).card := by
    calc S.card ≤ (((Ioo K R₁).filter Nat.Prime).biUnion (fun r => (Icc 1 N).biUnion (fun m =>
          (admissiblePrimes N Z r m).image (fun P => m * P)))).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ((Icc 1 N).biUnion (fun m =>
          (admissiblePrimes N Z r m).image (fun P => m * P))).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
          (admissiblePrimes N Z r m).card := by
          apply Finset.sum_le_sum
          intro r _
          exact le_trans Finset.card_biUnion_le
            (Finset.sum_le_sum (fun m _ => Finset.card_image_le))
  have hζ : (0 : ℚ) < (Nat.log 2 Z : ℚ) := by exact_mod_cast Nat.log_pos (by norm_num) hZ
  have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hinner : ∀ r ∈ (Ioo K R₁).filter Nat.Prime, ∀ m ∈ Icc 1 N,
      ((admissiblePrimes N Z r m).card : ℚ) ≤
        2 * C * N / ((r : ℚ) ^ 2 * Nat.log 2 Z) * (((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m) := by
    intro r hr m hm
    obtain ⟨hr1, hrp⟩ := Finset.mem_filter.1 hr
    obtain ⟨-, hrR⟩ := Finset.mem_Ioo.1 hr1
    obtain ⟨hm1, -⟩ := Finset.mem_Icc.1 hm
    have h := card_admissiblePrimes_mul_le (N := N) (m := m) hBT hR₁Z hrp hrR
    have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
    have hrQ : (0 : ℚ) < (r : ℚ) ^ 2 := by
      have h3 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hrp.pos
      positivity
    have h' : ((admissiblePrimes N Z r m).card : ℚ) * ((m : ℚ) * (r : ℚ) ^ 2 * (Nat.log 2 Z : ℚ)) ≤
        2 * C * N * ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    calc ((admissiblePrimes N Z r m).card : ℚ) * ((r : ℚ) ^ 2 * (Nat.log 2 Z : ℚ) * (m : ℚ))
        = ((admissiblePrimes N Z r m).card : ℚ) * ((m : ℚ) * (r : ℚ) ^ 2 * (Nat.log 2 Z : ℚ)) := by
          ring
      _ ≤ 2 * C * N * ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) := h'
  calc (S.card : ℚ)
      ≤ ((∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
          (admissiblePrimes N Z r m).card : ℕ) : ℚ) := by exact_mod_cast hcard
    _ = ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
          ((admissiblePrimes N Z r m).card : ℚ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [Nat.cast_sum]
    _ ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, ∑ m ∈ Icc 1 N,
          2 * C * N / ((r : ℚ) ^ 2 * Nat.log 2 Z) * (((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m) :=
        Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun m hm => hinner r hr m hm))
    _ = ∑ r ∈ (Ioo K R₁).filter Nat.Prime, 2 * C * N / ((r : ℚ) ^ 2 * Nat.log 2 Z) *
          ∑ m ∈ Icc 1 N, ((Nat.gcd m (r ^ 2) : ℕ) : ℚ) / m := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
    _ ≤ ∑ r ∈ (Ioo K R₁).filter Nat.Prime, 2 * C * N / ((r : ℚ) ^ 2 * Nat.log 2 Z) *
          (3 * ((Nat.log 2 N : ℚ) + 1)) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrp := (Finset.mem_filter.1 hr).2
        exact mul_le_mul_of_nonneg_left (sum_gcd_sq_div_le N hrp) (by positivity)
    _ = (6 * C * N * ((Nat.log 2 N : ℚ) + 1) / Nat.log 2 Z) *
          ∑ r ∈ (Ioo K R₁).filter Nat.Prime, (1 : ℚ) / (r : ℚ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hrp := (Finset.mem_filter.1 hr).2
        have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hrp.pos.ne'
        field_simp
        ring
    _ ≤ (6 * C * N * ((Nat.log 2 N : ℚ) + 1) / Nat.log 2 Z) * (1 / K) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ r ∈ (Ioo K R₁).filter Nat.Prime, (1 : ℚ) / (r : ℚ) ^ 2
            ≤ ∑ r ∈ Ioc K R₁, (1 : ℚ) / (r : ℚ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
                obtain ⟨h1, -⟩ := Finset.mem_filter.1 hr
                obtain ⟨h2, h3⟩ := Finset.mem_Ioo.1 h1
                exact Finset.mem_Ioc.2 ⟨h2, h3.le⟩) (fun r _ _ => by positivity)
          _ ≤ 1 / K := sum_inv_sq_Ioc_le K R₁ hK
    _ = 6 * C * N * ((Nat.log 2 N : ℚ) + 1) / (K * Nat.log 2 Z) := by
        field_simp

end PowerfreeAliquot
