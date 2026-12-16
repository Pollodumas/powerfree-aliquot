/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Chebyshev's bound in dyadic form, and sums of `1/p` over short ranges

`chebyshevDyadic` proves, for every `t`,

  `#{p prime : t < p ≤ 2t} · log₂ t ≤ 2t`,

from `∏_{t < p ≤ 2t} p ∣ C(2t, t) ≤ 4^t`.  This is the only information on the distribution of
primes used for the conditions (G3) and (G4); it replaces Mertens' theorem (Lemma 2.2 of the
paper).

Consequences, with `log₂ = Nat.log 2`:

* `sum_inv_primes_Icc_le` : `∑ 1/p ≤ 2w / log₂ A` over the primes in `[Y₁, Y₂] ⊆ (A, A·2^w]`;
* `sum_inv_nearPrimes_le` : `∑ 1/q ≤ 2w / log₂ (Z - 1)` over the primes `q ≥ Z` with
  `R/Ω < q < Ω·R`, when `2Ω² ≤ 2^w`.
-/
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Bounds
import PowerfreeAliquot.Exceptional

open Finset

namespace PowerfreeAliquot

/-- **Chebyshev's bound, dyadic form** (as a statement). -/
def ChebyshevDyadic : Prop :=
  ∀ t : ℕ, ((Ioc t (2 * t)).filter Nat.Prime).card * Nat.log 2 t ≤ 2 * t

/-- **Chebyshev's bound, dyadic form.**  The primes in `(t, 2t]` divide the binomial coefficient
`C(2t, t) ≤ 4^t`. -/
theorem chebyshevDyadic : ChebyshevDyadic := by
  intro t
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst h0
    simp
  have hdvd : ∏ p ∈ (Ioc t (2 * t)).filter Nat.Prime, p ∣ (2 * t).choose t := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.prime
    · intro p hp
      obtain ⟨hp1, hpp⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hp1
      exact hpp.dvd_choose h1 (by omega) h2
  have hpos : 0 < (2 * t).choose t := Nat.choose_pos (by omega)
  have h1 : t ^ ((Ioc t (2 * t)).filter Nat.Prime).card ≤
      ∏ p ∈ (Ioc t (2 * t)).filter Nat.Prime, p :=
    Finset.pow_card_le_prod _ _ _
      (fun p hp => (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1.le)
  have h2 : ∏ p ∈ (Ioc t (2 * t)).filter Nat.Prime, p ≤ (2 * t).choose t :=
    Nat.le_of_dvd hpos hdvd
  have h3 : (2 * t).choose t ≤ 2 ^ (2 * t) := Nat.choose_le_two_pow _ _
  have h4 : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 ht.ne'
  have h5 : 2 ^ (Nat.log 2 t * ((Ioc t (2 * t)).filter Nat.Prime).card) ≤ 2 ^ (2 * t) := by
    calc 2 ^ (Nat.log 2 t * ((Ioc t (2 * t)).filter Nat.Prime).card)
        = (2 ^ Nat.log 2 t) ^ ((Ioc t (2 * t)).filter Nat.Prime).card := by rw [pow_mul]
      _ ≤ t ^ ((Ioc t (2 * t)).filter Nat.Prime).card := Nat.pow_le_pow_left h4 _
      _ ≤ ∏ p ∈ (Ioc t (2 * t)).filter Nat.Prime, p := h1
      _ ≤ (2 * t).choose t := h2
      _ ≤ 2 ^ (2 * t) := h3
  have h6 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h5
  rw [Nat.mul_comm]
  exact h6

/-- One dyadic block: `∑_{t < p ≤ 2t} 1/p ≤ 2 / log₂ t`. -/
theorem sum_inv_primes_block_le (hC : ChebyshevDyadic) {t : ℕ} (ht : 2 ≤ t) :
    ∑ p ∈ Ioc t (2 * t), (if p.Prime then (1 : ℚ) / p else 0) ≤ 2 / (Nat.log 2 t : ℚ) := by
  have hL : (0 : ℚ) < (Nat.log 2 t : ℚ) := by exact_mod_cast Nat.log_pos (by norm_num) ht
  have htQ : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
  rw [← Finset.sum_filter]
  calc ∑ p ∈ (Ioc t (2 * t)).filter Nat.Prime, (1 : ℚ) / p
      ≤ ∑ _p ∈ (Ioc t (2 * t)).filter Nat.Prime, (1 : ℚ) / t := by
        apply Finset.sum_le_sum
        intro p hp
        have hpt : t < p := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
        apply one_div_le_one_div_of_le htQ
        exact_mod_cast hpt.le
    _ = (((Ioc t (2 * t)).filter Nat.Prime).card : ℚ) / t := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 / (Nat.log 2 t : ℚ) := by
        rw [div_le_div_iff₀ htQ hL]
        exact_mod_cast hC t

/-- `w` dyadic blocks: `∑_{A < p ≤ A·2^w} 1/p ≤ 2w / log₂ A`. -/
theorem sum_inv_primes_Ioc_le (hC : ChebyshevDyadic) {A : ℕ} (hA : 2 ≤ A) (w : ℕ) :
    ∑ p ∈ Ioc A (A * 2 ^ w), (if p.Prime then (1 : ℚ) / p else 0) ≤
      2 * w / (Nat.log 2 A : ℚ) := by
  have hL : (0 : ℚ) < (Nat.log 2 A : ℚ) := by exact_mod_cast Nat.log_pos (by norm_num) hA
  induction w with
  | zero => simp
  | succ w ih =>
    have h1 : A ≤ A * 2 ^ w := Nat.le_mul_of_pos_right A (by positivity)
    have h2 : A * 2 ^ w ≤ A * 2 ^ (w + 1) :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ w))
    rw [← Finset.sum_Ioc_consecutive _ h1 h2]
    have h3 : A * 2 ^ (w + 1) = 2 * (A * 2 ^ w) := by ring
    rw [h3]
    have h4 := sum_inv_primes_block_le hC (t := A * 2 ^ w) (le_trans hA h1)
    have h5 : (2 : ℚ) / (Nat.log 2 (A * 2 ^ w) : ℚ) ≤ 2 / (Nat.log 2 A : ℚ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hL
      exact_mod_cast Nat.log_mono_right h1
    have h6 : (2 : ℚ) * ((w + 1 : ℕ) : ℚ) / (Nat.log 2 A : ℚ) =
        2 * w / (Nat.log 2 A : ℚ) + 2 / (Nat.log 2 A : ℚ) := by
      push_cast
      ring
    rw [h6]
    linarith

/-- `∑ 1/p ≤ 2w / log₂ A` over the primes in `[Y₁, Y₂] ⊆ (A, A·2^w]`. -/
theorem sum_inv_primes_Icc_le (hC : ChebyshevDyadic) {A w Y₁ Y₂ : ℕ} (hA : 2 ≤ A)
    (h1 : A < Y₁) (h2 : Y₂ ≤ A * 2 ^ w) :
    ∑ p ∈ (Icc Y₁ Y₂).filter Nat.Prime, (1 : ℚ) / p ≤ 2 * w / (Nat.log 2 A : ℚ) := by
  rw [Finset.sum_filter]
  calc ∑ p ∈ Icc Y₁ Y₂, (if p.Prime then (1 : ℚ) / p else 0)
      ≤ ∑ p ∈ Ioc A (A * 2 ^ w), (if p.Prime then (1 : ℚ) / p else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hp
          exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
        · intro p _ _
          split_ifs <;> positivity
    _ ≤ 2 * w / (Nat.log 2 A : ℚ) := sum_inv_primes_Ioc_le hC hA w

/-- `∑ 1/q ≤ 2w / log₂ (Z - 1)` over the primes `q ≥ Z` with `R < Ω·q` and `q < Ω·R`, when
`2Ω² ≤ 2^w`. -/
theorem sum_inv_nearPrimes_le (hC : ChebyshevDyadic) {Z N Ω R w : ℕ} (hZ : 3 ≤ Z)
    (hw : 2 * Ω ^ 2 ≤ 2 ^ w) :
    ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q ≤ 2 * w / (Nat.log 2 (Z - 1) : ℚ) := by
  classical
  have hLZ : (0 : ℚ) < (Nat.log 2 (Z - 1) : ℚ) := by
    exact_mod_cast Nat.log_pos (by norm_num) (by omega : 2 ≤ Z - 1)
  rcases (nearPrimes Z N Ω R).eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    positivity
  have hq₀mem : (nearPrimes Z N Ω R).min' hne ∈ nearPrimes Z N Ω R := Finset.min'_mem _ hne
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = (nearPrimes Z N Ω R).min' hne := ⟨_, rfl⟩
  rw [← hq₀] at hq₀mem
  obtain ⟨hq₀Icc, -, hRq₀, -⟩ := Finset.mem_filter.1 hq₀mem
  have hZq₀ : Z ≤ q₀ := (Finset.mem_Icc.1 hq₀Icc).1
  have hsub : nearPrimes Z N Ω R ⊆ (Icc q₀ (Ω ^ 2 * q₀)).filter Nat.Prime := by
    intro q hq
    obtain ⟨-, hqp, -, hqR⟩ := Finset.mem_filter.1 hq
    have h1 : q₀ ≤ q := by
      rw [hq₀]
      exact Finset.min'_le _ q hq
    have h2 : q ≤ Ω ^ 2 * q₀ := by
      calc q ≤ Ω * R := hqR.le
        _ ≤ Ω * (Ω * q₀) := Nat.mul_le_mul_left Ω hRq₀.le
        _ = Ω ^ 2 * q₀ := by ring
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hqp⟩
  have hA : 2 ≤ q₀ - 1 := by omega
  have hbound : Ω ^ 2 * q₀ ≤ (q₀ - 1) * 2 ^ w := by
    have h1 : q₀ ≤ 2 * (q₀ - 1) := by omega
    calc Ω ^ 2 * q₀ ≤ Ω ^ 2 * (2 * (q₀ - 1)) := Nat.mul_le_mul_left _ h1
      _ = (q₀ - 1) * (2 * Ω ^ 2) := by ring
      _ ≤ (q₀ - 1) * 2 ^ w := Nat.mul_le_mul_left _ hw
  have hlog : Nat.log 2 (Z - 1) ≤ Nat.log 2 (q₀ - 1) := Nat.log_mono_right (by omega)
  calc ∑ q ∈ nearPrimes Z N Ω R, (1 : ℚ) / q
      ≤ ∑ q ∈ (Icc q₀ (Ω ^ 2 * q₀)).filter Nat.Prime, (1 : ℚ) / q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 2 * w / (Nat.log 2 (q₀ - 1) : ℚ) :=
        sum_inv_primes_Icc_le hC hA (by omega) hbound
    _ ≤ 2 * w / (Nat.log 2 (Z - 1) : ℚ) := by
        apply div_le_div_of_nonneg_left (by positivity) hLZ
        exact_mod_cast hlog

end PowerfreeAliquot
