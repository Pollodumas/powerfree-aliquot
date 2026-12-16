/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Small primes (Lemma 2.4(ii))

For a finite set `𝓛` of primes, Legendre's sieve gives

  `| #{n ≤ x : no ℓ ∈ 𝓛 divides n} - x·∏_{ℓ ∈ 𝓛} (1 - 1/ℓ) | ≤ 2^#𝓛 - 1`

(`abs_card_unsifted_sub_le`, by induction on `𝓛`), and `∏ (1 - 1/ℓ) ≤ 1/(1 + ∑ 1/ℓ)`
(`sieveDensity_mul_le_one`).  Hence the number of `n ≤ N` such that no `ℓ ∈ 𝓛` divides `n`
exactly once is at most `N/(1 + ∑ 1/ℓ) + 2^#𝓛 + 2N/Λ` when all `ℓ ≥ Λ`
(`card_no_exact_prime_le`).  This replaces the use of the Chinese remainder theorem in the paper.

The divergence of `∑ 1/ℓ` over the primes `ℓ ≡ -1 (mod q)` is the explicit hypothesis
`DirichletDivergence`.
-/
import PowerfreeAliquot.Tail

open Finset

namespace PowerfreeAliquot

/-- The integers `1 ≤ n ≤ x` divisible by no element of `𝓛`. -/
def unsifted (x : ℕ) (𝓛 : Finset ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun n => ∀ ℓ ∈ 𝓛, ¬ ℓ ∣ n)

theorem mem_unsifted {x n : ℕ} {𝓛 : Finset ℕ} :
    n ∈ unsifted x 𝓛 ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ ℓ ∈ 𝓛, ¬ ℓ ∣ n := by
  simp [unsifted]

/-- One step of Legendre's sieve. -/
theorem card_unsifted_insert {x ℓ : ℕ} {𝓛 : Finset ℕ} (hℓ : ℓ.Prime) (hℓ𝓛 : ℓ ∉ 𝓛)
    (h𝓛 : ∀ p ∈ 𝓛, p.Prime) :
    (unsifted x (insert ℓ 𝓛)).card + (unsifted (x / ℓ) 𝓛).card = (unsifted x 𝓛).card := by
  classical
  have hunion : unsifted x 𝓛 =
      unsifted x (insert ℓ 𝓛) ∪ (unsifted (x / ℓ) 𝓛).image (fun n => ℓ * n) := by
    ext n
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hn
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_unsifted.1 hn
      by_cases hd : ℓ ∣ n
      · right
        obtain ⟨k, rfl⟩ := hd
        refine ⟨k, mem_unsifted.2 ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with h | h
          · subst h
            simp at h1
          · exact h
        · rw [Nat.le_div_iff_mul_le hℓ.pos, Nat.mul_comm]
          exact h2
        · intro p hp hpk
          exact h3 p hp (Dvd.dvd.mul_left hpk ℓ)
      · left
        refine mem_unsifted.2 ⟨⟨h1, h2⟩, ?_⟩
        intro p hp
        rcases Finset.mem_insert.1 hp with h | h
        · rw [h]
          exact hd
        · exact h3 p h
    · rintro (hn | ⟨k, hk, rfl⟩)
      · obtain ⟨h12, h3⟩ := mem_unsifted.1 hn
        exact mem_unsifted.2 ⟨h12, fun p hp => h3 p (Finset.mem_insert_of_mem hp)⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_unsifted.1 hk
        refine mem_unsifted.2 ⟨⟨Nat.mul_pos hℓ.pos h1, ?_⟩, ?_⟩
        · calc ℓ * k ≤ ℓ * (x / ℓ) := Nat.mul_le_mul_left ℓ h2
            _ ≤ x := Nat.mul_div_le x ℓ
        · intro p hp hpd
          rcases (h𝓛 p hp).dvd_mul.1 hpd with h | h
          · have h4 : p = ℓ := (Nat.prime_dvd_prime_iff_eq (h𝓛 p hp) hℓ).1 h
            exact hℓ𝓛 (h4 ▸ hp)
          · exact h3 p hp h
  have hdisj : Disjoint (unsifted x (insert ℓ 𝓛))
      ((unsifted (x / ℓ) 𝓛).image (fun n => ℓ * n)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨-, hnot⟩ := mem_unsifted.1 hn
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hnot ℓ (Finset.mem_insert_self ℓ 𝓛) (dvd_mul_right ℓ k)
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hℓ.pos h)]

/-- `∏_{ℓ ∈ 𝓛} (1 - 1/ℓ)`. -/
def sieveDensity (𝓛 : Finset ℕ) : ℚ := ∏ ℓ ∈ 𝓛, (1 - (1 : ℚ) / ℓ)

theorem sieveDensity_insert {ℓ : ℕ} {𝓛 : Finset ℕ} (hℓ : ℓ ∉ 𝓛) :
    sieveDensity (insert ℓ 𝓛) = (1 - (1 : ℚ) / ℓ) * sieveDensity 𝓛 := by
  unfold sieveDensity
  rw [Finset.prod_insert hℓ]

theorem sieveDensity_nonneg_le_one {𝓛 : Finset ℕ} (h𝓛 : ∀ p ∈ 𝓛, p.Prime) :
    0 ≤ sieveDensity 𝓛 ∧ sieveDensity 𝓛 ≤ 1 := by
  classical
  induction 𝓛 using Finset.induction_on with
  | empty => simp [sieveDensity]
  | insert ℓ 𝓛 hℓ ih =>
    have hℓp : ℓ.Prime := h𝓛 ℓ (Finset.mem_insert_self ℓ 𝓛)
    obtain ⟨h0, h1⟩ := ih (fun p hp => h𝓛 p (Finset.mem_insert_of_mem hp))
    have hp1 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓp.pos
    have h2 : (0 : ℚ) ≤ (1 : ℚ) / ℓ := by positivity
    have h3 : (1 : ℚ) / ℓ ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hp1
    rw [sieveDensity_insert hℓ]
    refine ⟨mul_nonneg (by linarith) h0, ?_⟩
    calc (1 - (1 : ℚ) / ℓ) * sieveDensity 𝓛 ≤ 1 * 1 :=
          mul_le_mul (by linarith) h1 h0 (by norm_num)
      _ = 1 := by norm_num

/-- **Legendre's sieve.** -/
theorem abs_card_unsifted_sub_le (𝓛 : Finset ℕ) (h𝓛 : ∀ p ∈ 𝓛, p.Prime) :
    ∀ x : ℕ, |((unsifted x 𝓛).card : ℚ) - x * sieveDensity 𝓛| ≤ 2 ^ 𝓛.card - 1 := by
  classical
  induction 𝓛 using Finset.induction_on with
  | empty =>
    intro x
    simp [unsifted, sieveDensity]
  | insert ℓ 𝓛 hℓ ih =>
    intro x
    have hℓp : ℓ.Prime := h𝓛 ℓ (Finset.mem_insert_self ℓ 𝓛)
    have h𝓛' : ∀ p ∈ 𝓛, p.Prime := fun p hp => h𝓛 p (Finset.mem_insert_of_mem hp)
    have ih1 := abs_le.1 (ih h𝓛' x)
    have ih2 := abs_le.1 (ih h𝓛' (x / ℓ))
    have hrec := card_unsifted_insert (x := x) hℓp hℓ h𝓛'
    have hrecQ : ((unsifted x (insert ℓ 𝓛)).card : ℚ) =
        (unsifted x 𝓛).card - (unsifted (x / ℓ) 𝓛).card := by
      have h1 : ((unsifted x (insert ℓ 𝓛)).card : ℚ) + (unsifted (x / ℓ) 𝓛).card =
          (unsifted x 𝓛).card := by exact_mod_cast hrec
      linarith
    obtain ⟨hP0, hP1⟩ := sieveDensity_nonneg_le_one h𝓛'
    have hℓQ : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast hℓp.pos
    have hfl1 : ((x / ℓ : ℕ) : ℚ) ≤ (x : ℚ) / ℓ := by
      have h1 := cast_div_le_mul_one_div x ℓ
      rwa [mul_one_div] at h1
    have hfl2 : (x : ℚ) / ℓ - 1 ≤ ((x / ℓ : ℕ) : ℚ) := by
      have h := Nat.lt_mul_div_succ x hℓp.pos
      have h' : (x : ℚ) < (ℓ : ℚ) * (((x / ℓ : ℕ) : ℚ) + 1) := by exact_mod_cast h
      rw [sub_le_iff_le_add, div_le_iff₀ hℓQ]
      linarith
    have hδ0 : 0 ≤ ((x : ℚ) / ℓ - ((x / ℓ : ℕ) : ℚ)) * sieveDensity 𝓛 :=
      mul_nonneg (by linarith) hP0
    have hδ1 : ((x : ℚ) / ℓ - ((x / ℓ : ℕ) : ℚ)) * sieveDensity 𝓛 ≤ 1 := by
      calc ((x : ℚ) / ℓ - ((x / ℓ : ℕ) : ℚ)) * sieveDensity 𝓛 ≤ 1 * 1 :=
            mul_le_mul (by linarith) hP1 hP0 (by norm_num)
        _ = 1 := by norm_num
    have hid : ((unsifted x 𝓛).card : ℚ) - (unsifted (x / ℓ) 𝓛).card -
        x * ((1 - (1 : ℚ) / ℓ) * sieveDensity 𝓛) =
        (((unsifted x 𝓛).card : ℚ) - x * sieveDensity 𝓛) -
          (((unsifted (x / ℓ) 𝓛).card : ℚ) - ((x / ℓ : ℕ) : ℚ) * sieveDensity 𝓛) +
          ((x : ℚ) / ℓ - ((x / ℓ : ℕ) : ℚ)) * sieveDensity 𝓛 := by ring
    have hpow : (2 : ℚ) ^ (𝓛.card + 1) - 1 = 2 * (2 ^ 𝓛.card - 1) + 1 := by ring
    rw [Finset.card_insert_of_notMem hℓ, hrecQ, sieveDensity_insert hℓ, hid, hpow, abs_le]
    constructor <;> linarith [ih1.1, ih1.2, ih2.1, ih2.2]

/-- `∏ (1 - 1/ℓ) · (1 + ∑ 1/ℓ) ≤ 1`. -/
theorem sieveDensity_mul_le_one {𝓛 : Finset ℕ} (h𝓛 : ∀ p ∈ 𝓛, p.Prime) :
    sieveDensity 𝓛 * (1 + ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ) ≤ 1 := by
  classical
  induction 𝓛 using Finset.induction_on with
  | empty => simp [sieveDensity]
  | insert ℓ 𝓛 hℓ ih =>
    have hℓp : ℓ.Prime := h𝓛 ℓ (Finset.mem_insert_self ℓ 𝓛)
    have h𝓛' : ∀ p ∈ 𝓛, p.Prime := fun p hp => h𝓛 p (Finset.mem_insert_of_mem hp)
    have ih' := ih h𝓛'
    obtain ⟨hP0, hP1⟩ := sieveDensity_nonneg_le_one h𝓛'
    have hx0 : (0 : ℚ) ≤ (1 : ℚ) / ℓ := by positivity
    have hx1 : (1 : ℚ) / ℓ ≤ 1 := by
      have h1 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓp.pos
      rw [div_le_one (by linarith)]
      exact h1
    rw [sieveDensity_insert hℓ, Finset.sum_insert hℓ]
    have h1 : (1 - (1 : ℚ) / ℓ) * (sieveDensity 𝓛 * (1 + ∑ p ∈ 𝓛, (1 : ℚ) / p)) ≤
        (1 - (1 : ℚ) / ℓ) * 1 := mul_le_mul_of_nonneg_left ih' (by linarith)
    have h2 : (1 - (1 : ℚ) / ℓ) * ((1 : ℚ) / ℓ) * sieveDensity 𝓛 ≤
        (1 - (1 : ℚ) / ℓ) * ((1 : ℚ) / ℓ) * 1 :=
      mul_le_mul_of_nonneg_left hP1 (mul_nonneg (by linarith) hx0)
    have h3 : (1 - (1 : ℚ) / ℓ) * sieveDensity 𝓛 * (1 + ((1 : ℚ) / ℓ + ∑ p ∈ 𝓛, (1 : ℚ) / p)) =
        (1 - (1 : ℚ) / ℓ) * (sieveDensity 𝓛 * (1 + ∑ p ∈ 𝓛, (1 : ℚ) / p)) +
          (1 - (1 : ℚ) / ℓ) * ((1 : ℚ) / ℓ) * sieveDensity 𝓛 := by ring
    have h4 : (0 : ℚ) ≤ (1 : ℚ) / ℓ * ((1 : ℚ) / ℓ) := mul_nonneg hx0 hx0
    rw [h3]
    linarith

/-- **Lemma 2.4(ii), finite form.**  Let `𝓛` be a finite set of primes `≥ Λ`.  The number of
`n ≤ N` such that no `ℓ ∈ 𝓛` divides `n` exactly once is at most
`N/(1 + ∑ 1/ℓ) + 2^#𝓛 + 2N/Λ`. -/
theorem card_no_exact_prime_le {N Λ : ℕ} (hΛ : 2 ≤ Λ) (𝓛 : Finset ℕ)
    (h𝓛 : ∀ p ∈ 𝓛, p.Prime ∧ Λ ≤ p) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N ∧ ∀ ℓ ∈ 𝓛, ¬ (ℓ ∣ n ∧ ¬ ℓ ^ 2 ∣ n)) :
    (S.card : ℚ) ≤ N / (1 + ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ) + 2 ^ 𝓛.card + 2 * N / Λ := by
  classical
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = S.filter (fun n => ∃ ℓ ∈ 𝓛, ℓ ^ 2 ∣ n) := ⟨_, rfl⟩
  have hsub : S ⊆ unsifted N 𝓛 ∪ S₂ := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hS n hn
    by_cases h4 : ∃ ℓ ∈ 𝓛, ℓ ^ 2 ∣ n
    · refine Finset.mem_union_right _ ?_
      rw [hS₂]
      exact Finset.mem_filter.2 ⟨hn, h4⟩
    · refine Finset.mem_union_left _ (mem_unsifted.2 ⟨⟨h1, h2⟩, ?_⟩)
      intro ℓ hℓ hd
      exact h3 ℓ hℓ ⟨hd, fun h5 => h4 ⟨ℓ, hℓ, h5⟩⟩
  have hc2 : S₂.card ≤ ∑ d ∈ Icc Λ N, N / d ^ 2 := by
    apply card_le_of_sq_dvd N Λ S₂
    intro n hn
    rw [hS₂] at hn
    obtain ⟨hnS, ℓ, hℓ, hd⟩ := Finset.mem_filter.1 hn
    obtain ⟨h1, h2, -⟩ := hS n hnS
    exact ⟨h1, h2, ℓ, (h𝓛 ℓ hℓ).2, hd⟩
  have hc2Q : (S₂.card : ℚ) ≤ 2 * (N : ℚ) / Λ :=
    le_trans (by exact_mod_cast hc2) (sum_div_sq_le N hΛ)
  have h𝓛p : ∀ p ∈ 𝓛, p.Prime := fun p hp => (h𝓛 p hp).1
  have hc1 := (abs_le.1 (abs_card_unsifted_sub_le 𝓛 h𝓛p N)).2
  have hdens := sieveDensity_mul_le_one h𝓛p
  have hS0 : (0 : ℚ) ≤ ∑ p ∈ 𝓛, (1 : ℚ) / p := Finset.sum_nonneg (fun p _ => by positivity)
  have hPi : sieveDensity 𝓛 ≤ 1 / (1 + ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ) := by
    rw [le_div_iff₀ (by linarith)]
    exact hdens
  have h2 : (N : ℚ) * sieveDensity 𝓛 ≤ N / (1 + ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ) := by
    have h3 := mul_le_mul_of_nonneg_left hPi (Nat.cast_nonneg N)
    rwa [mul_one_div] at h3
  have hcard : (S.card : ℚ) ≤ (unsifted N 𝓛).card + S₂.card := by
    have h3 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast h3
  linarith

/-- **Hypothesis (Dirichlet).**  For every modulus `q ≥ 1`, the sum of `1/ℓ` over the primes
`ℓ ≡ -1 (mod q)` is unbounded. -/
def DirichletDivergence : Prop :=
  ∀ q : ℕ, 0 < q → ∀ B : ℕ, ∃ 𝓛 : Finset ℕ,
    (∀ ℓ ∈ 𝓛, ℓ.Prime ∧ q ∣ ℓ + 1) ∧ (B : ℚ) ≤ ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ

/-- Under `DirichletDivergence`, the primes can moreover be taken `≥ Λ`. -/
theorem exists_large_primes (hD : DirichletDivergence) (q : ℕ) (hq : 0 < q) (B Λ : ℕ) :
    ∃ 𝓛 : Finset ℕ, (∀ ℓ ∈ 𝓛, ℓ.Prime ∧ q ∣ ℓ + 1 ∧ Λ ≤ ℓ) ∧
      (B : ℚ) ≤ ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ := by
  classical
  obtain ⟨𝓛, h𝓛, hsum⟩ := hD q hq (B + Λ)
  refine ⟨𝓛.filter (fun ℓ => Λ ≤ ℓ), ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hℓ
    exact ⟨(h𝓛 ℓ h1).1, (h𝓛 ℓ h1).2, h2⟩
  · have hsplit : ∑ ℓ ∈ 𝓛.filter (fun ℓ => Λ ≤ ℓ), (1 : ℚ) / ℓ +
        ∑ ℓ ∈ 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ), (1 : ℚ) / ℓ = ∑ ℓ ∈ 𝓛, (1 : ℚ) / ℓ :=
      Finset.sum_filter_add_sum_filter_not 𝓛 _ _
    have hsmall : ∑ ℓ ∈ 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ), (1 : ℚ) / ℓ ≤ (Λ : ℚ) := by
      calc ∑ ℓ ∈ 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ), (1 : ℚ) / ℓ
          ≤ ∑ _ℓ ∈ 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ), (1 : ℚ) := by
            apply Finset.sum_le_sum
            intro ℓ hℓ
            have hp := (h𝓛 ℓ (Finset.mem_filter.1 hℓ).1).1
            have h1 : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hp.pos
            rw [div_le_one (by linarith)]
            exact h1
        _ = ((𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ)).card : ℚ) := by simp
        _ ≤ (Λ : ℚ) := by
            have hsub : 𝓛.filter (fun ℓ => ¬ Λ ≤ ℓ) ⊆ Finset.range Λ := by
              intro ℓ hℓ
              have h1 := (Finset.mem_filter.1 hℓ).2
              exact Finset.mem_range.2 (by omega)
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_range] at h2
            exact_mod_cast h2
    push_cast at hsum
    linarith

end PowerfreeAliquot
