/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The elementary reductions

The deterministic (non-analytic) steps used around the area argument:

* `succ_dvd_sigma_one`, `pow_dvd_s_iff`       : the small-primes lemma (Lemma 2.4);
* `dvd_sigma_of_dvd_s_prime_mul`              : the case `r ∥ n` (Section 6.1);
* `not_dvd_sigma_of_dvd_s`, `not_dvd_sigma_right` : the case `r ∤ n` (Section 6.1);
* `s_mul_prime`, `dvd_of_dvd_s_of_dvd`, `dvd_sub_of_dvd_linear` : the intermediate range
                                                 (Section 6.2);
* `s_mul_succ_le`, `s_mul_le_two_mul`         : the thinness bound (Lemma 5.2).
-/
import PowerfreeAliquot.Basic

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- If the prime `ℓ` divides `n` exactly once, then `ℓ + 1 ∣ σ(n)`. -/
theorem succ_dvd_sigma_one {ℓ n : ℕ} (hℓ : ℓ.Prime) (h1 : ℓ ∣ n) (h2 : ¬ ℓ ^ 2 ∣ n) :
    ℓ + 1 ∣ σ 1 n := by
  obtain ⟨a, rfl⟩ := h1
  have hla : ¬ ℓ ∣ a := by
    rintro ⟨b, rfl⟩
    exact h2 ⟨b, by ring⟩
  rw [sigma_one_prime_mul hℓ hla]
  exact Dvd.intro _ rfl

/-- If `d ∣ σ(n)`, then `d ∣ s(n) ↔ d ∣ n`. -/
theorem dvd_s_iff_of_dvd_sigma {d n : ℕ} (h : d ∣ σ 1 n) : d ∣ s n ↔ d ∣ n := by
  rw [sigma_one_eq_s_add] at h
  constructor
  · intro hs
    exact (Nat.dvd_add_right hs).1 h
  · intro hn
    exact (Nat.dvd_add_left hn).1 h

/-- **Small primes (Lemma 2.4, deterministic part).**  If a prime `ℓ ≡ -1 (mod p^t)` divides `n`
exactly once, then for every `j ≤ t` we have `p^j ∣ s(n) ↔ p^j ∣ n`.  In particular
`v_p(s(n)) = v_p(n)` whenever `v_p(n) < t`. -/
theorem pow_dvd_s_iff {p t ℓ n j : ℕ} (hℓ : ℓ.Prime) (hmod : p ^ t ∣ ℓ + 1) (h1 : ℓ ∣ n)
    (h2 : ¬ ℓ ^ 2 ∣ n) (hj : j ≤ t) : p ^ j ∣ s n ↔ p ^ j ∣ n :=
  dvd_s_iff_of_dvd_sigma
    (Dvd.dvd.trans (pow_dvd_pow p hj) (Dvd.dvd.trans hmod (succ_dvd_sigma_one hℓ h1 h2)))

/-- **The case `r ∥ n`.**  If the prime `r` does not divide `m` and `r ∣ s(r·m)`, then
`r ∣ σ(m)`. -/
theorem dvd_sigma_of_dvd_s_prime_mul {r m : ℕ} (hr : r.Prime) (hm : ¬ r ∣ m)
    (h : r ∣ s (r * m)) : r ∣ σ 1 m := by
  have h1 := sigma_one_eq_s_add (r * m)
  rw [sigma_one_prime_mul hr hm] at h1
  have h2 : r ∣ (r + 1) * σ 1 m := by
    rw [h1]
    exact Dvd.dvd.add h (Dvd.intro _ rfl)
  rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | h3
  · exfalso
    have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).1 h3
    exact hr.one_lt.ne' (Nat.dvd_one.1 this)
  · exact h3

/-- **The case `r ∤ n`, first step.**  If `r ∣ s(n)` and `r ∤ n`, then `r ∤ σ(n)`. -/
theorem not_dvd_sigma_of_dvd_s {r n : ℕ} (h : r ∣ s n) (hn : ¬ r ∣ n) : ¬ r ∣ σ 1 n :=
  fun h' => hn ((dvd_s_iff_of_dvd_sigma h').1 h)

/-- **The case `r ∤ n`, second step.**  If `r ∤ σ(AB)` with `A`, `B` coprime, then
`r ∤ σ(B)`. -/
theorem not_dvd_sigma_right {r A B : ℕ} (hc : A.Coprime B) (h : ¬ r ∣ σ 1 (A * B)) :
    ¬ r ∣ σ 1 B := by
  intro h'
  apply h
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact Dvd.dvd.mul_left h' _

/-- For a prime `P ∤ m`:  `s(m·P) = s(m)·P + σ(m)`. -/
theorem s_mul_prime {m P : ℕ} (hP : P.Prime) (h : ¬ P ∣ m) :
    s (m * P) = s m * P + σ 1 m := by
  have hc : Nat.Coprime P m := (Nat.Prime.coprime_iff_not_dvd hP).2 h
  rw [Nat.mul_comm m P, s_mul_of_coprime hc, s_prime hP]
  ring

/-- **Intermediate range, first step.**  If `g ∣ s(m)` and `g ∣ s(m)·P + σ(m)`, then
`g ∣ m`. -/
theorem dvd_of_dvd_s_of_dvd {g m P : ℕ} (h1 : g ∣ s m) (h2 : g ∣ s m * P + σ 1 m) : g ∣ m := by
  have h3 : g ∣ σ 1 m := (Nat.dvd_add_right (Dvd.dvd.mul_right h1 P)).1 h2
  exact (dvd_s_iff_of_dvd_sigma h3).1 h1

/-- **Intermediate range, second step.**  With `s(m) = g·u`, `r² = g·M`, `gcd(u, M) = 1`:
all `P` with `r² ∣ s(m)·P + σ(m)` lie in one residue class modulo `M = r²/g`. -/
theorem dvd_sub_of_dvd_linear {g M u c P P' : ℤ} (hg : g ≠ 0) (hcop : IsCoprime u M)
    (h : g * M ∣ g * u * P + c) (h' : g * M ∣ g * u * P' + c) : M ∣ P - P' := by
  have h1 : g * M ∣ g * (u * (P - P')) := by
    have e : g * (u * (P - P')) = (g * u * P + c) - (g * u * P' + c) := by ring
    rw [e]
    exact dvd_sub h h'
  have h2 : M ∣ u * (P - P') := (mul_dvd_mul_iff_left hg).1 h1
  exact hcop.symm.dvd_of_dvd_mul_left h2

/-- **Thinness (Lemma 5.2).**  If `A` is squarefree and all its prime factors are `≥ Q`, then
`(Q + 1)·s(A) ≤ ω(A)·σ(A)`. -/
theorem s_mul_succ_le (Q : ℕ) :
    ∀ A : ℕ, Squarefree A → (∀ p : ℕ, p.Prime → p ∣ A → Q ≤ p) →
      s A * (Q + 1) ≤ A.primeFactors.card * σ 1 A := by
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    intro hsq hQ
    have hA0 : A ≠ 0 := hsq.ne_zero
    rcases Nat.lt_or_ge 1 A with h1 | h1
    · have hA1 : A ≠ 1 := by omega
      have hp : (A.minFac).Prime := Nat.minFac_prime hA1
      obtain ⟨a, ha⟩ : A.minFac ∣ A := Nat.minFac_dvd A
      set p := A.minFac with hpdef
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at ha; exact hA0 ha
      have hpa : ¬ p ∣ a := by
        rintro ⟨b, rfl⟩
        have : p * p ∣ A := ⟨b, by rw [ha]; ring⟩
        exact hp.not_isUnit (hsq p this)
      have hsig : σ 1 A = (p + 1) * σ 1 a := by rw [ha]; exact sigma_one_prime_mul hp hpa
      have hsA : s A = p * s a + σ 1 a := by
        have hc : Nat.Coprime p a := (Nat.Prime.coprime_iff_not_dvd hp).2 hpa
        rw [ha, s_mul_of_coprime hc, s_prime hp]
        ring
      have hQp : Q ≤ p := hQ p hp ⟨a, ha⟩
      have halt : a < A := by
        have h2p : 2 ≤ p := hp.two_le
        have : 0 < a := Nat.pos_of_ne_zero ha0
        nlinarith
      have hasq : Squarefree a := hsq.squarefree_of_dvd ⟨p, by rw [ha]; ring⟩
      have haQ : ∀ p' : ℕ, p'.Prime → p' ∣ a → Q ≤ p' := fun p' hp' hd =>
        hQ p' hp' (Dvd.dvd.trans hd ⟨p, by rw [ha]; ring⟩)
      have hIH := ih a halt hasq haQ
      have hcard : A.primeFactors.card = a.primeFactors.card + 1 := by
        have hnot : p ∉ a.primeFactors := fun hmem => hpa (Nat.dvd_of_mem_primeFactors hmem)
        rw [ha, Nat.primeFactors_mul hp.ne_zero ha0, hp.primeFactors, ← Finset.insert_eq,
          Finset.card_insert_of_notMem hnot]
      rw [hsA, hsig, hcard]
      have e1 : p * (s a * (Q + 1)) ≤ p * (a.primeFactors.card * σ 1 a) :=
        Nat.mul_le_mul_left p hIH
      have e2 : σ 1 a * (Q + 1) ≤ σ 1 a * (p + 1) :=
        Nat.mul_le_mul_left (σ 1 a) (Nat.succ_le_succ hQp)
      nlinarith [e1, e2, Nat.zero_le (a.primeFactors.card * σ 1 a)]
    · have : A = 1 := by
        have : 0 < A := Nat.pos_of_ne_zero hA0
        omega
      subst this
      simp

/-- **Thinness, usable form.**  If moreover `2·ω(A) ≤ Q`, then `Q·s(A) ≤ 2·ω(A)·A`. -/
theorem s_mul_le_two_mul {Q A : ℕ} (hsq : Squarefree A)
    (hQ : ∀ p : ℕ, p.Prime → p ∣ A → Q ≤ p) (hk : 2 * A.primeFactors.card ≤ Q) :
    s A * Q ≤ 2 * A.primeFactors.card * A := by
  have h := s_mul_succ_le Q A hsq hQ
  rw [sigma_one_eq_s_add] at h
  have h2 : 2 * A.primeFactors.card * s A ≤ Q * s A := Nat.mul_le_mul_right (s A) hk
  nlinarith [h, h2]

end PowerfreeAliquot
