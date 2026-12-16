/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# Distinct slopes

For odd squarefree `A`, the ratio `σ(A)/A` determines `A`.  Stated without division:

* `eq_of_mul_sigma_eq` : if `A`, `A'` are odd and squarefree and `A·σ(A') = A'·σ(A)`,
                          then `A = A'`;
* `eq_of_mul_s_eq`     : the same with `s` in place of `σ` (the form used for the determinant).

This is Lemma 3.2 of the paper.
-/
import PowerfreeAliquot.Basic

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- If `q` is an odd prime and `m` is odd, squarefree, with all prime factors `≤ q`,
then `q ∤ σ(m)`.  (Each factor `p + 1` of `σ(m)` is even and at most `q + 1 < 2q`.) -/
theorem not_dvd_sigma_one_of_primeFactors_le {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∀ m : ℕ, Squarefree m → Odd m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) → ¬ q ∣ σ 1 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hsq hodd hle hdvd
    have hm0 : m ≠ 0 := hsq.ne_zero
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · -- `m > 1`: peel off the least prime factor
      have hm1 : m ≠ 1 := by omega
      have hp : (m.minFac).Prime := Nat.minFac_prime hm1
      obtain ⟨a, ha⟩ : m.minFac ∣ m := Nat.minFac_dvd m
      set p := m.minFac with hpdef
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at ha; exact hm0 ha
      have hpa : ¬ p ∣ a := by
        rintro ⟨b, rfl⟩
        have : p * p ∣ m := ⟨b, by rw [ha]; ring⟩
        exact hp.not_isUnit (hsq p this)
      have hsig : σ 1 m = (p + 1) * σ 1 a := by rw [ha]; exact sigma_one_prime_mul hp hpa
      have hpodd : Odd p := by
        rcases hp.eq_two_or_odd' with h2 | h2
        · exfalso
          have : 2 ∣ m := by rw [← h2]; exact ⟨a, ha⟩
          rcases hodd with ⟨k, hk⟩
          omega
        · exact h2
      have hpq : p ≤ q := hle p hp ⟨a, ha⟩
      have halt : a < m := by
        have h2p : 2 ≤ p := hp.two_le
        have : 0 < a := Nat.pos_of_ne_zero ha0
        nlinarith
      have hasq : Squarefree a := hsq.squarefree_of_dvd ⟨p, by rw [ha]; ring⟩
      have haodd : Odd a := by
        rcases Nat.even_or_odd a with he | ho
        · exfalso
          rcases he with ⟨k, hk⟩
          rcases hodd with ⟨j, hj⟩
          have : m = 2 * (p * k) := by rw [ha, hk]; ring
          omega
        · exact ho
      have hale : ∀ p' : ℕ, p'.Prime → p' ∣ a → p' ≤ q := fun p' hp' hd =>
        hle p' hp' (Dvd.dvd.trans hd ⟨p, by rw [ha]; ring⟩)
      rw [hsig] at hdvd
      rcases (Nat.Prime.dvd_mul hq).1 hdvd with hd | hd
      · -- `q ∣ p + 1` is impossible: `p + 1` is even, `q` is odd, and `p + 1 ≤ q + 1 < 2q`
        rcases hd with ⟨c, hc⟩
        have hqodd : Odd q := (hq.eq_two_or_odd').resolve_left hq2
        rcases hpodd with ⟨i, hi⟩
        rcases hqodd with ⟨j, hj⟩
        have hq3 : 2 ≤ q := hq.two_le
        -- `p + 1 = q * c`, with `p + 1` even and `q` odd, so `c` is even; `c ≥ 2` contradicts size
        rcases Nat.even_or_odd c with ⟨d, hd⟩ | ⟨d, hd⟩
        · have hd0 : d ≠ 0 := by
            rintro rfl; simp at hd; subst hd; omega
          have : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
          nlinarith
        · -- `c` odd would make `q * c` odd, but `p + 1` is even
          have : q * c = 2 * (2 * j * d + j + d) + 1 := by rw [hj, hd]; ring
          omega
      · exact ih a halt hasq haodd hale hd
    · -- `m = 1`
      have : m = 1 := by omega
      subst this
      rw [sigma_one] at hdvd
      exact hq.one_lt.ne' (Nat.dvd_one.1 hdvd)

/-- **Distinct slopes (σ form).**  On odd squarefree integers, `A ↦ σ(A)/A` is injective. -/
theorem eq_of_mul_sigma_eq :
    ∀ A' : ℕ, Squarefree A' → Odd A' → ∀ A : ℕ, Squarefree A → Odd A →
      A * σ 1 A' = A' * σ 1 A → A = A' := by
  intro A'
  induction A' using Nat.strong_induction_on with
  | _ A' ih =>
    intro hsq' hodd' A hsq hodd heq
    have hA'0 : A' ≠ 0 := hsq'.ne_zero
    have hA0 : A ≠ 0 := hsq.ne_zero
    rcases Nat.lt_or_ge 1 A' with h1 | h1
    · -- `A' > 1`: let `q` be its largest prime factor
      have hne : A'.primeFactors.Nonempty := by
        refine ⟨A'.minFac, ?_⟩
        exact Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd A', hA'0⟩
      obtain ⟨q, hqmem, hqmax⟩ := Finset.exists_max_image A'.primeFactors (fun p => p) hne
      have hq : q.Prime := (Nat.mem_primeFactors.1 hqmem).1
      have hqA' : q ∣ A' := (Nat.mem_primeFactors.1 hqmem).2.1
      have hle : ∀ p : ℕ, p.Prime → p ∣ A' → p ≤ q := fun p hp hd =>
        hqmax p (Nat.mem_primeFactors.2 ⟨hp, hd, hA'0⟩)
      have hq2 : q ≠ 2 := by
        rintro rfl
        rcases hodd' with ⟨k, hk⟩
        rcases hqA' with ⟨c, hc⟩
        omega
      -- `q ∣ A`
      have hqA : q ∣ A := by
        have h1 : q ∣ A * σ 1 A' := by rw [heq]; exact Dvd.dvd.mul_right hqA' _
        rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
        · exact h
        · exact absurd h (not_dvd_sigma_one_of_primeFactors_le hq hq2 A' hsq' hodd' hle)
      obtain ⟨a', ha'⟩ := hqA'
      obtain ⟨a, ha⟩ := hqA
      have hqa' : ¬ q ∣ a' := by
        rintro ⟨b, rfl⟩
        have : q * q ∣ A' := ⟨b, by rw [ha']; ring⟩
        exact hq.not_isUnit (hsq' q this)
      have hqa : ¬ q ∣ a := by
        rintro ⟨b, rfl⟩
        have : q * q ∣ A := ⟨b, by rw [ha]; ring⟩
        exact hq.not_isUnit (hsq q this)
      have hs' : σ 1 A' = (q + 1) * σ 1 a' := by rw [ha']; exact sigma_one_prime_mul hq hqa'
      have hs : σ 1 A = (q + 1) * σ 1 a := by rw [ha]; exact sigma_one_prime_mul hq hqa
      have ha'0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hA'0 ha'
      have ha'lt : a' < A' := by
        have h2q : 2 ≤ q := hq.two_le
        have : 0 < a' := Nat.pos_of_ne_zero ha'0
        nlinarith
      have ha'sq : Squarefree a' := hsq'.squarefree_of_dvd ⟨q, by rw [ha']; ring⟩
      have hasq : Squarefree a := hsq.squarefree_of_dvd ⟨q, by rw [ha]; ring⟩
      have ha'odd : Odd a' := by
        rcases Nat.even_or_odd a' with he | ho
        · exfalso
          rcases he with ⟨k, hk⟩
          rcases hodd' with ⟨j, hj⟩
          have : A' = 2 * (q * k) := by rw [ha', hk]; ring
          omega
        · exact ho
      have haodd : Odd a := by
        rcases Nat.even_or_odd a with he | ho
        · exfalso
          rcases he with ⟨k, hk⟩
          rcases hodd with ⟨j, hj⟩
          have : A = 2 * (q * k) := by rw [ha, hk]; ring
          omega
        · exact ho
      -- cancel `q (q + 1)`
      have hcancel : a * σ 1 a' = a' * σ 1 a := by
        have hpos : 0 < q * (q + 1) := Nat.mul_pos hq.pos (Nat.succ_pos q)
        have e : q * (q + 1) * (a * σ 1 a') = q * (q + 1) * (a' * σ 1 a) := by
          have := heq
          rw [hs', hs, ha, ha'] at this
          calc q * (q + 1) * (a * σ 1 a') = q * a * ((q + 1) * σ 1 a') := by ring
            _ = q * a' * ((q + 1) * σ 1 a) := this
            _ = q * (q + 1) * (a' * σ 1 a) := by ring
        exact Nat.eq_of_mul_eq_mul_left hpos e
      have := ih a' ha'lt ha'sq ha'odd a hasq haodd hcancel
      rw [ha, ha', this]
    · -- `A' = 1`: then `σ(A) = A`, so `A = 1`
      have hA'1 : A' = 1 := by
        have : 0 < A' := Nat.pos_of_ne_zero hA'0
        omega
      subst hA'1
      rw [sigma_one, Nat.mul_one, Nat.one_mul] at heq
      by_contra hne
      have hA1 : 1 < A := by
        have : 0 < A := Nat.pos_of_ne_zero hA0
        omega
      have := s_pos hA1
      have h2 := sigma_one_eq_s_add A
      omega

/-- **Distinct slopes (`s` form).**  For odd squarefree `A₁`, `A₂`, the points
`(A₁, s(A₁))` and `(A₂, s(A₂))` are collinear with the origin only if `A₁ = A₂`. -/
theorem eq_of_mul_s_eq {A₁ A₂ : ℕ} (h₁ : Squarefree A₁) (o₁ : Odd A₁)
    (h₂ : Squarefree A₂) (o₂ : Odd A₂) (h : A₁ * s A₂ = A₂ * s A₁) : A₁ = A₂ := by
  apply eq_of_mul_sigma_eq A₂ h₂ o₂ A₁ h₁ o₁
  rw [sigma_one_eq_s_add, sigma_one_eq_s_add, Nat.mul_add, Nat.mul_add, h, Nat.mul_comm A₁ A₂]

end PowerfreeAliquot
