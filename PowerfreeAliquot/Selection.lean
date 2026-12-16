/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The two-attempt selection

Abstract form of Lemma 5.1 of the paper.  Let `q 0, q 1, …, q (m-1)` be numbers `> 1` (in the
application: the prime factors `≥ Z` of `n`, in decreasing order), and let `1 ≤ a` and `b` be
thresholds (in the application `a = r / L⁸`, `b = r · L⁸`).  Assume

* `hmass` : even after deleting any one `q j`, the product of the others exceeds `a`;
* `hgap`  : for `j < t`, the ratio `(q (j+1) ⋯ q t) / q j` is NOT in the open interval
            `(a / b, b / a)`  (written without division).

Then there is a set of indices `I` with last element `l` such that

  `∏_{i ∈ I} q i > b`   and   `∏_{i ∈ I, i ≠ l} q i ≤ a`.

The proof is the "two attempts": take the shortest prefix whose product exceeds `a`; if that
product is `≤ b`, drop its last element `q j` and continue with the following ones until the
product exceeds `a` again; if both attempts landed in `(a, b]`, their quotient would violate
`hgap`.
-/
import PowerfreeAliquot.Imports

open Finset

namespace PowerfreeAliquot

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- **Lemma 5.1 (two-attempt selection), abstract form.** -/
theorem exists_selection (m : ℕ) (q : ℕ → α) (a b : α)
    (hq : ∀ i < m, 1 < q i) (ha : 1 ≤ a) (hm : 0 < m)
    (hmass : ∀ j < m, a < ∏ i ∈ (range m).erase j, q i)
    (hgap : ∀ j t, j < t → t < m →
      ¬ (a * q j < b * ∏ i ∈ Ioc j t, q i ∧ a * ∏ i ∈ Ioc j t, q i < b * q j)) :
    ∃ I : Finset ℕ, ∃ l ∈ I, (∀ i ∈ I, i ≤ l) ∧ (∀ i ∈ I, i < m) ∧
      b < ∏ i ∈ I, q i ∧ ∏ i ∈ I.erase l, q i ≤ a := by
  classical
  have hapos : (0 : α) < a := lt_of_lt_of_le zero_lt_one ha
  have hqpos : ∀ i < m, 0 < q i := fun i hi => lt_trans zero_lt_one (hq i hi)
  -- prefix products
  set P : ℕ → α := fun k => ∏ i ∈ range k, q i with hP
  have hP0 : P 0 = 1 := by simp [hP]
  have hPsucc : ∀ k, P (k + 1) = P k * q k := fun k => by
    simp only [hP]; exact Finset.prod_range_succ q k
  have hPm : a < P m := by
    have h0 := hmass 0 hm
    have e : P m = q 0 * ∏ i ∈ (range m).erase 0, q i :=
      (Finset.mul_prod_erase (range m) q (Finset.mem_range.2 hm)).symm
    rw [e]
    have hx : 0 < ∏ i ∈ (range m).erase 0, q i := lt_trans hapos h0
    nlinarith [hq 0 hm]
  -- first attempt: the shortest prefix whose product exceeds `a`
  have hex : ∃ k, a < P k := ⟨m, hPm⟩
  obtain ⟨k, hk, hkmin⟩ : ∃ k, a < P k ∧ ∀ k' < k, ¬ a < P k' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k' h => Nat.find_min hex h⟩
  have hkm : k ≤ m := by
    by_contra h
    exact hkmin m (not_le.1 h) hPm
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [hP0] at hk
    exact absurd hk (not_lt.2 ha)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjm : j < m := by omega
  have hPj : P j ≤ a := not_lt.1 (hkmin j (Nat.lt_succ_self j))
  have hqj : 0 < q j := hqpos j hjm
  have hk' : a < P j * q j := by rw [← hPsucc]; exact hk
  have hPjpos : 0 < P j := by
    by_contra h
    have h1 : P j ≤ 0 := not_lt.1 h
    have : P j * q j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hqj.le
    exact absurd (lt_of_lt_of_le hk' this) (not_lt.2 hapos.le)
  by_cases hb : b < P (j + 1)
  · -- the first attempt already exceeds `b`
    refine ⟨range (j + 1), j, Finset.mem_range.2 (Nat.lt_succ_self j), ?_, ?_, hb, ?_⟩
    · intro i hi
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    · intro i hi
      exact lt_of_lt_of_le (Finset.mem_range.1 hi) hkm
    · have e : (range (j + 1)).erase j = range j := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [e]
      exact hPj
  · -- second attempt: drop `q j` and continue
    have hb' : P j * q j ≤ b := by rw [← hPsucc]; exact not_lt.1 hb
    set R : ℕ → α := fun d => P j * ∏ i ∈ Ioc j (j + d), q i with hR
    have hR0 : R 0 = P j := by simp [hR]
    have hRend : a < R (m - 1 - j) := by
      have h1 := hmass j hjm
      have e : (range m).erase j = range j ∪ Ioc j (j + (m - 1 - j)) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (range j) (Ioc j (j + (m - 1 - j))) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        have := Finset.mem_range.1 hi
        have := (Finset.mem_Ioc.1 hi').1
        omega
      rw [e, Finset.prod_union hdisj] at h1
      exact h1
    have hexR : ∃ d, a < R d := ⟨m - 1 - j, hRend⟩
    obtain ⟨d, hd, hdmin⟩ : ∃ d, a < R d ∧ ∀ d' < d, ¬ a < R d' :=
      ⟨Nat.find hexR, Nat.find_spec hexR, fun d' h => Nat.find_min hexR h⟩
    have hdle : d ≤ m - 1 - j := by
      by_contra h
      exact hdmin (m - 1 - j) (not_le.1 h) hRend
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [hR0] at hd
      exact absurd hd (not_lt.2 hPj)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    have hRe : R e ≤ a := not_lt.1 (hdmin e (Nat.lt_succ_self e))
    set t := j + (e + 1) with ht
    have hjt : j < t := by omega
    have htm : t < m := by omega
    have hRpos : 0 < ∏ i ∈ Ioc j t, q i := by
      apply Finset.prod_pos
      intro i hi
      have := (Finset.mem_Ioc.1 hi).2
      exact hqpos i (by omega)
    have hdisj : Disjoint (range j) (Ioc j t) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      have := Finset.mem_range.1 hi
      have := (Finset.mem_Ioc.1 hi').1
      omega
    have hprod : ∏ i ∈ range j ∪ Ioc j t, q i = P j * ∏ i ∈ Ioc j t, q i :=
      Finset.prod_union hdisj
    have hd' : a < P j * ∏ i ∈ Ioc j t, q i := hd
    refine ⟨range j ∪ Ioc j t, t, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_Ioc.2 ⟨hjt, le_refl t⟩)
    · intro i hi
      rcases Finset.mem_union.1 hi with h | h
      · have := Finset.mem_range.1 h
        omega
      · exact (Finset.mem_Ioc.1 h).2
    · intro i hi
      rcases Finset.mem_union.1 hi with h | h
      · have := Finset.mem_range.1 h
        omega
      · have := (Finset.mem_Ioc.1 h).2
        omega
    · -- the second attempt exceeds `b`, by the gap hypothesis
      rw [hprod]
      by_contra hle
      have hle' : P j * ∏ i ∈ Ioc j t, q i ≤ b := not_lt.1 hle
      refine hgap j t hjt htm ⟨?_, ?_⟩
      · nlinarith [mul_pos (sub_pos.2 hd') hqj, mul_nonneg (sub_nonneg.2 hb') hRpos.le]
      · nlinarith [mul_pos (sub_pos.2 hk') hRpos, mul_nonneg (sub_nonneg.2 hle') hqj.le]
    · have e1 : (range j ∪ Ioc j t).erase t = range j ∪ Ioc j (j + e) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj' : Disjoint (range j) (Ioc j (j + e)) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        have := Finset.mem_range.1 hi
        have := (Finset.mem_Ioc.1 hi').1
        omega
      rw [e1, Finset.prod_union hdisj']
      exact hRe

end PowerfreeAliquot
