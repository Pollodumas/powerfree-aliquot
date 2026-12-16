/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The two-step selection, for a finite set of integers

The same statement as `exists_selection` (Lemma 5.1), but for a finite set `P` of integers `≥ 2`
ordered by size instead of an indexed sequence.  This is the form used for the prime factors of
an integer in `Choice.lean`.

Hypotheses, with `a ≥ 1`:
* `hmass` : for every `q ∈ P`, the product of the other elements exceeds `a`;
* `hgap`  : for `t < q` in `P`, with `R` the product of the elements `p` of `P` with
            `t ≤ p < q`, it is not the case that `a·q < b·R` and `a·R < b·q`.

Conclusion: there are `J ⊆ P` and `l = min J` with `∏ J > b` and `∏ (J \ {l}) ≤ a`.
-/
import PowerfreeAliquot.Imports

open Finset

namespace PowerfreeAliquot

/-- **Lemma 5.1, finite-set form.** -/
theorem exists_selection_finset (P : Finset ℕ) (a b : ℚ)
    (hP : ∀ p ∈ P, 2 ≤ p) (ha : 1 ≤ a) (hne : P.Nonempty)
    (hmass : ∀ q ∈ P, a < ∏ p ∈ P.erase q, (p : ℚ))
    (hgap : ∀ q ∈ P, ∀ t ∈ P, t < q →
      ¬ (a * q < b * ∏ p ∈ P.filter (fun p => t ≤ p ∧ p < q), (p : ℚ) ∧
         a * ∏ p ∈ P.filter (fun p => t ≤ p ∧ p < q), (p : ℚ) < b * q)) :
    ∃ J, J ⊆ P ∧ ∃ l ∈ J, (∀ p ∈ J, l ≤ p) ∧ b < ∏ p ∈ J, (p : ℚ) ∧
      ∏ p ∈ J.erase l, (p : ℚ) ≤ a := by
  classical
  have hapos : (0 : ℚ) < a := lt_of_lt_of_le zero_lt_one ha
  have hpos : ∀ p ∈ P, (0 : ℚ) < (p : ℚ) := fun p hp => by
    have := hP p hp
    exact_mod_cast (by omega : 0 < p)
  have hprodpos : ∀ S : Finset ℕ, S ⊆ P → (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := fun S hS =>
    Finset.prod_pos (fun p hp => hpos p (hS hp))
  -- `U x`: the elements of `P` that are `≥ x`
  set U : ℕ → Finset ℕ := fun x => P.filter (fun p => x ≤ p) with hU
  -- first attempt: the largest `q ∈ P` such that the product of the elements `≥ q` exceeds `a`
  set C : Finset ℕ := P.filter (fun x => a < ∏ p ∈ U x, (p : ℚ)) with hC
  have hCne : C.Nonempty := by
    refine ⟨P.min' hne, Finset.mem_filter.2 ⟨Finset.min'_mem P hne, ?_⟩⟩
    have hUmin : U (P.min' hne) = P := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact Finset.min'_le P p hp
    rw [hUmin]
    have hq := Finset.min'_mem P hne
    have h1 := hmass _ hq
    have h2 : (∏ p ∈ P, (p : ℚ)) = (P.min' hne : ℚ) * ∏ p ∈ P.erase (P.min' hne), (p : ℚ) :=
      (Finset.mul_prod_erase P (fun p => (p : ℚ)) hq).symm
    rw [h2]
    have h3 : (2 : ℚ) ≤ (P.min' hne : ℚ) := by exact_mod_cast hP _ hq
    nlinarith
  set q : ℕ := C.max' hCne with hq
  have hqC : q ∈ C := Finset.max'_mem C hCne
  have hqP : q ∈ P := (Finset.mem_filter.1 hqC).1
  have hA₀ : a < ∏ p ∈ U q, (p : ℚ) := (Finset.mem_filter.1 hqC).2
  have hqmax : ∀ y ∈ P, q < y → ¬ a < ∏ p ∈ U y, (p : ℚ) := by
    intro y hy hlt hay
    have : y ≤ q := Finset.le_max' C y (Finset.mem_filter.2 ⟨hy, hay⟩)
    omega
  -- `V`: the elements `> q`
  set V : Finset ℕ := P.filter (fun p => q < p) with hV
  have hVle : ∏ p ∈ V, (p : ℚ) ≤ a := by
    rcases V.eq_empty_or_nonempty with hV0 | hVne
    · rw [hV0, Finset.prod_empty]; exact ha
    · set y := V.min' hVne with hy
      have hyV : y ∈ V := Finset.min'_mem V hVne
      have hyP : y ∈ P := (Finset.mem_filter.1 hyV).1
      have hqy : q < y := (Finset.mem_filter.1 hyV).2
      have hVU : V = U y := by
        ext p
        simp only [hV, hU, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hqp⟩
          exact ⟨hp, Finset.min'_le V p (Finset.mem_filter.2 ⟨hp, hqp⟩)⟩
        · rintro ⟨hp, hyp⟩
          exact ⟨hp, by omega⟩
      rw [hVU]
      exact not_lt.1 (hqmax y hyP hqy)
  have hUq : U q = insert q V := by
    ext p
    simp only [hV, hU, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hp, hqp⟩
      rcases Nat.eq_or_lt_of_le hqp with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hp, h⟩
    · rintro (h | ⟨hp, h⟩)
      · subst h; exact ⟨hqP, le_refl _⟩
      · exact ⟨hp, h.le⟩
  have hqV : q ∉ V := by
    intro h
    have := (Finset.mem_filter.1 h).2
    omega
  have hA₀' : ∏ p ∈ U q, (p : ℚ) = (q : ℚ) * ∏ p ∈ V, (p : ℚ) := by
    rw [hUq, Finset.prod_insert hqV]
  have hqpos : (0 : ℚ) < (q : ℚ) := hpos q hqP
  have hVpos : (0 : ℚ) < ∏ p ∈ V, (p : ℚ) := hprodpos V (Finset.filter_subset _ _)
  by_cases hb : b < ∏ p ∈ U q, (p : ℚ)
  · -- the first attempt exceeds `b`
    refine ⟨U q, Finset.filter_subset _ _, q, ?_, ?_, hb, ?_⟩
    · exact Finset.mem_filter.2 ⟨hqP, le_refl _⟩
    · intro p hp
      exact (Finset.mem_filter.1 hp).2
    · have : (U q).erase q = V := by
        rw [hUq, Finset.erase_insert hqV]
      rw [this]
      exact hVle
  · -- second attempt: drop `q`
    have hb' : (q : ℚ) * ∏ p ∈ V, (p : ℚ) ≤ b := by
      rw [← hA₀']; exact not_lt.1 hb
    have hA₀'' : a < (q : ℚ) * ∏ p ∈ V, (p : ℚ) := by rw [← hA₀']; exact hA₀
    -- `W x`: the elements `≥ x` other than `q`
    set W : ℕ → Finset ℕ := fun x => P.filter (fun p => x ≤ p ∧ p ≠ q) with hW
    set Lq : Finset ℕ := P.filter (fun p => p < q) with hLq
    have hLne : Lq.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hPe : P.erase q = V := by
        ext p
        simp only [hV, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hne', hp⟩
          refine ⟨hp, ?_⟩
          by_contra hle
          have hlt : p < q := by omega
          have : p ∈ Lq := Finset.mem_filter.2 ⟨hp, hlt⟩
          rw [hempty] at this
          exact absurd this (Finset.notMem_empty p)
        · rintro ⟨hp, hlt⟩
          exact ⟨by omega, hp⟩
      have h1 := hmass q hqP
      rw [hPe] at h1
      exact absurd h1 (not_lt.2 hVle)
    set D : Finset ℕ := Lq.filter (fun x => a < ∏ p ∈ W x, (p : ℚ)) with hD
    have hDne : D.Nonempty := by
      refine ⟨Lq.min' hLne, Finset.mem_filter.2 ⟨Finset.min'_mem Lq hLne, ?_⟩⟩
      have hx₀ := Finset.min'_mem Lq hLne
      have hx₀q : Lq.min' hLne < q := (Finset.mem_filter.1 hx₀).2
      have hWe : W (Lq.min' hLne) = P.erase q := by
        ext p
        simp only [hW, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hp, -, hne'⟩
          exact ⟨hne', hp⟩
        · rintro ⟨hne', hp⟩
          refine ⟨hp, ?_, hne'⟩
          by_cases hlt : p < q
          · exact Finset.min'_le Lq p (Finset.mem_filter.2 ⟨hp, hlt⟩)
          · omega
      rw [hWe]
      exact hmass q hqP
    set t : ℕ := D.max' hDne with ht
    have htD : t ∈ D := Finset.max'_mem D hDne
    have htL : t ∈ Lq := (Finset.mem_filter.1 htD).1
    have htP : t ∈ P := (Finset.mem_filter.1 htL).1
    have htq : t < q := (Finset.mem_filter.1 htL).2
    have hA₁ : a < ∏ p ∈ W t, (p : ℚ) := (Finset.mem_filter.1 htD).2
    have htmax : ∀ y ∈ P, t < y → y < q → ¬ a < ∏ p ∈ W y, (p : ℚ) := by
      intro y hy hty hyq hay
      have : y ≤ t :=
        Finset.le_max' D y (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hy, hyq⟩, hay⟩)
      omega
    -- `V₂`: the elements `> t` other than `q`
    set V₂ : Finset ℕ := P.filter (fun p => t < p ∧ p ≠ q) with hV₂
    have hV₂le : ∏ p ∈ V₂, (p : ℚ) ≤ a := by
      set M : Finset ℕ := P.filter (fun p => t < p ∧ p < q) with hM
      rcases M.eq_empty_or_nonempty with hM0 | hMne
      · have hVV : V₂ = V := by
          ext p
          simp only [hV₂, hV, Finset.mem_filter]
          constructor
          · rintro ⟨hp, htp, hne'⟩
            refine ⟨hp, ?_⟩
            by_contra hle
            have hlt : p < q := by omega
            have : p ∈ M := Finset.mem_filter.2 ⟨hp, htp, hlt⟩
            rw [hM0] at this
            exact absurd this (Finset.notMem_empty p)
          · rintro ⟨hp, hqp⟩
            exact ⟨hp, by omega, by omega⟩
        rw [hVV]; exact hVle
      · set y := M.min' hMne with hy
        have hyM : y ∈ M := Finset.min'_mem M hMne
        have hyP : y ∈ P := (Finset.mem_filter.1 hyM).1
        have hty : t < y := (Finset.mem_filter.1 hyM).2.1
        have hyq : y < q := (Finset.mem_filter.1 hyM).2.2
        have hVW : V₂ = W y := by
          ext p
          simp only [hV₂, hW, Finset.mem_filter]
          constructor
          · rintro ⟨hp, htp, hne'⟩
            refine ⟨hp, ?_, hne'⟩
            by_cases hlt : p < q
            · exact Finset.min'_le M p (Finset.mem_filter.2 ⟨hp, htp, hlt⟩)
            · omega
          · rintro ⟨hp, hyp, hne'⟩
            exact ⟨hp, by omega, hne'⟩
        rw [hVW]
        exact not_lt.1 (htmax y hyP hty hyq)
    -- `Rset`: the elements `p` with `t ≤ p < q`
    set Rset : Finset ℕ := P.filter (fun p => t ≤ p ∧ p < q) with hRset
    have hWt : W t = Rset ∪ V := by
      ext p
      simp only [hW, hRset, hV, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, htp, hne'⟩
        by_cases hlt : p < q
        · exact Or.inl ⟨hp, htp, hlt⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, htp, hlt⟩ | ⟨hp, hqp⟩)
        · exact ⟨hp, htp, by omega⟩
        · exact ⟨hp, by omega, by omega⟩
    have hdisj : Disjoint Rset V := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have h1 := (Finset.mem_filter.1 hp).2.2
      have h2 := (Finset.mem_filter.1 hp').2
      omega
    have hA₁' : ∏ p ∈ W t, (p : ℚ) = (∏ p ∈ Rset, (p : ℚ)) * ∏ p ∈ V, (p : ℚ) := by
      rw [hWt, Finset.prod_union hdisj]
    have hRpos : (0 : ℚ) < ∏ p ∈ Rset, (p : ℚ) := hprodpos Rset (Finset.filter_subset _ _)
    have htW : t ∈ W t := Finset.mem_filter.2 ⟨htP, le_refl _, by omega⟩
    refine ⟨W t, Finset.filter_subset _ _, t, htW, ?_, ?_, ?_⟩
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.1
    · -- the second attempt exceeds `b`, by the gap hypothesis
      by_contra hle
      have hle' : (∏ p ∈ Rset, (p : ℚ)) * ∏ p ∈ V, (p : ℚ) ≤ b := by
        rw [← hA₁']; exact not_lt.1 hle
      have hA₁'' : a < (∏ p ∈ Rset, (p : ℚ)) * ∏ p ∈ V, (p : ℚ) := by rw [← hA₁']; exact hA₁
      refine hgap q hqP t htP htq ⟨?_, ?_⟩
      · nlinarith [mul_pos (sub_pos.2 hA₁'') hqpos, mul_nonneg (sub_nonneg.2 hb') hRpos.le]
      · nlinarith [mul_pos (sub_pos.2 hA₀'') hRpos, mul_nonneg (sub_nonneg.2 hle') hqpos.le]
    · have hWe : (W t).erase t = V₂ := by
        ext p
        simp only [hW, hV₂, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hne', hp, htp, hne''⟩
          exact ⟨hp, by omega, hne''⟩
        · rintro ⟨hp, htp, hne''⟩
          exact ⟨by omega, hp, by omega, hne''⟩
      rw [hWe]
      exact hV₂le

end PowerfreeAliquot
