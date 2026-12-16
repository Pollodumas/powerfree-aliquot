/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The area lemma

Let `S` be a finite set of lattice points in the box `(0, U] × (0, V]` such that, for any two
distinct points `p`, `q` of `S`, the determinant `p.1 * q.2 - q.1 * p.2` is a NONZERO multiple
of `D > 0`.  Then `(#S - 1) · D ≤ 2 · U · V`.

Geometrically: sort the points by slope; the triangles spanned by the origin and two
slope-neighbours have disjoint interiors, area at least `D / 2`, and lie inside the box.

The formal proof replaces the picture by a potential function.  For a point `(a, s)` of the box
let `G(a, s)` be twice the area of the part of the box lying below the ray from the origin
through `(a, s)`:

  `G(a, s) = U² · s / a`              if the ray leaves the box through the right side,
  `G(a, s) = 2·U·V - V² · a / s`      if it leaves through the top side.

Then `0 ≤ G ≤ 2UV`, and if `p` has smaller slope than `q` then `det(p, q) ≤ G(q) - G(p)`
(`det_le_G_sub`).  Summing along the points sorted by slope gives the lemma (`card_le_of_det`).

This is Lemma 3.3 of the paper.
-/
import PowerfreeAliquot.Basic

namespace PowerfreeAliquot

/-- Twice the area of the part of the box `[0,U] × [0,V]` below the ray through `(a, s)`. -/
def G (U V a s : ℚ) : ℚ :=
  if s * U ≤ V * a then U ^ 2 * s / a else 2 * U * V - V ^ 2 * a / s

theorem G_of_low {U V a s : ℚ} (h : s * U ≤ V * a) : G U V a s = U ^ 2 * s / a := by
  simp [G, h]

theorem G_of_high {U V a s : ℚ} (h : ¬ s * U ≤ V * a) :
    G U V a s = 2 * U * V - V ^ 2 * a / s := by
  simp [G, h]

theorem G_nonneg {U V a s : ℚ} (ha : 0 < a) (haU : a ≤ U) (hs : 0 < s) (hsV : s ≤ V) :
    0 ≤ G U V a s := by
  have hU : 0 < U := lt_of_lt_of_le ha haU
  have hV : 0 < V := lt_of_lt_of_le hs hsV
  by_cases h : s * U ≤ V * a
  · rw [G_of_low h]; positivity
  · rw [G_of_high h]
    have h' : V * a < s * U := not_le.1 h
    have hb : V ^ 2 * a / s ≤ U * V := by
      rw [div_le_iff₀ hs]
      nlinarith [mul_lt_mul_of_pos_left h' hV]
    nlinarith [mul_pos hU hV]

theorem G_le {U V a s : ℚ} (ha : 0 < a) (haU : a ≤ U) (hs : 0 < s) (hsV : s ≤ V) :
    G U V a s ≤ 2 * U * V := by
  have hU : 0 < U := lt_of_lt_of_le ha haU
  have hV : 0 < V := lt_of_lt_of_le hs hsV
  by_cases h : s * U ≤ V * a
  · rw [G_of_low h, div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h hU.le, mul_pos (mul_pos hU hV) ha]
  · rw [G_of_high h]
    have : 0 ≤ V ^ 2 * a / s := by positivity
    linarith

/-- **The key inequality.**  If `(a, s)` and `(a', s')` lie in the box and the first has the
smaller slope, then the determinant is at most the increment of the potential. -/
theorem det_le_G_sub {U V a s a' s' : ℚ}
    (ha : 0 < a) (haU : a ≤ U) (hs : 0 < s) (hsV : s ≤ V)
    (ha' : 0 < a') (ha'U : a' ≤ U) (hs' : 0 < s') (hs'V : s' ≤ V)
    (hdet : 0 < a * s' - a' * s) :
    a * s' - a' * s ≤ G U V a' s' - G U V a s := by
  have hU : 0 < U := lt_of_lt_of_le ha haU
  have hV : 0 < V := lt_of_lt_of_le hs hsV
  by_cases h : s * U ≤ V * a
  · by_cases h' : s' * U ≤ V * a'
    · -- both rays leave through the right side
      rw [G_of_low h, G_of_low h']
      have e : U ^ 2 * s' / a' - U ^ 2 * s / a = U ^ 2 * (a * s' - a' * s) / (a * a') := by
        field_simp
      rw [e, le_div_iff₀ (mul_pos ha ha')]
      have haa : a * a' ≤ U ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 haa) hdet.le]
    · -- the first ray leaves through the right side, the second through the top
      rw [G_of_low h, G_of_high h']
      have h'' : V * a' ≤ s' * U := (not_le.1 h').le
      have e : 2 * U * V - V ^ 2 * a' / s' - U ^ 2 * s / a
          = (2 * U * V * (a * s') - V ^ 2 * a' * a - U ^ 2 * s * s') / (a * s') := by
        field_simp
      rw [e, le_div_iff₀ (mul_pos ha hs')]
      have has' : a * s' ≤ U * V := by nlinarith
      nlinarith [mul_nonneg hdet.le (sub_nonneg.2 has'),
        mul_nonneg (sub_nonneg.2 h'') (sub_nonneg.2 h)]
  · by_cases h' : s' * U ≤ V * a'
    · -- impossible: the first ray is steeper than the diagonal, the second is not
      exfalso
      have h1 : V * a < s * U := not_le.1 h
      nlinarith [mul_pos (sub_pos.2 h1) hs', mul_nonneg (sub_nonneg.2 h') hs.le,
        mul_pos hV hdet]
    · -- both rays leave through the top side
      rw [G_of_high h, G_of_high h']
      have e : 2 * U * V - V ^ 2 * a' / s' - (2 * U * V - V ^ 2 * a / s)
          = V ^ 2 * (a * s' - a' * s) / (s * s') := by
        field_simp
        ring
      rw [e, le_div_iff₀ (mul_pos hs hs')]
      have hss : s * s' ≤ V ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hss) hdet.le]

/-- The slope of a lattice point, as a rational number. -/
def slope (p : ℤ × ℤ) : ℚ := (p.2 : ℚ) / (p.1 : ℚ)

theorem det_eq_zero_of_slope_eq {p q : ℤ × ℤ} (hp : 0 < p.1) (hq : 0 < q.1)
    (h : slope p = slope q) : p.1 * q.2 - q.1 * p.2 = 0 := by
  have hp' : (p.1 : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q.1 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold slope at h
  rw [div_eq_div_iff hp' hq'] at h
  have h2 : p.2 * q.1 = q.2 * p.1 := by exact_mod_cast h
  linarith

theorem det_pos_of_slope_lt {p q : ℤ × ℤ} (hp : 0 < p.1) (hq : 0 < q.1)
    (h : slope p < slope q) : 0 < p.1 * q.2 - q.1 * p.2 := by
  have hp' : (0 : ℚ) < (p.1 : ℚ) := by exact_mod_cast hp
  have hq' : (0 : ℚ) < (q.1 : ℚ) := by exact_mod_cast hq
  unfold slope at h
  rw [div_lt_div_iff₀ hp' hq'] at h
  have h2 : p.2 * q.1 < q.2 * p.1 := by exact_mod_cast h
  linarith

/-- Inductive form of the area lemma: the potential of the steepest point of `S` is at least
`(#S - 1) · D`. -/
theorem card_sub_one_mul_le_G (U V D : ℤ) (S : Finset (ℤ × ℤ)) :
    (∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ D ∣ p.1 * q.2 - q.1 * p.2) →
    ∀ m ∈ S, (∀ x ∈ S, slope x ≤ slope m) →
      (((S.card : ℤ) - 1) * D : ℚ) ≤ G U V m.1 m.2 := by
  refine Finset.induction_on_max_value (motive := fun S : Finset (ℤ × ℤ) =>
    (∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ D ∣ p.1 * q.2 - q.1 * p.2) →
    ∀ m ∈ S, (∀ x ∈ S, slope x ≤ slope m) →
      (((S.card : ℤ) - 1) * D : ℚ) ≤ G U V m.1 m.2) slope S ?_ ?_
  · intro _ _ m hm
    exact absurd hm (Finset.notMem_empty m)
  · intro a S' haS' hmax ih hbox hdet m hm hmmax
    have hbox' : ∀ p ∈ S', 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V :=
      fun p hp => hbox p (Finset.mem_insert_of_mem hp)
    have hdet' : ∀ p ∈ S', ∀ q ∈ S', p ≠ q →
        p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ D ∣ p.1 * q.2 - q.1 * p.2 :=
      fun p hp q hq hpq =>
        hdet p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq
    have haS : a ∈ insert a S' := Finset.mem_insert_self a S'
    obtain ⟨ha1, ha1U, ha2, ha2V⟩ := hbox a haS
    -- the steepest point of `insert a S'` is `a`
    have hma : m = a := by
      by_contra hne
      have hmS' : m ∈ S' := by
        rcases Finset.mem_insert.1 hm with h | h
        · exact absurd h hne
        · exact h
      have h1 : slope m ≤ slope a := hmax m hmS'
      have h2 : slope a ≤ slope m := hmmax a haS
      have heq : slope m = slope a := le_antisymm h1 h2
      have hm1 : 0 < m.1 := (hbox m hm).1
      exact (hdet m hm a haS hne).1 (det_eq_zero_of_slope_eq hm1 ha1 heq)
    subst hma
    have hcard : (insert m S').card = S'.card + 1 := Finset.card_insert_of_notMem haS'
    rw [hcard]
    have hGm : (0 : ℚ) ≤ G U V m.1 m.2 :=
      G_nonneg (by exact_mod_cast ha1) (by exact_mod_cast ha1U)
        (by exact_mod_cast ha2) (by exact_mod_cast ha2V)
    rcases S'.eq_empty_or_nonempty with hS' | hS'
    · subst hS'
      simpa using hGm
    · -- let `m'` be the steepest point of `S'`
      obtain ⟨m', hm'S', hm'max⟩ := Finset.exists_max_image S' slope hS'
      have hm'ins : m' ∈ insert m S' := Finset.mem_insert_of_mem hm'S'
      obtain ⟨hb1, hb1U, hb2, hb2V⟩ := hbox m' hm'ins
      have hne : m' ≠ m := by
        rintro rfl
        exact haS' hm'S'
      have hslope : slope m' < slope m := by
        refine lt_of_le_of_ne (hmax m' hm'S') ?_
        intro heq
        exact (hdet m' hm'ins m haS hne).1 (det_eq_zero_of_slope_eq hb1 ha1 heq)
      have hpos : 0 < m'.1 * m.2 - m.1 * m'.2 := det_pos_of_slope_lt hb1 ha1 hslope
      have hdvd : D ∣ m'.1 * m.2 - m.1 * m'.2 := (hdet m' hm'ins m haS hne).2
      have hge : D ≤ m'.1 * m.2 - m.1 * m'.2 := Int.le_of_dvd hpos hdvd
      have hgeQ : (D : ℚ) ≤ (m'.1 : ℚ) * (m.2 : ℚ) - (m.1 : ℚ) * (m'.2 : ℚ) := by
        exact_mod_cast hge
      have hposQ : (0 : ℚ) < (m'.1 : ℚ) * (m.2 : ℚ) - (m.1 : ℚ) * (m'.2 : ℚ) := by
        exact_mod_cast hpos
      have hkey := det_le_G_sub (U := (U : ℚ)) (V := (V : ℚ))
        (a := (m'.1 : ℚ)) (s := (m'.2 : ℚ)) (a' := (m.1 : ℚ)) (s' := (m.2 : ℚ))
        (by exact_mod_cast hb1) (by exact_mod_cast hb1U)
        (by exact_mod_cast hb2) (by exact_mod_cast hb2V)
        (by exact_mod_cast ha1) (by exact_mod_cast ha1U)
        (by exact_mod_cast ha2) (by exact_mod_cast ha2V) hposQ
      have hih := ih hbox' hdet' m' hm'S' hm'max
      push_cast
      push_cast at hih
      linarith

/-- **The area lemma.**  A set of lattice points in the box `(0, U] × (0, V]` whose pairwise
determinants are nonzero multiples of `D > 0` has at most `1 + 2UV/D` elements. -/
theorem card_le_of_det (S : Finset (ℤ × ℤ)) (U V D : ℤ) (hD : 0 < D)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hbox : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
    (hdet : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p.1 * q.2 - q.1 * p.2 ≠ 0 ∧ D ∣ p.1 * q.2 - q.1 * p.2) :
    ((S.card : ℤ) - 1) * D ≤ 2 * U * V := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have : 0 ≤ 2 * U * V := by positivity
    simp only [Finset.card_empty, Nat.cast_zero, zero_sub, neg_mul, one_mul]
    linarith
  · obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S slope hS
    obtain ⟨h1, h1U, h2, h2V⟩ := hbox m hmS
    have hlow := card_sub_one_mul_le_G U V D S hbox hdet m hmS hmmax
    have hup : G U V m.1 m.2 ≤ 2 * (U : ℚ) * (V : ℚ) :=
      G_le (by exact_mod_cast h1) (by exact_mod_cast h1U)
        (by exact_mod_cast h2) (by exact_mod_cast h2V)
    have : (((S.card : ℤ) - 1) * D : ℚ) ≤ 2 * (U : ℚ) * (V : ℚ) := le_trans hlow hup
    exact_mod_cast this

end PowerfreeAliquot
