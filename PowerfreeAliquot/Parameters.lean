/-
Part of the Lean 4 development accompanying the paper
"Powerfree sums of proper divisors: the squarefree and cubefree cases".
See README.md for authorship, scope and verification records.

# The choice of parameters, and Theorem 1.3

`tail_bound` : under the Brun–Titchmarsh hypothesis with constant `C`, for all `m ≥ 8` and `K ≥ 1`
there is `N₀` such that for `N ≥ N₀`

  `#{n ≤ N : r² ∣ s(n) for some prime r > K} ≤ (80/m + 12·C·m²/K)·N`.

`tailEstimate_of_brunTitchmarsh` deduces `TailEstimate` (Theorem 1.3) by taking `m ≈ K^(1/3)`.

The parameters, for `ℓ = log₂ N`, `ζ = ⌊ℓ/m²⌋`, `b = ℓ + 1`, `u = ζ·m`:

  `Z = 2^ζ`, `κ = 2m²`, `μ = W = m`, `Θ = ⌊N/(Z^m·m)⌋`, `β = m·b`, `γ = 2m·b²`,
  `R₁ = 2κγ`, `Ω = 2κβγ`, `R₂ = ⌊√(N·ℓ)⌋`, `Y₁ = 2^(⌊ℓ/2⌋ - 2u)`, `Y₂ = 2^(⌊ℓ/2⌋ + u)`.

"`N` large" is used only through inequalities of the form `(a·(ζ+1))^e ≤ 2^(ζ/c)`
(`pow_le_two_pow_div`).
-/
import PowerfreeAliquot.Tail

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace PowerfreeAliquot

/-- Exponentials beat polynomials: `(a·(ζ+1))^e ≤ 2^(ζ/c)` for `ζ ≥ 2ec·(2aec)`. -/
theorem pow_le_two_pow_div (a e c : ℕ) (hc : 0 < c) (he : 0 < e) :
    ∃ ζ₀, ∀ ζ, ζ₀ ≤ ζ → (a * (ζ + 1)) ^ e ≤ 2 ^ (ζ / c) := by
  refine ⟨2 * e * c * (2 * a * e * c), fun ζ hζ => ?_⟩
  have hec : 0 < 2 * e * c := by positivity
  obtain ⟨k, hk⟩ : ∃ k, k = ζ / (2 * e * c) := ⟨_, rfl⟩
  have hk1 : 2 * a * e * c ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le hec]
    calc 2 * a * e * c * (2 * e * c) = 2 * e * c * (2 * a * e * c) := by ring
      _ ≤ ζ := hζ
  have hk2 : ζ < 2 * e * c * (k + 1) := by
    rw [hk]
    exact Nat.lt_mul_div_succ ζ hec
  have hk3 : k < 2 ^ k := Nat.lt_two_pow_self
  have hk4 : 2 * e * c * k ≤ ζ := by
    rw [hk]
    exact Nat.mul_div_le ζ (2 * e * c)
  -- `a·(ζ+1) ≤ 2^(2k)`
  have h1 : a * (ζ + 1) ≤ 2 ^ k * 2 ^ k := by
    calc a * (ζ + 1) ≤ a * (2 * e * c * (k + 1)) := Nat.mul_le_mul_left a (by omega)
      _ = (2 * a * e * c) * (k + 1) := by ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul (le_trans hk1 hk3.le) hk3
  -- `2k·e ≤ ζ/c`
  have h2 : 2 * k * e ≤ ζ / c := by
    rw [Nat.le_div_iff_mul_le hc]
    calc 2 * k * e * c = 2 * e * c * k := by ring
      _ ≤ ζ := hk4
  calc (a * (ζ + 1)) ^ e ≤ (2 ^ k * 2 ^ k) ^ e := Nat.pow_le_pow_left h1 e
    _ = 2 ^ (2 * k * e) := by
        rw [← pow_add, ← pow_mul]
        congr 1
        ring
    _ ≤ 2 ^ (ζ / c) := Nat.pow_le_pow_right (by norm_num) h2

/-- `ζ - 1 ≤ log₂ (2^ζ - 1)` for `ζ ≥ 1`. -/
theorem pred_le_log_two_pow_sub_one {ζ : ℕ} (hζ : 1 ≤ ζ) : ζ - 1 ≤ Nat.log 2 (2 ^ ζ - 1) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  obtain ⟨z, rfl⟩ : ∃ z, ζ = z + 1 := ⟨ζ - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  rw [Nat.add_sub_cancel, pow_succ]
  omega

/-- `⌊√(N·ℓ)⌋ · (m·b) ≤ 2^y` when `N < 2^(ℓ+1)`, `ℓ ≤ b`, `m²b³ ≤ 2^ζ` and `ℓ + 1 + ζ ≤ 2y`. -/
theorem sqrt_mul_le_two_pow {N ℓ m b ζ y : ℕ} (hN : N < 2 ^ (ℓ + 1)) (hℓb : ℓ ≤ b)
    (hc : m ^ 2 * b ^ 3 ≤ 2 ^ ζ) (hy : ℓ + 1 + ζ ≤ 2 * y) :
    Nat.sqrt (N * ℓ) * (m * b) ≤ 2 ^ y := by
  rw [← Nat.pow_le_pow_iff_left (n := 2) (by norm_num)]
  calc (Nat.sqrt (N * ℓ) * (m * b)) ^ 2 = (Nat.sqrt (N * ℓ)) ^ 2 * (m ^ 2 * b ^ 2) := by ring
    _ ≤ (N * ℓ) * (m ^ 2 * b ^ 2) := Nat.mul_le_mul_right _ (Nat.sqrt_le' (N * ℓ))
    _ ≤ (2 ^ (ℓ + 1) * b) * (m ^ 2 * b ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hN.le hℓb)
    _ = 2 ^ (ℓ + 1) * (m ^ 2 * b ^ 3) := by ring
    _ ≤ 2 ^ (ℓ + 1) * 2 ^ ζ := Nat.mul_le_mul_left _ hc
    _ = 2 ^ (ℓ + 1 + ζ) := by rw [← pow_add]
    _ ≤ 2 ^ (2 * y) := Nat.pow_le_pow_right (by norm_num) hy
    _ = (2 ^ y) ^ 2 := by rw [← pow_mul, Nat.mul_comm]

/-- `2^y · ⌊√(N·ℓ)⌋ ≤ Θ·R₁` when `2^ℓ ≤ N ≤ 2·(2^u·m)·Θ`, `2y + 2u ≤ ℓ` and `4m²ℓ ≤ R₁²`. -/
theorem two_pow_mul_sqrt_le {N ℓ m u y Θ R₁ : ℕ} (hNlow : 2 ^ ℓ ≤ N) (hm : 0 < m)
    (hΘ : N ≤ 2 * (2 ^ u * m) * Θ) (hy : 2 * y + 2 * u ≤ ℓ) (hR : 4 * m ^ 2 * ℓ ≤ R₁ ^ 2) :
    2 ^ y * Nat.sqrt (N * ℓ) ≤ Θ * R₁ := by
  have hDpos : 0 < (2 * (2 ^ u * m)) ^ 2 := by positivity
  rw [← Nat.pow_le_pow_iff_left (n := 2) (by norm_num)]
  apply Nat.le_of_mul_le_mul_right _ hDpos
  calc (2 ^ y * Nat.sqrt (N * ℓ)) ^ 2 * (2 * (2 ^ u * m)) ^ 2
      = (Nat.sqrt (N * ℓ)) ^ 2 * (2 ^ (2 * y + 2 * u) * (4 * m ^ 2)) := by ring
    _ ≤ (N * ℓ) * (2 ^ (2 * y + 2 * u) * (4 * m ^ 2)) :=
        Nat.mul_le_mul_right _ (Nat.sqrt_le' (N * ℓ))
    _ ≤ (N * ℓ) * (2 ^ ℓ * (4 * m ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hy))
    _ ≤ (N * ℓ) * (N * (4 * m ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hNlow)
    _ = N ^ 2 * (4 * m ^ 2 * ℓ) := by ring
    _ ≤ N ^ 2 * R₁ ^ 2 := Nat.mul_le_mul_left _ hR
    _ ≤ (2 * (2 ^ u * m) * Θ) ^ 2 * R₁ ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hΘ 2)
    _ = (Θ * R₁) ^ 2 * (2 * (2 ^ u * m)) ^ 2 := by ring

/-- The tail bound, once `N` is large in terms of `m`: the hypotheses are the four inequalities
that "`N` large" is used for. -/
theorem tail_bound_of_large {C m K N w : ℕ} (hBT : BrunTitchmarsh C) (hm : 8 ≤ m) (hK : 1 ≤ K)
    (hζ2 : 2 ≤ Nat.log 2 N / m ^ 2)
    (hd : (8 * m ^ 3 * (Nat.log 2 N + 1) ^ 2) ^ 8 ≤ 2 ^ (Nat.log 2 N / m ^ 2))
    (hw1 : 2 * (8 * m ^ 4 * (Nat.log 2 N + 1) ^ 3) ^ 2 ≤ 2 ^ w)
    (hw2 : 2 * w * 2 ^ (2 * m ^ 2) * m ≤ Nat.log 2 N / m ^ 2 - 1) :
    ((tailSet K N).card : ℚ) ≤ (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N := by
  -- notation
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 N := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ℓ / m ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ℓ + 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ζ * m := ⟨_, rfl⟩
  rw [← hℓ, ← hζ] at hζ2 hw2
  rw [← hℓ, ← hζ, ← hb] at hd
  rw [← hℓ, ← hb] at hw1
  -- basic facts
  have hm1 : 1 ≤ m := by omega
  have hm2pos : 0 < m ^ 2 := by positivity
  have hℓlow : m ^ 2 * ζ ≤ ℓ := by
    rw [hζ]
    exact Nat.mul_div_le ℓ (m ^ 2)
  have hℓup : ℓ < m ^ 2 * ζ + m ^ 2 := by
    have h := Nat.lt_mul_div_succ ℓ hm2pos
    rw [← hζ, Nat.mul_add, Nat.mul_one] at h
    exact h
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.log_zero_right] at hℓ
    rw [hℓ, Nat.zero_div] at hζ
    omega
  have hNlow : 2 ^ ℓ ≤ N := by
    rw [hℓ]
    exact Nat.pow_log_le_self 2 hN0
  have hNup : N < 2 ^ (ℓ + 1) := by
    rw [hℓ]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  have hb1 : 1 ≤ b := by omega
  have hm2ζ : m ^ 2 ≤ m ^ 2 * ζ := Nat.le_mul_of_pos_right _ (by omega)
  have hζℓ : ζ ≤ ℓ := le_trans (Nat.le_mul_of_pos_left ζ hm2pos) hℓlow
  have hmu : m * u = m ^ 2 * ζ := by
    rw [hu]
    ring
  have h8ζ : 8 * ζ ≤ u := by
    rw [hu, Nat.mul_comm 8 ζ]
    exact Nat.mul_le_mul_left ζ hm
  have hu16 : 16 ≤ u := by omega
  have hum_le : u * m ≤ ℓ := by
    rw [Nat.mul_comm, hmu]
    exact hℓlow
  have h8u : 8 * u ≤ u * m := by
    rw [Nat.mul_comm u m]
    exact Nat.mul_le_mul_right u hm
  have h16m : 16 * m ≤ u * m := Nat.mul_le_mul_right m hu16
  -- `x = 8m³b²`
  obtain ⟨x, hxdef⟩ : ∃ x, x = 8 * m ^ 3 * b ^ 2 := ⟨_, rfl⟩
  have hx : x = 2 * (2 * m ^ 2) * (2 * m * b ^ 2) := by
    rw [hxdef]
    ring
  have hΩeq : 8 * m ^ 4 * b ^ 3 = 2 * (2 * m ^ 2) * (m * b) * (2 * m * b ^ 2) := by ring
  have h4m2 : 4 * m ^ 2 ≤ x := by
    have h1 : 1 ≤ 2 * m * b ^ 2 := Nat.mul_pos (Nat.mul_pos (by norm_num) hm1) (pow_pos hb1 2)
    calc 4 * m ^ 2 = 4 * m ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ 4 * m ^ 2 * (2 * m * b ^ 2) := Nat.mul_le_mul_left _ h1
      _ = x := by rw [hxdef]; ring
  have hmx : m ≤ x := by
    have h1 : 0 < 8 * m ^ 2 * b ^ 2 := by positivity
    calc m ≤ m * (8 * m ^ 2 * b ^ 2) := Nat.le_mul_of_pos_right m h1
      _ = x := by rw [hxdef]; ring
  have hbx : b ≤ x := by
    have h1 : 0 < 8 * m ^ 3 * b := by positivity
    calc b ≤ b * (8 * m ^ 3 * b) := Nat.le_mul_of_pos_right b h1
      _ = x := by rw [hxdef]; ring
  have h2bm : 2 * b * m ≤ x := by
    have h1 : 0 < 4 * m ^ 2 * b := by positivity
    calc 2 * b * m ≤ 2 * b * m * (4 * m ^ 2 * b) := Nat.le_mul_of_pos_right _ h1
      _ = x := by rw [hxdef]; ring
  have hx1 : 1 ≤ x := le_trans hm1 hmx
  have hxZ : x ^ 8 ≤ 2 ^ ζ := by
    rw [hxdef]
    exact hd
  have hx_le : x ≤ 2 ^ ζ := le_trans (Nat.le_self_pow (by norm_num) x) hxZ
  have hc : m ^ 2 * b ^ 3 ≤ 2 ^ ζ := by
    calc m ^ 2 * b ^ 3 ≤ x ^ 2 * x ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hmx 2) (Nat.pow_le_pow_left hbx 3)
      _ = x ^ 5 := by ring
      _ ≤ x ^ 8 := Nat.pow_le_pow_right hx1 (by norm_num)
      _ ≤ 2 ^ ζ := hxZ
  -- hypotheses of `card_tailSet_le`
  have hZ2 : 2 < 2 ^ ζ := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ζ := Nat.pow_le_pow_right (by norm_num) hζ2
  have hκZ : 2 * (2 * m ^ 2) ≤ 2 ^ ζ := by
    calc 2 * (2 * m ^ 2) = 4 * m ^ 2 := by ring
      _ ≤ x := h4m2
      _ ≤ 2 ^ ζ := hx_le
  have hβ : 0 < m * b := Nat.mul_pos hm1 hb1
  have hγ : 0 < 2 * m * b ^ 2 := by positivity
  have hZm : (2 ^ ζ) ^ m = 2 ^ u := by rw [← pow_mul, hu]
  have hDpos : 0 < (2 ^ ζ) ^ m * m := by positivity
  have h2D : 2 * ((2 ^ ζ) ^ m * m) ≤ N := by
    rw [hZm]
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : m + 1 + u ≤ m * u := by
      have h3 : 8 * u ≤ m * u := Nat.mul_le_mul_right u hm
      have h4 : m * 16 ≤ m * u := Nat.mul_le_mul_left m hu16
      omega
    calc 2 * (2 ^ u * m) ≤ 2 * (2 ^ u * 2 ^ m) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h1.le)
      _ = 2 ^ (m + 1 + u) := by
          rw [pow_add, pow_add]
          ring
      _ ≤ 2 ^ (m * u) := Nat.pow_le_pow_right (by norm_num) h2
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by rw [hmu]; exact hℓlow)
      _ ≤ N := hNlow
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ, Θ = N / ((2 ^ ζ) ^ m * m) := ⟨_, rfl⟩
  have hΘ2 : 2 ≤ Θ := by
    rw [hΘdef]
    exact (Nat.le_div_iff_mul_le hDpos).2 h2D
  have hΘN : Θ * (2 ^ ζ) ^ m * m ≤ N := by
    rw [hΘdef, Nat.mul_assoc]
    exact Nat.div_mul_le_self N _
  have hΘlow : N ≤ 2 * (2 ^ u * m) * Θ := by
    have h1 := Nat.lt_mul_div_succ N hDpos
    rw [← hΘdef, hZm] at h1
    have h2 : 2 ^ u * m ≤ 2 ^ u * m * Θ := Nat.le_mul_of_pos_right _ (by omega)
    calc N ≤ 2 ^ u * m * (Θ + 1) := h1.le
      _ = 2 ^ u * m * Θ + 2 ^ u * m := by ring
      _ ≤ 2 ^ u * m * Θ + 2 ^ u * m * Θ := Nat.add_le_add_left h2 _
      _ = 2 * (2 ^ u * m) * Θ := by ring
  have hR₂ : N * Nat.log 2 N < (Nat.sqrt (N * ℓ) + 1) ^ 2 := by
    rw [← hℓ]
    exact Nat.lt_succ_sqrt' (N * ℓ)
  have hY₂ : Nat.sqrt (N * ℓ) * (m * b) ≤ 2 ^ (ℓ / 2 + u) :=
    sqrt_mul_le_two_pow hNup (by omega) hc (by omega)
  have hY₁ : 2 ^ (ℓ / 2 - 2 * u) * Nat.sqrt (N * ℓ) ≤
      Θ * (2 * (2 * m ^ 2) * (2 * m * b ^ 2)) := by
    apply two_pow_mul_sqrt_le hNlow hm1 hΘlow (by omega)
    rw [← hx]
    calc 4 * m ^ 2 * ℓ ≤ x * x := Nat.mul_le_mul h4m2 (le_trans (by omega) hbx)
      _ = x ^ 2 := by ring
  have hNZ : N < (2 ^ ζ) ^ (2 * m ^ 2 + 1) := by
    rw [← pow_mul]
    have h1 : ℓ + 1 ≤ ζ * (2 * m ^ 2 + 1) := by
      have h2 : ζ * (2 * m ^ 2 + 1) = 2 * (m ^ 2 * ζ) + ζ := by ring
      rw [h2]
      omega
    exact lt_of_lt_of_le hNup (Nat.pow_le_pow_right (by norm_num) h1)
  have hR₁Z : (2 * (2 * m ^ 2) * (2 * m * b ^ 2)) ^ 8 ≤ 2 ^ ζ := by
    rw [← hx]
    exact hxZ
  have hζ1Q : (0 : ℚ) < ((ζ - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < ζ - 1)
  have hε : ∀ R, 1 ≤ R → R ≤ N →
      ∑ q ∈ nearPrimes (2 ^ ζ) N (2 * (2 * m ^ 2) * (m * b) * (2 * m * b ^ 2)) R, (1 : ℚ) / q ≤
        2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ) := by
    intro R _ _
    have h1 : 2 * (2 * (2 * m ^ 2) * (m * b) * (2 * m * b ^ 2)) ^ 2 ≤ 2 ^ w := by
      rw [← hΩeq]
      exact hw1
    have h2 := sum_inv_nearPrimes_le chebyshevDyadic (Z := 2 ^ ζ) (N := N) (R := R)
      (by omega : 3 ≤ 2 ^ ζ) h1
    refine le_trans h2 ?_
    apply div_le_div_of_nonneg_left (by positivity) hζ1Q
    exact_mod_cast pred_le_log_two_pow_sub_one (by omega : 1 ≤ ζ)
  have hmain := card_tailSet_le (N := N) (Z := 2 ^ ζ) (κ := 2 * m ^ 2) (μ := m) (W := m) (Θ := Θ)
    (β := m * b) (γ := 2 * m * b ^ 2) (R₁ := 2 * (2 * m ^ 2) * (2 * m * b ^ 2))
    (R₂ := Nat.sqrt (N * ℓ)) (Ω := 2 * (2 * m ^ 2) * (m * b) * (2 * m * b ^ 2))
    (Y₁ := 2 ^ (ℓ / 2 - 2 * u)) (Y₂ := 2 ^ (ℓ / 2 + u)) (K := K) (C := C)
    (ε := 2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ))
    hBT hZ2 hκZ hβ hγ (by omega) (le_refl _) (by positivity) (le_refl _) hR₂ hY₂ hY₁ hNZ hΘN
    hR₁Z hK hm1 hm1 hε
  -- bounds for the eight terms, all in terms of `N/m`
  have hNQ : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
  have hT0 : (1 : ℚ) ≤ (N : ℚ) / m := by
    rw [le_div_iff₀ hmQ, one_mul]
    have h1 : m ≤ N :=
      le_trans hmx (le_trans hx_le (le_trans (Nat.pow_le_pow_right (by norm_num) hζℓ) hNlow))
    exact_mod_cast h1
  have hT1 : ((∑ d ∈ Icc (2 ^ ζ) N, N / d ^ 2 : ℕ) : ℚ) ≤ (N : ℚ) / m := by
    have h1 := sum_div_sq_le N (Z := 2 ^ ζ) (by omega)
    have h2 : 2 * m ≤ 2 ^ ζ := by
      have h3 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
      omega
    have h3 : (2 : ℚ) * m ≤ ((2 ^ ζ : ℕ) : ℚ) := by exact_mod_cast h2
    have hZQ : (0 : ℚ) < ((2 ^ ζ : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 ^ ζ)
    refine le_trans h1 ?_
    rw [div_le_div_iff₀ hZQ hmQ]
    have h4 := mul_le_mul_of_nonneg_left h3 hNQ
    linarith
  have hT2 : (4 * (N : ℚ) + 4 * ((2 ^ ζ : ℕ) : ℚ)) / m ≤ 8 * ((N : ℚ) / m) := by
    have h1 : 2 ^ ζ ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) hζℓ) hNlow
    have h2 : ((2 ^ ζ : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast h1
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hmQ.le
    linarith
  have hT3 : ((∑ p ∈ (Icc (2 ^ (ℓ / 2 - 2 * u)) (2 ^ (ℓ / 2 + u))).filter Nat.Prime, N / p : ℕ) : ℚ)
      ≤ 64 * ((N : ℚ) / m) := by
    have hA : 2 ≤ 2 ^ (ℓ / 2 - 2 * u - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (ℓ / 2 - 2 * u - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 2 ^ (ℓ / 2 - 2 * u - 1) < 2 ^ (ℓ / 2 - 2 * u) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (ℓ / 2 + u) ≤ 2 ^ (ℓ / 2 - 2 * u - 1) * 2 ^ (3 * u + 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 := sum_inv_primes_Icc_le chebyshevDyadic hA h1 h2
    rw [Nat.log_pow (by norm_num)] at h3
    have h4 := sum_div_le_mul_sum_inv N
      ((Icc (2 ^ (ℓ / 2 - 2 * u)) (2 ^ (ℓ / 2 + u))).filter Nat.Prime)
    have hden : (0 : ℚ) < ((ℓ / 2 - 2 * u - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < ℓ / 2 - 2 * u - 1)
    have h5 : 2 * ((3 * u + 1 : ℕ) : ℚ) / ((ℓ / 2 - 2 * u - 1 : ℕ) : ℚ) ≤ 64 / (m : ℚ) := by
      rw [div_le_div_iff₀ hden hmQ]
      have h6 : 2 * (3 * u + 1) * m ≤ 64 * (ℓ / 2 - 2 * u - 1) := by
        have h7 : 2 * (3 * u + 1) * m = 6 * (u * m) + 2 * m := by ring
        rw [h7]
        omega
      exact_mod_cast h6
    calc ((∑ p ∈ (Icc (2 ^ (ℓ / 2 - 2 * u)) (2 ^ (ℓ / 2 + u))).filter Nat.Prime, N / p : ℕ) : ℚ)
        ≤ (N : ℚ) * ∑ p ∈ (Icc (2 ^ (ℓ / 2 - 2 * u)) (2 ^ (ℓ / 2 + u))).filter Nat.Prime,
            (1 : ℚ) / p := h4
      _ ≤ (N : ℚ) * (64 / (m : ℚ)) := mul_le_mul_of_nonneg_left (h3.trans h5) hNQ
      _ = 64 * ((N : ℚ) / m) := by ring
  have hT4 : 2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ) * 2 ^ (2 * m ^ 2) * N ≤ (N : ℚ) / m := by
    have h1 : 2 * (w : ℚ) * 2 ^ (2 * m ^ 2) * m ≤ ((ζ - 1 : ℕ) : ℚ) := by exact_mod_cast hw2
    have h2 : 2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ) * 2 ^ (2 * m ^ 2) ≤ 1 / (m : ℚ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hζ1Q hmQ]
      linarith
    calc 2 * (w : ℚ) / ((ζ - 1 : ℕ) : ℚ) * 2 ^ (2 * m ^ 2) * N
        ≤ (1 / (m : ℚ)) * N := mul_le_mul_of_nonneg_right h2 hNQ
      _ = (N : ℚ) / m := by ring
  have hT5 : ((largePrimeBound N (2 * (2 * m ^ 2) * (2 * m * b ^ 2)) (m * b) (2 * m * b ^ 2) : ℕ) : ℚ)
      ≤ 4 * ((N : ℚ) / m) := by
    have hmsq : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    have hR₁2 : 2 ≤ 2 * (2 * m ^ 2) * (2 * m * b ^ 2) := by
      rw [← hx]
      omega
    have h1 := largePrimeBound_le (N := N) hR₁2 hβ hγ
    rw [← hℓ] at h1
    have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb1
    have hLb : (ℓ : ℚ) + 1 = (b : ℚ) := by
      rw [hb]
      push_cast
      ring
    have hRq : ((2 * (2 * m ^ 2) * (2 * m * b ^ 2) : ℕ) : ℚ) = (x : ℚ) := by
      rw [← hx]
    have hγq : ((2 * m * b ^ 2 : ℕ) : ℚ) = 2 * (m : ℚ) * (b : ℚ) ^ 2 := by push_cast; ring
    have hβq : ((m * b : ℕ) : ℚ) = (m : ℚ) * (b : ℚ) := by push_cast; ring
    rw [hRq, hγq, hβq] at h1
    have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx1
    have hx2m : (2 : ℚ) * m ≤ (x : ℚ) := by
      have h2 : 2 * m ≤ x := by omega
      exact_mod_cast h2
    have hx2b : (2 * (ℓ : ℚ) + 2) * m ≤ (x : ℚ) := by
      have h2 : (2 * ℓ + 2) * m ≤ x := by
        calc (2 * ℓ + 2) * m = 2 * b * m := by rw [hb]; ring
          _ ≤ x := h2bm
      exact_mod_cast h2
    have pA : 2 * (N : ℚ) / x ≤ (N : ℚ) / m := by
      rw [div_le_div_iff₀ hxQ hmQ]
      have h2 := mul_le_mul_of_nonneg_left hx2m hNQ
      linarith
    have pB : (N : ℚ) * (2 * (ℓ : ℚ) + 2) / x ≤ (N : ℚ) / m := by
      rw [div_le_div_iff₀ hxQ hmQ]
      have h2 := mul_le_mul_of_nonneg_left hx2b hNQ
      linarith
    have pC : (2 * (N : ℚ) * ((ℓ : ℚ) + 1) / (2 * (m : ℚ) * (b : ℚ) ^ 2) + (N : ℚ) / ((m : ℚ) * b)) *
        ((ℓ : ℚ) + 1) = 2 * ((N : ℚ) / m) := by
      rw [hLb]
      field_simp
      ring
    linarith
  have hT6 : 6 * (C : ℚ) * N * ((Nat.log 2 N : ℚ) + 1) / (K * (Nat.log 2 (2 ^ ζ) : ℚ)) ≤
      12 * C * (m : ℚ) ^ 2 / K * N := by
    rw [Nat.log_pow (by norm_num), ← hℓ]
    have hζQ : (0 : ℚ) < (ζ : ℚ) := by exact_mod_cast (by omega : 0 < ζ)
    have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
    have h1 : (ℓ : ℚ) + 1 ≤ 2 * (m : ℚ) ^ 2 * ζ := by
      have h2 : ℓ + 1 ≤ 2 * m ^ 2 * ζ := by
        have h3 : 2 * m ^ 2 * ζ = 2 * (m ^ 2 * ζ) := by ring
        rw [h3]
        omega
      exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    calc 6 * (C : ℚ) * N * ((ℓ : ℚ) + 1) ≤ 6 * (C : ℚ) * N * (2 * (m : ℚ) ^ 2 * ζ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 12 * C * (m : ℚ) ^ 2 / K * N * (K * ζ) := by
          field_simp
          ring
  have hfinal : (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N =
      80 * ((N : ℚ) / m) + 12 * C * (m : ℚ) ^ 2 / K * N := by ring
  rw [hfinal]
  linarith

/-- **The tail bound.**  For `m ≥ 8` and `K ≥ 1`, and all large `N`, at most
`(80/m + 12·C·m²/K)·N` integers `n ≤ N` have `r² ∣ s(n)` for some prime `r > K`. -/
theorem tail_bound {C : ℕ} (hBT : BrunTitchmarsh C) (m K : ℕ) (hm : 8 ≤ m) (hK : 1 ≤ K) :
    ∃ N₀, ∀ N, N₀ ≤ N →
      ((tailSet K N).card : ℚ) ≤ (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N := by
  obtain ⟨ζd, hζd⟩ := pow_le_two_pow_div (8 * m ^ 7) 16 1 (by norm_num) (by norm_num)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = 2 * 2 ^ (2 * m ^ 2) * m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    positivity
  obtain ⟨ζe, hζe⟩ := pow_le_two_pow_div (128 * m ^ 20) 6 (2 * c₀) (by positivity) (by norm_num)
  refine ⟨2 ^ (m ^ 2 * (ζd + ζe + 2)), fun N hN => ?_⟩
  have hm2pos : 0 < m ^ 2 := by positivity
  have hℓlow : m ^ 2 * (ζd + ζe + 2) ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Nat.log 2 N := ⟨_, rfl⟩
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = ℓ / m ^ 2 := ⟨_, rfl⟩
  rw [← hℓdef] at hℓlow
  have hζ : ζd + ζe + 2 ≤ ζ := by
    rw [hζdef, Nat.le_div_iff_mul_le hm2pos, Nat.mul_comm]
    exact hℓlow
  have hℓup : ℓ + 1 ≤ m ^ 2 * (ζ + 1) := by
    have h := Nat.lt_mul_div_succ ℓ hm2pos
    rw [← hζdef] at h
    omega
  have hd : (8 * m ^ 3 * (ℓ + 1) ^ 2) ^ 8 ≤ 2 ^ ζ := by
    have h1 := hζd ζ (by omega)
    rw [Nat.div_one] at h1
    have h2 : ζ + 1 ≤ 8 * m ^ 7 * (ζ + 1) := Nat.le_mul_of_pos_left (ζ + 1) (by positivity)
    calc (8 * m ^ 3 * (ℓ + 1) ^ 2) ^ 8 ≤ (8 * m ^ 3 * (m ^ 2 * (ζ + 1)) ^ 2) ^ 8 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓup 2)) 8
      _ ≤ ((8 * m ^ 7 * (ζ + 1)) ^ 2) ^ 8 := by
          apply Nat.pow_le_pow_left
          calc 8 * m ^ 3 * (m ^ 2 * (ζ + 1)) ^ 2 = (8 * m ^ 7 * (ζ + 1)) * (ζ + 1) := by ring
            _ ≤ (8 * m ^ 7 * (ζ + 1)) * (8 * m ^ 7 * (ζ + 1)) := Nat.mul_le_mul_left _ h2
            _ = (8 * m ^ 7 * (ζ + 1)) ^ 2 := by ring
      _ = (8 * m ^ 7 * (ζ + 1)) ^ 16 := by rw [← pow_mul]
      _ ≤ 2 ^ ζ := h1
  obtain ⟨w, hwdef⟩ : ∃ w, w = (ζ - 1) / c₀ := ⟨_, rfl⟩
  have hw2 : 2 * w * 2 ^ (2 * m ^ 2) * m ≤ ζ - 1 := by
    have h := Nat.div_mul_le_self (ζ - 1) c₀
    rw [← hwdef, hc₀] at h
    calc 2 * w * 2 ^ (2 * m ^ 2) * m = w * (2 * 2 ^ (2 * m ^ 2) * m) := by ring
      _ ≤ ζ - 1 := h
  have hw1 : 2 * (8 * m ^ 4 * (ℓ + 1) ^ 3) ^ 2 ≤ 2 ^ w := by
    have h1 := hζe ζ (by omega)
    have h2 : ζ / (2 * c₀) ≤ w := by
      rw [hwdef, Nat.le_div_iff_mul_le hc₀pos]
      have h3 := Nat.div_mul_le_self ζ (2 * c₀)
      have h4 : ζ / (2 * c₀) * (2 * c₀) = 2 * (ζ / (2 * c₀) * c₀) := by ring
      rw [h4] at h3
      omega
    have ha : 1 ≤ 128 * m ^ 20 := Nat.mul_pos (by norm_num) (pow_pos hm1 20)
    calc 2 * (8 * m ^ 4 * (ℓ + 1) ^ 3) ^ 2 ≤ 2 * (8 * m ^ 4 * (m ^ 2 * (ζ + 1)) ^ 3) ^ 2 :=
          Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓup 3)) 2)
      _ = 128 * m ^ 20 * (ζ + 1) ^ 6 := by ring
      _ ≤ (128 * m ^ 20) ^ 6 * (ζ + 1) ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
      _ = (128 * m ^ 20 * (ζ + 1)) ^ 6 := (mul_pow _ _ _).symm
      _ ≤ 2 ^ (ζ / (2 * c₀)) := h1
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h2
  have hζ2 : 2 ≤ ζ := by omega
  exact tail_bound_of_large (N := N) (w := w) hBT hm hK
    (by rw [← hℓdef, ← hζdef]; exact hζ2)
    (by rw [← hℓdef, ← hζdef]; exact hd)
    (by rw [← hℓdef]; exact hw1)
    (by rw [← hℓdef, ← hζdef]; exact hw2)

/-- **Theorem 1.3**, assuming the Brun–Titchmarsh inequality: for `K ≥ 2` and all large `N`,
`K · #{n ≤ N : r² ∣ s(n) for some prime r > K}³ ≤ C'·N³`, with `C' = 512 + 8·(80 + 12C)³`. -/
theorem tailEstimate_of_brunTitchmarsh {C : ℕ} (hBT : BrunTitchmarsh C) : TailEstimate := by
  refine ⟨512 + 8 * (80 + 12 * C) ^ 3, fun K hK => ?_⟩
  have hcardN : ∀ N, (tailSet K N).card ≤ N := by
    intro N
    have h1 : tailSet K N ⊆ Icc 1 N := fun n hn => Finset.mem_Icc.2 (mem_tailSet.1 hn).1
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
    exact h2
  by_cases hK512 : K < 512
  · refine ⟨0, fun N _ => ?_⟩
    calc K * (tailSet K N).card ^ 3 ≤ 512 * N ^ 3 :=
          Nat.mul_le_mul hK512.le (Nat.pow_le_pow_left (hcardN N) 3)
      _ ≤ (512 + 8 * (80 + 12 * C) ^ 3) * N ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have hK512' : 512 ≤ K := not_lt.1 hK512
    -- the integer cube root of `K`
    obtain ⟨m, hm8, hm3, hmK⟩ : ∃ m, 8 ≤ m ∧ m ^ 3 ≤ K ∧ K < (m + 1) ^ 3 := by
      refine ⟨Nat.findGreatest (fun m => m ^ 3 ≤ K) K, ?_, ?_, ?_⟩
      · exact Nat.le_findGreatest (P := fun m => m ^ 3 ≤ K) (by omega) (by norm_num; exact hK512')
      · exact Nat.findGreatest_spec (P := fun m => m ^ 3 ≤ K) (Nat.zero_le K) (by simp)
      · by_contra hnot
        have hle : (Nat.findGreatest (fun m => m ^ 3 ≤ K) K + 1) ^ 3 ≤ K := not_lt.1 hnot
        have hle2 : Nat.findGreatest (fun m => m ^ 3 ≤ K) K + 1 ≤ K :=
          le_trans (Nat.le_self_pow (by norm_num) _) hle
        exact Nat.findGreatest_is_greatest (P := fun m => m ^ 3 ≤ K) (Nat.lt_succ_self _) hle2 hle
    obtain ⟨N₀, hN₀⟩ := tail_bound hBT m K hm8 (by omega)
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
    have h2 : (m : ℚ) * ((tailSet K N).card : ℚ) ≤ (80 + 12 * (C : ℚ)) * N := by
      have h3 : (m : ℚ) ^ 3 ≤ (K : ℚ) := by exact_mod_cast hm3
      have h4 : (m : ℚ) * (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) ≤ 80 + 12 * (C : ℚ) := by
        have h5 : (m : ℚ) * (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) =
            80 + 12 * C * ((m : ℚ) ^ 3 / K) := by
          field_simp
        rw [h5]
        have h6 : (m : ℚ) ^ 3 / K ≤ 1 := by
          rw [div_le_one hKQ]
          exact h3
        have h7 : 12 * (C : ℚ) * ((m : ℚ) ^ 3 / K) ≤ 12 * (C : ℚ) :=
          mul_le_of_le_one_right (by positivity) h6
        linarith
      calc (m : ℚ) * ((tailSet K N).card : ℚ)
          ≤ (m : ℚ) * ((80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K) * N) :=
            mul_le_mul_of_nonneg_left h1 hmQ.le
        _ = ((m : ℚ) * (80 / (m : ℚ) + 12 * C * (m : ℚ) ^ 2 / K)) * N := by ring
        _ ≤ (80 + 12 * (C : ℚ)) * N := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg N)
    have h3 : m * (tailSet K N).card ≤ (80 + 12 * C) * N := by exact_mod_cast h2
    have h4 : (m * (tailSet K N).card) ^ 3 ≤ ((80 + 12 * C) * N) ^ 3 := Nat.pow_le_pow_left h3 3
    have h5 : (m + 1) ^ 3 ≤ 8 * m ^ 3 := by
      have h6 : m + 1 ≤ 2 * m := by omega
      calc (m + 1) ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left h6 3
        _ = 8 * m ^ 3 := by ring
    calc K * (tailSet K N).card ^ 3 ≤ (8 * m ^ 3) * (tailSet K N).card ^ 3 :=
          Nat.mul_le_mul_right _ (le_trans hmK.le h5)
      _ = 8 * (m * (tailSet K N).card) ^ 3 := by ring
      _ ≤ 8 * ((80 + 12 * C) * N) ^ 3 := Nat.mul_le_mul_left 8 h4
      _ = 8 * (80 + 12 * C) ^ 3 * N ^ 3 := by ring
      _ ≤ (512 + 8 * (80 + 12 * C) ^ 3) * N ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end PowerfreeAliquot
