/- Reading edition
Proves that two punctured points of radius below 1/50 where monic pole series of orders k
and k+1 with unit bounded coefficients take equal values must coincide, via Lipschitz
bounds on power series.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton

open Metric
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Approximation3

private lemma norm_pow_sub_pow_le {s s' : ℂ} (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50)
    (j : ℕ) : ‖s ^ j - s' ^ j‖ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsj : ‖s' ^ j‖ ≤ (1 / 50 : ℝ) ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs' j
    have hsplit : s ^ (j + 1) - s' ^ (j + 1) = (s ^ j - s' ^ j) * s + s' ^ j * (s - s') := by ring
    calc ‖s ^ (j + 1) - s' ^ (j + 1)‖
        ≤ ‖s ^ j - s' ^ j‖ * ‖s‖ + ‖s' ^ j‖ * ‖s - s'‖ := by
          rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ * (1 / 50) + (1 / 50 : ℝ) ^ j * ‖s - s'‖ := by
          gcongr
      _ = 50 * (((j + 1 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ (j + 1)) * ‖s - s'‖ := by
          push_cast; ring

private lemma norm_hasSum_sub_le_two_mul {p : ℕ → ℂ} (hp : ∀ j, ‖p j‖ ≤ 1) {s s' A A' : ℂ}
    (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50) (hA : HasSum (fun j => p j * s ^ j) A)
    (hA' : HasSum (fun j => p j * s' ^ j) A') : ‖A - A'‖ ≤ 2 * ‖s - s'‖ := by
  have hGeom : HasSum (fun j : ℕ => 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j))
      (50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 50)
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)).mul_left (50 * ‖s - s'‖)
  have hle := (hA.sub hA').norm_le_of_bounded hGeom fun j => by
    rw [← mul_sub, norm_mul]
    calc ‖p j‖ * ‖s ^ j - s' ^ j‖ ≤ 1 * (50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖) :=
          mul_le_mul (hp j) (norm_pow_sub_pow_le hs hs' j) (norm_nonneg _) zero_le_one
      _ = 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j) := by ring
  have hVal2 : 50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2) = 2500 / 2401 * ‖s - s'‖ := by
    ring
  have := norm_nonneg (s - s')
  linarith

private lemma hasSum_shift_by_pole_order {y : ℂ⸨X⸩} {k : ℕ} {t a : ℂ} (ht : t ≠ 0)
    (hy : ∀ n < -(k : ℤ), y.coeff n = 0) (h : HasSum (fun n : ℤ => y.coeff n * t ^ n) a) :
    HasSum (fun j : ℕ => y.coeff ((j : ℤ) - k) * t ^ j) (a * t ^ k) := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - k) := fun i j hij => by
    simpa using hij
  have hNormLe49 : ∀ n ∉ Set.range (fun j : ℕ => (j : ℤ) - k), y.coeff n * t ^ n = 0 := by
    intro n hn
    have hlt : n < -(k : ℤ) := by
      by_contra hControl4
      exact hn ⟨(n + k).toNat, by simp only; omega⟩
    simp [hy n hlt]
  have h' := ((hinj.hasSum_iff hNormLe49).mpr h).mul_right (t ^ k)
  convert h' using 2 with j
  simp only [Function.comp_apply]
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht)]

private lemma hasSum_at_zero (p : ℕ → ℂ) : HasSum (fun j => p j * (0 : ℂ) ^ j) (p 0) := by
  convert hasSum_single (f := fun j => p j * (0 : ℂ) ^ j) 0 (fun j hj => by simp [hj]) using 1
  simp

theorem plane_model_injective_near_zero : PlaneModelInjectiveNearZero := by
  intro k y z s s' a b hy hz hyAux8 hzMem3 hst
  obtain ⟨⟨hBallSubset2, hs0⟩, hya, hzb⟩ := hst s (by simp)
  obtain ⟨⟨hsMem5, hsNonzero⟩, hValueEq9, hzProp⟩ := hst s' (by simp)
  rw [mem_ball_zero_iff] at hBallSubset2 hsMem5
  have hs : ‖s‖ ≤ 1 / 50 := hBallSubset2.le
  have hs' : ‖s'‖ ≤ 1 / 50 := hsMem5.le
  have hsPos : s ≠ 0 := hs0
  have hsPrimeNeZero : s' ≠ 0 := hsNonzero
  set P : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - k) with hP
  set Q : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - (k + 1 : ℕ)) with hQ
  have hPb : ∀ j, ‖P j‖ ≤ 1 := fun j => hyAux8 _
  have hQb : ∀ j, ‖Q j‖ ≤ 1 := fun j => hzMem3 _
  have hP0 : P 0 = 1 := by simpa [hP] using hy.1
  have hQNonneg : Q 0 = 1 := by simpa [hQ] using hz.1
  have hYAux6 := hasSum_shift_by_pole_order hsPos hy.2 hya
  have hySize := hasSum_shift_by_pole_order hsPrimeNeZero hy.2 hValueEq9
  have hSizeBound19 := hasSum_shift_by_pole_order hsPos hz.2 hzb
  have hzSize := hasSum_shift_by_pole_order hsPrimeNeZero hz.2 hzProp
  have hZero : ‖(0 : ℂ)‖ ≤ 1 / 50 := by norm_num
  have controlled_approx_of_same_point : ∀ {p : ℕ → ℂ} {u A : ℂ}, (∀ j, ‖p j‖ ≤ 1) → p 0 = 1 → ‖u‖ ≤ 1 / 50 →
      HasSum (fun j => p j * u ^ j) A → 24 / 25 ≤ ‖A‖ ∧ ‖A‖ ≤ 26 / 25 := by
    intro p u A hpb hp0 hu hA
    have h := norm_hasSum_sub_le_two_mul hpb hu hZero hA (hasSum_at_zero p)
    rw [hp0, sub_zero] at h
    have h1 := norm_sub_norm_le A 1
    have h2 := norm_sub_norm_le 1 A
    rw [norm_sub_rev 1 A, norm_one] at h2
    rw [norm_one] at h1
    constructor <;> linarith
  obtain ⟨hLoBound, -⟩ := controlled_approx_of_same_point hPb hP0 hs hYAux6
  obtain ⟨-, hPApprox⟩ := controlled_approx_of_same_point hPb hP0 hs' hySize
  obtain ⟨hQControl, hQApprox⟩ := controlled_approx_of_same_point hQb hQNonneg hs' hzSize
  have hYBound6 := norm_hasSum_sub_le_two_mul hPb hs hs' hYAux6 hySize
  have hDisjAux := norm_hasSum_sub_le_two_mul hQb hs hs' hSizeBound19 hzSize
  have key : (s - s') * (a * s ^ k) * (b * s' ^ (k + 1)) =
      -(s' * ((a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
        a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1)))) := by
    ring
  have hnorm : ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ = ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) *
      (b * s' ^ (k + 1)) - a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ := by
    rw [← norm_mul (s - s'), ← norm_mul ((s - s') * (a * s ^ k)), key, norm_neg, norm_mul s']
  have hInd2 : ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
      a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ ≤
      1 / 50 * (2 * ‖s - s'‖ * (26 / 25) + 26 / 25 * (2 * ‖s - s'‖)) := by
    refine mul_le_mul hs' ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
    rw [norm_mul (a * s ^ k - a * s' ^ k), norm_mul (a * s' ^ k)]
    gcongr
  have hlo : ‖s - s'‖ * (24 / 25) * (24 / 25) ≤ ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ := by
    gcongr
  have he := norm_nonneg (s - s')
  have hNormLe49 : ‖s - s'‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hNormLe49)

end ArithmeticCore.MilnorWood2.Approximation3
