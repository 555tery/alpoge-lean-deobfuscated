/- Reading edition
Combines a box defect bound with a quadratic balancing inequality and grid discretization
to prove the disjoint block degree bound, with explicit constant 18·96 + 33.
-/

import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.M.MidpointSplittingBlockDegree
import P.Auxiliary.P.PrimeClassSizesAndHeightBounds
import P.Abc.A.AbcComponentConstants
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.Abc.ExplicitConstants
open AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace MidpointSplitting
open AuxiliaryTheory.MidpointSplitting
private theorem midpoint_error_le {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hGammaLe10 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
             (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hBetaPos : 0 < β := one_pos.trans_le hβ
  have hLamPos2 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have hBatLe : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have hBetaSqLe : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem log_ceil_sq_le_four_mul_log {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem inverse_nat_step_of_integer_step {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F}
    {R N : ℕ} (hN : 0 < N)
    (h : LocalModels.IsIntegerStep y R) : GridBounded y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (grid_bounded_one_iff_integer_step.2 h).2⟩
  have hNPos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hCeilEq : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ hNPos, ← Int.cast_natCast, ← Int.cast_mul,
        Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ hNPos]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, hCeilEq]

variable {A : ArithmeticModel} (d : DegreeTheory A) (ν : A.LocalPointData) {B : ℕ} (c : Nat.Primes → Fin B)
    {a : ℝ} {y : A.M.F}

private theorem neg_adjusted_degree_le_of_integer_step [NeZero B] {I : Fin B → Finset CoordSlot}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.BoxDefectLowerBound C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3)
        (hBLe4 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y R) :
    -d.adjustedD ν y ≤ 3 * β * a * norm2 y.center2 + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have hBOne : (1 : ℝ) ≤ B := hβ.trans hBLe4
  have hLogBound := log_ceil_sq_le_four_mul_log hR hBOne ha
  have cellsFromWires : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have hLeCeil : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have hyPos := normOf_nonneg y.center2
  set ϱ := norm2 y.center2 + a⁻¹ with hGammaLe10
  have hAMulRho : a * ϱ = a * norm2 y.center2 + 1 := by rw [hGammaLe10]; field_simp
  have hRhoPos : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hLamPos2 : 0 < Λ := by positivity
  have hLamNInvLe : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hRhoPos]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hAMulRho]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := finite_bddAbove d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hLamPos2 (by positivity)
                           (by rw [range]; exact (inv_le_one_of_one_le₀ hOneLeN).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBound (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hLamNInvLe (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left cellsFromWires (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨compatibility_of_successive_data, by rw [range]; exact inverse_nat_step_of_integer_step hN hy⟩
  have total := midpoint_error_le hβ hB (by positivity) hRhoPos (by positivity) hΛ ht
  have penalty : Λ / 2 * norm2 y.center2 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have hBetaLe : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * norm2 y.center2 + 1) := by rw [hAMulRho]
  linarith

private theorem neg_adjusted_degree_le_of_small [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y R) : -d.adjustedD ν y ≤ B * R := by
  have a0 : 0 ≤ a := (size_nonneg ν c 0).trans (size_le 0)
  have le := neg_height_restrict_le d ν c size_le .univ compatibility_of_successive_data
  have range := norm_truncation_le2 (mass_eq_one A) R.cast_nonneg (grid_bounded_one_iff_integer_step.2 hy)
  rw [restrict_univ2] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset CoordSlot}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.BoxDefectLowerBound C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R :
        ℕ} (compatibility_of_successive_data : A.isFiniteBasic y)
    (hy : LocalModels.IsIntegerStep y R) : -d.adjustedD ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm2 y.center2 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (size_nonneg ν c 0).trans (size_le 0)
  have hBOne : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hBOne (by norm_num)
  have hBLe4 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hBOne (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hBLeRpow : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hBOne (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have cellsFromWires : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have hyPos := normOf_nonneg y.center2
  have hTwoLeC : 2 ≤ C := by linarith
  rw [two] at hBLeRpow ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.adjustedD ν y ≤ B * R := neg_adjusted_degree_le_of_small d ν c size_le small compatibility_of_successive_data hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (neg_adjusted_degree_le_of_integer_step d ν c hI fixed size_le hC₀ C0 hβ four hBLe4 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) compatibility_of_successive_data hy).trans ?_
    gcongr
    norm_num
end MidpointSplitting

namespace DegreeTheory
open AuxiliaryTheory.DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem _root_.ArithBounds.Abc.ExplicitConstants.disjoint_block_of_box {C₀ C : ℝ} (box : d.BoxDefectLowerBound
    C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.DisjointBlockDegreeBound C := by
  intro B I g ν c a hI fixed size_le y R compatibility_of_successive_data hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← MidpointSplitting.height_move_modular_action d ν g⁻¹ compatibility_of_successive_data,
      ← MidpointSplitting.norm_truncation_modular_action g⁻¹ y]
  refine MidpointSplitting.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (MidpointSplitting.size_move ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (compatibility_of_successive_data.modularAction g⁻¹) (grid_bounded_one_iff_integer_step.1
        (MidpointSplitting.bounds_modular_action g⁻¹ (grid_bounded_one_iff_integer_step.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.ArithBounds.Abc.ExplicitConstants.disjoint_block_bound_holds {C : ℝ} (hC : 18 * 96 + 33
    ≤ C) :
    d.DisjointBlockDegreeBound C :=
  ArithBounds.Abc.ExplicitConstants.disjoint_block_of_box d (box :=
      ArithBounds.Abc.ExplicitConstants.box_defect_bound_holds d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC

end DegreeTheory
end ArithBounds.Abc.ExplicitConstants
