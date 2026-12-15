/- Reading edition
Combines logarithmic size estimates with entry bounds for integral matrices expanded in a
controlled pair basis to obtain a degree theory bound.
-/

import P.NumberFields.N.NormalizedPairRestrictionDegreeTheoryPart2
import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
import P.Auxiliary.I.IntegerMatrixVolumeAndSparsityBounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace TensorPowerLemmas

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F} {e : Basis (DoubleIntegralBasisIndex F) ℤ (𝓞 F × 𝓞 F)}

private theorem size_log_cost_mul_twice_le (m n : ℕ) (hn : 0 < n) :
    sizeLogCost (m * (2 * n)) ≤ 2 * n * (sizeLogCost m + m * (1 + Real.log n)) := by
  unfold sizeLogCost
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hLogBound28 : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [hLogBound28]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]

private theorem pair_expansion_nat_abs_le (he : isHouseBoundedBasis e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, logHouse (t k i) ≤ c) (k : κ × DoubleIntegralBasisIndex F) (i : ι × DoubleIntegralBasisIndex F) :
    (pairExpansion2 e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (logHouse (t k.1 i.1)) := by
    rw [logHouse, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (abs_pair_expansion_entry_le e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((pairExpansion2 e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'

private theorem log_ceil_exp_le_add_log_two {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]

theorem scalar_restriction_degree_bound (d : DegreeTheory A) (scale2 : IntegralBasisChange2 (ω := ω) B) (he : isHouseBoundedBasis e) :
    satisfiesDegreeBound (pairRestrictionDegreeTheory scale2.toArithmeticRestrictionOfScalars e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set fieldData := scale2.toArithmeticRestrictionOfScalars
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := doubledEmbed fieldData e S
  have hY : A.Generated Y := doubledEmbed_generated fieldData e hS
  have hsum := d.summable (pairExpansion2 e t) Y hY
  have hidx : ∀ ℓ, A.localMapDefect ℓ (pairExpansion2 e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.opDefect ℓ t S) := fun ℓ => by
    rw [local_defect_pair_expansion, degree_mul_defect_eq_local_defect scale2]
  have hfin : ∀ ℓ, B.opDefect ℓ t S ≠ ∞ := fun ℓ htop => ArithmeticModel.extendedLocalDefect_ne_top ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have hScaledRealEq : ∀ ℓ, A.localDefect ℓ (pairExpansion2 e t) Y = 2 * finrank ℚ F * (B.opDefect ℓ t S).toReal := fun ℓ => by
    rw [ArithmeticModel.localDefect_eq_toReal, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (pairExpansion2 e t) Y ≤ A.tau2 (pairExpansion2 e t) Y :=
    (ArithmeticModel.summable_log_mul_localDefect hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (pairExpansion2 e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.opDefect ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hScaledRealEq]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := MatrixAndDegreeTheory.volume_le_image_dim_log_add_cost d hY hq (pair_expansion_nat_abs_le he t ht)
  rw [DegreeTheory.volume3, ← doubledEmbed_inf_kernel fieldData e t S, ← doubledEmbed_map_integral fieldData e t S, dim_doubledEmbed] at hvol
  have hLogBound28 := log_ceil_exp_le_add_log_two hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have hLogCeilExpLe : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + degreeErrorConstant2 F := by
    unfold degreeErrorConstant2
    linarith
  have hlg := FiniteRankModel.dim_nonneg (S.map (toFieldMatrix t) : B.M.Sub κ)
  have hScaledLogLe := mul_le_mul_of_nonneg_left hLogCeilExpLe (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × DoubleIntegralBasisIndex F) + Fintype.card (κ × DoubleIntegralBasisIndex F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have hCardFinrankBound := size_log_cost_mul_twice_le (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at hCardFinrankBound
  push_cast at hCardFinrankBound
  simp only [pair_restriction_degree_eq]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.opDefect ℓ t S).toReal
  set R := FiniteRankModel.size2 (S.map (toFieldMatrix t) : B.M.Sub κ) * (c + degreeErrorConstant2 F) +
      2 * (sizeLogCost (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (doubledEmbed fieldData e (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) ⊥)) / (2 * D) -
      d.deg (doubledEmbed fieldData e (S.map (toFieldMatrix t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (doubledEmbed fieldData e (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) ⊥)) / (2 * D) -
        d.deg (doubledEmbed fieldData e (S.map (toFieldMatrix t))) / (2 * D) + σ) = d.deg Y -
        d.deg (doubledEmbed fieldData e (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) ⊥)) -
        d.deg (doubledEmbed fieldData e (S.map (toFieldMatrix t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have hScaledRExpansion : 2 * D * R = 2 * D * FiniteRankModel.size2 (S.map (toFieldMatrix t) : B.M.Sub κ) * (c + degreeErrorConstant2 F) +
        2 * (2 * D * (sizeLogCost (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [hScaledRExpansion]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end TensorPowerLemmas

end ArithmeticCore.NumberFields
