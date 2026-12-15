/- Reading edition
Proves c·R·log(2R) ≤ 2c·R² for R ≥ 1 and uses lattice and quartic height constant inputs
to establish the tower height reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.E (IsAdapted renameFamily2)

namespace NegLocalValueFunctionalBoundsOfGrowth

theorem mul_log_two_mul_le_two_mul_sq {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hLogTwoRLe : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left hLogTwoRLe hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end NegLocalValueFunctionalBoundsOfGrowth

theorem tower_height_reduction : valueBoundConsequence := by
  intro lattice hOther A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.bracket2 q).volume3 (R.point2 q m) = 0 := ((A.bracket2 q).center_properties _ 0).2.1
  have hTwist := K.S.additionLawsExistIff.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := hTwist.box q (R.point2 q m) y z K.S.depth5 hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := NegLocalValueFunctionalBoundsOfGrowth.mul_log_two_mul_le_two_mul_sq K.S.additionLawsExistIff.nonneg K.S.one_le
    have hSizeLogCost := hK.sizeLogCost
    simp only [IntervalDimensionModel.sizeLogCost] at hSizeLogCost
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hgSpec⟩ := hg
    have hRenameFix : renameFamily2 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => PrimeCoordinates.Renaming.rename_eq_of_disjoint hgSpec hdisj.symm (R.hBasis16 x.1 x.2)
    have hRenameRel : IsAdapted (renameFamily2 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [hRenameFix]
      have h0 : IsAdapted (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [IsAdapted, PrimeCoordinates.prob]
      exact h0.trans hK.piBound2.1.le
    have hd := hfix g hRenameRel
    have e1 := (hTwist.inv q g (g⁻¹ • R.point2 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (hTwist.distBound2 q (g⁻¹ • R.point2 q m) (R.point2 q m) ((A.height_smul_origin_fixed q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.point2 q m) (R.point2 q m) = dist (g • R.point2 q m) (R.point2 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hLogQNonneg : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ norm2 y.center2 := dist_nonneg
    have hKValNonneg : 0 ≤ K.invLogPow 60 := (hK.errorBound_pos 60).le
    have hThreeMLogQLeJ : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.hundred_mul_pow_le_pow (i := 0) (j := 13) (by norm_num)
      have hL := hK.Q_pow_thirteen_mul_L
      have hLp := hK.L_pos
      have hThreeKLLe : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.xs2.1]
    have hLogQDistLe : Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * dist (g⁻¹ • R.point2 q m) (R.point2 q m)) ≤
        K.invLogPow 60 * K.J * norm2 y.center2 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * dist (g • R.point2 q m) (R.point2 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * (m * (3 * K.invLogPow 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hLogQNonneg
        _ = K.invLogPow 60 * norm2 y.center2 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.invLogPow 60 * norm2 y.center2 * K.J := mul_le_mul_of_nonneg_left hThreeMLogQLeJ (mul_nonneg hKValNonneg hn)
        _ = K.invLogPow 60 * K.J * norm2 y.center2 := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := hOther K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.D_nonneg hy.1
    simp only [LocalExpansionData.localFiltrationValue]
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
