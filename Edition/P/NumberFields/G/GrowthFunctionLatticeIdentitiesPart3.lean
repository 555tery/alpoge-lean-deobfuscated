/- Reading edition
Proves that canonical lifts of generated submodules are growth functions, establishes
closure under joins and meets, and derives the weighted index identity with a join defect
correction.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3
import P.Auxiliary.R.RelativeMeasureModularity

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace GrowthFunctionLatticeLaws
variable {A : LocalExpansionData}

theorem lift_inf2 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.placeImage ℓ (S ⊓ S') = A.B.placeImage ℓ S ⊓ A.B.placeImage ℓ S' := by
  have h1 : intMatrixCast A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, SubmoduleModel.Sub.comap_one] using A.B.frobeniusLift_comap ℓ 1 S S'

theorem addition_defect_eq_join_rel (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localMapDefect ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.blockSum S') =
      (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (S ⊔ S')) (A.B.placeImage ℓ S ⊔ A.B.placeImage ℓ S') := by
  have : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [intMatrixCast]
  rw [ArithmeticModel2.localMapDefect, this, A.B.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols,
      SubmoduleModel.Sub.map_blockSum_fromCols]
  simp only [SubmoduleModel.Sub.map_one2]

theorem log_summable_frobenius_sup_rel {S S' : A.M.Sub Unit} (h : A.Generated S) (h' : A.Generated S') :
    LogSummable fun ℓ => (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (S ⊔ S')) (A.B.placeImage ℓ S ⊔ A.B.placeImage ℓ S') := by
  simp only [← addition_defect_eq_join_rel]
  exact A.dg.summable _ _ (SubmoduleModel.Generated.blockSum h h')

theorem canonical_lift_index_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (canonicalLift S).index ℓ = 0 :=
  (A.bracket2 ℓ).T.rel_eq_zero_of_le le_rfl

theorem canonicalLift_isGrowthFunction {S : A.M.Sub Unit} (h : A.Generated S) : (canonicalLift S).Good :=
  ⟨h, fun _ => le_rfl, LogSummable.topPath.mono fun ℓ => (canonical_lift_index_eq_zero S ℓ).le⟩

variable {a b : LocalLiftPair A}

theorem index_sup_add_index_inf (ha : a.Good) (hb : b.Good) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (a.1 ⊔ b.1)) (A.B.placeImage ℓ a.1 ⊔ A.B.placeImage ℓ b.1) := by
  have hle : A.B.placeImage ℓ a.1 ⊔ A.B.placeImage ℓ b.1 ≤ A.B.placeImage ℓ (a.1 ⊔ b.1) := (A.B.placeImage ℓ).mono.le_map_sup _ _
  simp only [LocalLiftPair.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [lift_inf2, (A.bracket2 ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.bracket2 ℓ).T.rel_add_rel_eq_rel_sup_add_rel_inf (ha.le ℓ) (hb.le ℓ), add_comm]

theorem Good.sup2 (ha : a.Good) (hb : b.Good) : (a ⊔ b).Good where
  word := SubmoduleModel.Generated.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.placeImage ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (log_summable_frobenius_sup_rel ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (index_sup_add_index_inf ha hb ℓ).le

theorem Good.inf2 (ha : a.Good) (hb : b.Good) : (a ⊓ b).Good where
  word := SubmoduleModel.Generated.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (lift_inf2 ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (log_summable_frobenius_sup_rel ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (index_sup_add_index_inf ha hb ℓ).le

theorem weighted_index_sup_add_inf (ha : a.Good) (hb : b.Good) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.localJoinDefect ℓ a.1 b.1 := by
  have hs := log_summable_frobenius_sup_rel ha.word hb.word
  have hsup := Good.sup2 ha hb
  have hinf := Good.inf2 ha hb
  rw [← (hsup.fin.summable_weight_mul_toReal hw).tsum_add (hinf.fin.summable_weight_mul_toReal hw),
    ← (ha.fin.summable_weight_mul_toReal hw).tsum_add (hb.fin.summable_weight_mul_toReal hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summable_weight_mul_toReal hw).add (hb.fin.summable_weight_mul_toReal hw)).tsum_add (hs.summable_weight_mul_toReal hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.apply_ne_top ℓ) (hinf.fin.apply_ne_top ℓ),
    index_sup_add_index_inf ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).apply_ne_top ℓ) (hs.apply_ne_top ℓ),
    ENNReal.toReal_add (ha.fin.apply_ne_top ℓ) (hb.fin.apply_ne_top ℓ), mul_add, mul_add]
  rfl

end GrowthFunctionLatticeLaws

open GrowthFunctionLatticeLaws in
theorem growth_function_lattice_laws : GrowthFunctionLatticeLaws := fun _ =>
  ⟨fun _ h => canonicalLift_isGrowthFunction h, fun _ _ ha hb =>
    ⟨Good.sup2 ha hb, Good.inf2 ha hb, fun _ _ hw => weighted_index_sup_add_inf ha hb hw⟩⟩

end ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
