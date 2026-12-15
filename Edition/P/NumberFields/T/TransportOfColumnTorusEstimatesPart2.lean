/- Reading edition
Transports cancellation and controlled torus approximation through finite renamings, using
preservation of the frame condition under Witt column scaling.
-/

import P.NumberFields.C.CoordinateAndColumnTorusRenamingPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

private theorem isFrame_scaleWittColumn {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (PrimeFieldClosure p)ˣ) {w : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) : IsFrame2 (scaleWittColumn l t w) := by
  let f : (A → PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (A → PrimeFieldClosure p) :=
    { toFun := fun v k => if k = l then (t : PrimeFieldClosure p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have hCoeffEq := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using hCoeffEq
    · simpa [f, hk] using hCoeffEq
  have hCoeffComp : (fun α k => (scaleWittColumn l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, scaleWittColumn, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, scaleWittColumn, hk]
  unfold IsFrame2
  rw [hCoeffComp]
  exact hw.map' f ker

private theorem controlled_approx_rename_tor {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (h :
    finiteRenamingGroup) (N : GradingRep W.M) (D : ℕ)
    (t : (PrimeFieldClosure p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : ControlledApprox (unitAction2 (N.tor p D t) • x) y c) :
    ControlledApprox (unitAction2 ((GradingRep.map (W.hActDim h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : FiniteRankModel.PreservesDim (W.act.hom h) := W.hActDim h
  change ControlledApprox (unitAction2 ((GradingRep.map hk N).tor p D t) • mapFilt hk x) (mapFilt hk y) c
  rw [← GradingRep.map_tor N hk, ← mapFilt_unitAction hk, approx_mapFilt_iff hk]
  exact hxy

theorem column_torus_compatibility_rename : ColumnTorusRenaming := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨hStruct, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : FiniteRankModel.PreservesDim (W.act.hom h) := W.hActDim h
    show (GradingRep.map hk N).CancelsOnSteps (ζ (fun α => rename2 h (Z α)) a)
    rw [← hζ a]
    exact FiniteRankModel.mapFiltration_cancelsOnSteps_iff _ (hk Unit) N.of_equiv2 (hStruct a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have hTransfer := controlled_approx_rename_tor W h N D (inverseFrobeniusUnit D t) hD
    rw [hξ w a hw, hξ (scaleWittColumn l t w) a (isFrame_scaleWittColumn l t hw)] at hTransfer
    exact hTransfer

end ArithmeticCore.NumberFields.AuxiliaryEstimates
