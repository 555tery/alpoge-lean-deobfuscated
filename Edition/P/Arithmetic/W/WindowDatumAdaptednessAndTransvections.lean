/- Reading edition
Establishes adaptedness of the discriminant second factor for qualifying parameters,
proves the zero transvection identity, and derives an auxiliary statement from coordinate
laws.
-/

import P.Arithmetic.W.WindowWeightEstimateDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.Datum3
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E
    ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem discriminant_second_factor_adapted : AdaptedOfWithinBounds := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [intPairToRat] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = intMatrixCast ℚ (ClassWordReduction.branchSpace (N v)) := by rw [F.E.cast v, F.mappedLift v]
  have hl := ClassWordReduction.node_linear_form_eq_sub_mul F.E.toData2 hg s.1 s.2
  change F.E.toData2.ratio_scalar_descends v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem adaptedness_of_laws : FiberAdaptednessFromLaws := fun _ _ _ => discriminant_second_factor_adapted

theorem transvection_one_zero {σ : Type} [DecidableEq σ] (Z : σ → IntegerObservable) (α γ : σ) : transvectionElem Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [transvectionElem]
  · simp [transvectionElem, Function.update_of_ne h]

theorem auxiliary_estimate_of_coordinate_laws (hV : wittCoordinateLaws) : DatumOfGeodesicProfile := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hMono,
      hCore3, hExistsE⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (transvectionElem Z α γ 1 (N v))
      (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := hCore3 Z z π hC α γ hαγ (N v)
    have hAbsLe : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have hExpPos := Real.exp_pos (z γ - z α)
    have h2 := hMono _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right hAbsLe hExpPos.le])
    obtain ⟨g, hg⟩ := hExistsE Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose hStepAux5 hg0 using key
  let g : Fin k → finiteRenamingGroup := fun v => if N v = 0 then 1 else hStepAux5 v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : ArithmeticModel.IntegralSupportData A k :=
    { g := fun v => intMatrixCast ℚ (ClassWordReduction.branchSpace (N v))
      det := fun v => by simp [intMatrixCast, Matrix.det_fin_two]
      pairwise_first_rows_independent := fun v w hvw e => hvw (hinj (by
        simp [intMatrixCast] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => FiltrationApproximation.isIntegerStep_modularAction (A := A.toEquivariantModel) hint (g v)
      mappedLift := fun v => ClassWordReduction.branchSpace (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.modularAction (g v)
      H := H
      bound := fun v => by
        unfold matrixHeight
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [ClassWordReduction.branchSpace, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
      hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [prob]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, transvection_one_zero]
    change prob (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [prob] using h0
  · have e : g v = hStepAux5 v := if_neg h
    rw [e]
    exact hg0 v

theorem auxiliary_estimate_of_laws : GeodesicDatumFromLaws := fun hV _ _ => auxiliary_estimate_of_coordinate_laws hV

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.Datum3
