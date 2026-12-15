/- Reading edition
Given the curve comparison results, identifies the genus condition defined by divisor
dimensions with the existence of a smooth model of genus at least two for an irreducible
plane equation.
-/

import P.Curves.S.ShafarevichReductionToGeometricData
import P.Arithmetic.E.ExplicitPlaneCurveHeightStatement

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 PlaneModel2 MvPolynomial IntermediateField

def PlaneGenusModelEquivalence : Prop := ∀ G : MvPolynomial (Fin 2) AlgNumbers, IrreducibleWithGenusAtLeastTwo G ↔ Irreducible G ∧
  ∃ (C : SmoothCurveData AlgNumbers) (x y : C.field), Transcendental AlgNumbers x ∧ AlgNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus2

theorem plane_model_genus_iff {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (g : ℕ) : PlaneModel2.Genus2 Ω g ↔ coordinateData.V.Genus2 AlgNumbers Ω g :=
  exists_congr fun _ => forall₂_congr fun D _ => by
    rw [show Submodule.span AlgNumbers {f : Ω | ∀ v : FunctionFieldPlace Ω, v.1 f ≤ WithZero.exp (D v)} = coordinateData.V.combinedStageValue (k := AlgNumbers) D from
      (coordinateData.V.combinedStageValue (k := AlgNumbers) D).span_eq]
    rfl

theorem function_field_of_plane_equation {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] {G : MvPolynomial (Fin 2) AlgNumbers} {x y : Ω} (ne : G ≠ 0)
    (tr : Transcendental AlgNumbers x) (top : AlgNumbers⟮x, y⟯ = ⊤) (zero : aeval ![x, y] G = 0) : IsOneVariableFunctionField AlgNumbers Ω := by
  have alg : IsAlgebraic AlgNumbers⟮x⟯ y := by
    by_contra h
    have one : AlgebraicIndependent AlgNumbers ![x] := algebraicIndependent_iff_transcendental.2 tr
    have h' : Transcendental (Algebra.adjoin AlgNumbers (Set.range ![x])) y := by
      rw [← transcendental_adjoin_iff, Matrix.range_cons_empty]
      exact h
    have two := (one.option_iff_transcendental y).2 h'
    have three : AlgebraicIndependent AlgNumbers ![x, y] := by
      convert two.comp ![some 0, none] (by decide) using 1
      ext i
      fin_cases i <;> rfl
    exact ne (algebraicIndependent_iff.1 three G zero)
  have := adjoin.finiteDimensional alg.isIntegral
  have e : AlgNumbers⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective AlgNumbers (by rw [adjoin_simple_adjoin_simple, top]; rfl)
  exact ⟨x, tr, ((equivOfEq e).trans topEquiv).toLinearEquiv.finiteDimensional⟩

theorem plane_genus_of_curve_comparison (T : ExplicitBoundsAndTwoVarietyInputs) : PlaneGenusModelEquivalence := fun G => and_congr_right fun exists_torsion_mul_eval_ne_zero => by
  constructor
  · rintro ⟨Ω, _, _, x, y, g, tr, top, zero, two, gen⟩
    have fn : IsFunctionField2 AlgNumbers Ω := ⟨function_field_of_plane_equation exists_torsion_mul_eval_ne_zero.ne_zero tr top zero, fun a ha =>
      minpoly.mem_range_of_degree_eq_one AlgNumbers a
        (IsAlgClosed.degree_eq_one_of_irreducible AlgNumbers (minpoly.irreducible ha.isIntegral))⟩
    obtain ⟨C, ⟨e⟩⟩ := T.reduction_input AlgNumbers Ω fn
    have h := (T.transport AlgNumbers _ _ e.symm _).1 (T.curveFieldComparison AlgNumbers C).2.2.1
    have := function_field_of_has_genus h
    refine ⟨C, e.symm x, e.symm y, fun a => tr (by simpa using a.algHom (e : _ →ₐ[AlgNumbers] Ω)), ?_, e.injective ?_,
      two.trans (((plane_model_genus_iff g).1 gen).eq.trans (genus_eq_of_has_genus T.standard h)).le⟩
    · have := congrArg (IntermediateField.map (e.symm : Ω →ₐ[AlgNumbers] C.field)) top
      rw [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] at this
      exact this.trans (AlgHom.fieldRange_eq_top.2 e.symm.surjective)
    · have : (e : _ →ₐ[AlgNumbers] Ω).comp (aeval ![e.symm x, e.symm y]) = aeval ![x, y] := by
        ext i
        fin_cases i <;> simp
      exact ((AlgHom.congr_fun this G).trans zero).trans (map_zero e).symm
  · rintro ⟨C, x, y, tr, top, zero, two⟩
    have h := (T.curveFieldComparison AlgNumbers C).2.2.1
    have := function_field_of_has_genus h
    exact ⟨_, _, _, x, y, _, tr, top, zero, two, (plane_model_genus_iff _).2 (genus_eq_of_has_genus T.standard h ▸ coordinateData.V.genus_spec)⟩

end ArithmeticCore.SmoothCurveData
