/- Reading edition
Combines finite generation and function field hypotheses about curves over a field to
establish a basic example statement, whose precise content depends on predicates defined
elsewhere.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem curve_function_field : CurveFieldPropertiesOfSections := by
  intro hFG hProdAux hCReal hR F _ _ C
  have hF3 : IsFunctionField2 F C.field := ⟨(hProdAux F C).1, hCReal F C⟩
  have hForms : C.forms2 = regularFormsAtAllValuationRings F C.field := by
    obtain ⟨e, he⟩ := (hProdAux F C).2
    have hx : ∀ x : C.X,
        formsOn2 F (localRing2 x : Set C.field) = formsOn2 F ((e x).1 : Set C.field) := by
      intro x
      rw [← (he x).1]
      rfl
    simp only [forms2, regularFormsAtAllValuationRings, hx]
    rw [e.iInf_comp
      (g := fun W : {W : ValuationSubring C.field // Over F W} => formsOn2 F (W.1 : Set C.field))]
    rw [iInf_subtype']
  refine ⟨hF3, hForms, ?_, hR F C⟩
  exact ((hFG F C.field).1 C.genus2).2 ⟨hF3, by rw [genus2, hForms]⟩

end ArithmeticCore.SmoothCurveData
