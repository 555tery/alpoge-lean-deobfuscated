/- Reading edition
Constructs a model over each projective variety's function field by choosing a coordinate
outside the ideal and using it as a nonzero denominator.
-/

import P.Vojta.G.GeneralTypeDegeneracyStatements

namespace ArithmeticCore.Hyperbolic2

open ArithmeticCore.V.SchemeSetting2 MvPolynomial

theorem exists_model_of_proj_variety : ModelExists := by
  intro k _ V
  classical
  obtain ⟨b, hb⟩ := V.relevant
  have hNonzero : V.coord2 b ≠ 0 := by
    intro h
    exact hb (Ideal.Quotient.eq_zero_iff_mem.1 ((FaithfulSMul.algebraMap_eq_zero_iff _ _).1 h))
  let y : Fin (V.M + 1) → V.functionField2 := fun i =>
    ⟨V.coord2 i / V.coord2 b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  let x : Fin (V.M + 1 + 1) → V.functionField2 := Fin.cons 1 fun i => if y i = 0 then 1 else y i
  have hy : ∀ i, y i ∈ IntermediateField.adjoin k (Set.range x) := by
    intro i
    by_cases h : y i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  refine ⟨⟨V.M + 1, x, rfl, ?_, ?_⟩⟩
  · intro i
    refine Fin.cases (by simp [x]) (fun i => ?_) i
    by_cases h : y i = 0 <;> simp [x, h]
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, j, _, rfl⟩ := hz
      have h := div_mem (hy i) (hy j)
      convert h using 1
      apply Subtype.ext
      simp only [y, IntermediateField.coe_div]
      rw [div_div_div_cancel_right₀ hNonzero]
    | algebraMap a => exact IntermediateField.algebraMap_mem _ a
    | add a c _ _ ha hc => exact add_mem ha hc
    | inv a _ ha => exact inv_mem ha
    | mul a c _ _ ha hc => exact mul_mem ha hc

end ArithmeticCore.Hyperbolic2
