/- Reading edition
Packages homogeneous equations, logarithmic forms and a group law over an algebraic
closure, then verifies a condition for the enlarged equation family.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

namespace ExtendedEquationsStatement

def setupOfLogForms {F : Type} [Field F] [NumberField F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) (G : ω.importedGroupLaw) (hs : ω.Spanning2) (hc : ω.Closed2) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] : ProductCompatibility where
  k := F
  r := r
  ι := ι
  ρ := ρ
  homogeneous := hρ
  ω := ω
  G := G
  spanning := hs
  closed := hc
  E := E

theorem extended_equations_condition {F : Type} [Field F] [NumberField F] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) (G : ω.importedGroupLaw) (hs : ω.Spanning2) (hc : ω.Closed2) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F) :
    (setupOfLogForms hρ ω G hs hc E).CompatibleChartEquations (Sum.elim ρ σ) ω.c := by
  let S := setupOfLogForms hρ ω G hs hc E
  refine ⟨fun (a i : Fin S.ω.g) => if a = i then (1 : S.E) else 0, fun L _ _ _ _ o x ho hx hSigmaX => ?_⟩
  have hBounds2 : S.ω.InChart2 o x := ⟨ho, hx, fun i => hSigmaX (Sum.inl i)⟩
  refine ⟨hBounds2, fun D => ⟨fun a => ?_, fun i b hb => ?_⟩⟩
  · symm
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans ?_
    · have h : ¬ a = b := fun h => hb h.symm
      simp only [h, if_false, zero_smul]
    · simp only [if_true, one_smul]
      rfl
  · exact importedLogForms.value_eq_sum_chart_derivatives S.homogeneous hBounds2 hb i (D.restrictScalars S.k)

end ExtendedEquationsStatement

open ExtendedEquationsStatement in
theorem extended_equations_result : ExtendedEquationsStatement := by
  intro G hG g F _ _ r ι ι' _ _ ρ hρ ω GroundRelation hs hc σ hσ hcard hRhoDiff hSigmaEq E _ _ _ z P hP hSigmaAction3
  have hσ' : Homogeneous2 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [hρ i, hσ i]
  have hCardCast : Fintype.card (ι ⊕ ι') + r + ω.g ≤ g := by
    rw [Fintype.card_sum]; omega
  have hd : ∀ i, (Sum.elim ρ σ i).totalDegree ≤ g := by
    rintro (i | i)
    exacts [hRhoDiff i, hSigmaEq i]
  have hcd : ∀ a b l, (ω.c a b l).totalDegree ≤ g := fun a b l =>
    ((ω.homogeneous a b l).totalDegree_le).trans (by omega)
  have hon : P.On2 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [P.2.1 i, hSigmaAction3 i]
  rcases hG (setupOfLogForms hρ ω GroundRelation hs hc E) g ω.g (ι ⊕ ι') (Sum.elim ρ σ) ω.c hσ'
      (extended_equations_condition hρ ω GroundRelation hs hc E σ) hCardCast
    hd hcd z P hP hon with ⟨H, hH, hProductAux5⟩ | h
  · exact Or.inl ⟨H, hH, fun b hb i => hProductAux5 b hb (Sum.inr i)⟩
  · refine Or.inr (h.trans (le_of_eq ?_))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, growthValue, add_assoc]
    rfl

end ArithmeticResults.LogCotangent2
