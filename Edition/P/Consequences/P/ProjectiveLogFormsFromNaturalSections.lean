/- Reading edition
Derives a projective model with logarithmic forms for a torus extension from natural
sections on every base chart and the infinitesimal form existence hypothesis.
-/

module
public import P.Consequences.T.TorusSectionTransitionPolynomials
public import P.Consequences.P.ProjectiveLogFormsFromSectionData

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem TorusExtension.projective_model_of_natural_sections (hF : InfinitesimalFormExistence) (hρ : Homogeneous2 ρ) {T : ProjectiveGroupFunctor ρ}
    (hT : ∀ j, T.degreeBound30 j) {t : ℕ} (X : TorusExtension T t) (hX : X.HasNaturalChartSections) : X.HasProjectiveLogFormModel := by
  obtain ⟨D⟩ := TorusExtension.exists_transition_data_of_sections hT hX
  exact D.projective_model_of_section_data hF hρ hT

end ArithmeticResults.LogCotangent2
