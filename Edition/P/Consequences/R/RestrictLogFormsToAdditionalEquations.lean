/- Reading edition
Restricts logarithmic forms by adjoining homogeneous equations and preserves spanning,
closedness and size bounds under the corresponding hypotheses.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.SpecialisationClosureToGroupBound
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem homogeneous_sum_elim {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (hσ : Homogeneous2 σ) :
    Homogeneous2 (Sum.elim ρ σ) := by
  rintro (i | i)
  exacts [hρ i, hσ i]

def restrict2 (ω : importedLogForms ρ) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : importedLogForms (Sum.elim ρ σ) where
  M := ω.M
  g := ω.g
  c := ω.c
  Λ := ω.Λ
  homogeneous := ω.homogeneous
  unit L _ _ x hx := ω.unit L x fun i => hx (Sum.inl i)
  linearRelation2 L _ _ x hx := ω.linearRelation2 L x fun i => hx (Sum.inl i)
  glue L _ _ x y hxy := ω.glue L x y ⟨hxy.1, fun i => hxy.2 (Sum.inl i)⟩

theorem in_chart_of_restrict {ω : importedLogForms ρ} {σ : ι' → MvPolynomial (Fin (r + 1)) k} {o : Fin (r + 1)}
    {L : Type} [Field L] [Algebra k L] {x : Fin (r + 1) → L} (h : (restrict2 ω σ).InChart2 o x) : ω.InChart2 o x :=
  ⟨h.1, h.2.1, fun i => h.2.2 (Sum.inl i)⟩

theorem spanning_restrict {ω : importedLogForms ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.Spanning2) :
    (restrict2 ω σ).Spanning2 :=
  fun L _ _ o x hx D hD => h L o x (in_chart_of_restrict hx) D hD

theorem closed_restrict {ω : importedLogForms ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.Closed2) :
    (restrict2 ω σ).Closed2 :=
  fun L _ _ o x hx a D D' => h L o x (in_chart_of_restrict hx) a D D'

theorem data_of_size_restrict [NumberField k] {g : ℕ} {θ : k} [Fintype ι] [Fintype ι'] {ω : importedLogForms ρ}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h : DataOfSize2 g θ ρ ω)
    (hcard : Fintype.card ι + Fintype.card ι' ≤ g) (hσ : ∀ i, Sized2 g θ (σ i)) :
    DataOfSize2 g θ (Sum.elim ρ σ) (restrict2 ω σ) := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, hAuxBound⟩ := h
  refine ⟨h1, h2, by rwa [Fintype.card_sum], h4, h5, h6, ?_, hAuxBound⟩
  rintro (i | i)
  exacts [h7 i, hσ i]

end ArithmeticResults.LogCotangent2.SpecialisationClosureToGroupBound
