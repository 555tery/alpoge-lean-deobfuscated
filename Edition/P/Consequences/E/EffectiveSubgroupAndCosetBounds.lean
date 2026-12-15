/- Reading edition
Defines size bounds for subgroups described by specialisations and polynomial group laws,
together with degree and height bounds for coset representatives.
-/

module
public import P.Consequences.L.LogFormGenericityAndHeightStatements
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial

def importedLogForms.importedGroupLaw.SizedSubgroup2 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} (G : ω.importedGroupLaw) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.RationalPoint2 E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.RationalPoint2 L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.Has2 b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, ArithmeticCore.V.Vojta.AlgOfSize2 g (fun t : T => b t) (b l)) ∧
    ∀ p : G.RationalPoint2 E, p ∈ H ↔ δ.Specialises2 E p

def importedLogForms.importedGroupLaw.LawsOfSize2 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} (G : ω.importedGroupLaw) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, ArithmeticCore.V.Vojta.Bounded2 g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def importedCosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → DataOfSize2 g θ ρ ω → G.LawsOfSize2 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint2 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.RationalPoint2 E),
      P.Has2 (fun l => algebraMap F E (z l)) → P.On2 σ →
      ∃ (H : AddSubgroup (G.RationalPoint2 E)) (Q : G.RationalPoint2 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.SizedSubgroup2 (A g) H ∧ Q.Has2 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On2 σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.boundaryCount2 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def FiniteRelationFamilies : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : importedLogForms ρ)
    (G : ω.importedGroupLaw) (g : ℕ) (E : Type) [Field E] [Algebra k E],
        {H : AddSubgroup (G.RationalPoint2 E) | G.SizedSubgroup2 g H}.Finite

end ArithmeticResults.LogCotangent2
