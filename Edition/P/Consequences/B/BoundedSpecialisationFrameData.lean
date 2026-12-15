/- Reading edition
Defines bounded coefficient sets, integer polynomials and nonexceptional specialisations,
then packages subgroup, coordinate, differential and automorphism conditions into uniform
frame data.
-/

module
public import P.Consequences.C.CosetHeightBoundWithoutBoundary
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.L.LogCotangentIntermediateStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

def BoundedExceptionalSet (g : ℕ) {E : Type} [Field E] (V : Finset E) : Prop :=
  V.card ≤ g ∧ ∀ t ∈ V, Exceptional2 g fun _ : Unit => t

def BoundedIntPolynomial (g : ℕ) (Φ : Polynomial ℤ) : Prop := Φ.natDegree ≤ g ∧ ∀ i, (Φ.coeff i).natAbs ≤ g

def ImportedGeneralCase (e : ℕ) {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (W : ι → Ω) (T : Finset ι) (w : ι → E) : Prop :=
  SpecializesPolynomialRelations E W w ∧ ¬ Exceptional2 e fun t : T => w t

namespace ProductCompatibility
variable (S : ProductCompatibility)

def BoundedDataWithUniversalPoint (g : ℕ) (θ : S.k) : Prop :=
  S.DataAndLawsOfSize g θ ∧ (∀ b, S.ω.Λ b = ∅) ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.PointOfSize g Z chartIndex4 ζ T₀ ∧ S.specialisations Z = Set.univ

structure SpecialisationSubgroupData (g : ℕ) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.RationalPoint2 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))) where
  H : AddSubgroup (S.G.RationalPoint2 S.E)
  Q : S.G.RationalPoint2 Ω
  η : Fin (S.r + 1) → Ω
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  n : ℕ
  V : Finset S.E
  sized : S.PointOfSize g P o ξ T
  basis : IsTranscendenceBasis S.E fun t : T => ξ t
  has_transfer : S.ω.InChart2 o η ∧ Q.Has2 η ∧ ∀ l, AlgOfSize2 g (fun t : T => ξ t) (η l)
  hHyp3 : S.specialisations (P - Q) = H
  size_sub_le : ∃ o' b T', S.PointOfSize g (P - Q) o' b T'
  le : H ≤ S.specialisationStabilizer P
  exists_semiabelian_pow_eq : isDivisibleSubgroup H
  index : 0 < n ∧ n ≤ g ∧ ∀ s ∈ S.specialisationStabilizer P, n • s ∈ H
  constants : BoundedExceptionalSet g V ∧ p ≤ g ∧ ∀ i a, lam i a ∈ V
  frame : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ a, lam i a * v a = 0) ↔ ∃ D, S.logDerivative D P = fun a => algebraMap S.E Ω (v a)
  mapColumn : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.logDerivative D P a = 0) → ∀ l, D (η l) = 0
  has_finite_field_model : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
    ∀ x, (x ∈ S.specialisations P ↔ S.act2 τ x ∈ S.specialisations P) ∧ (x ∈ H ↔ S.act2 τ x ∈ H)

end ProductCompatibility
end ArithmeticResults.LogCotangent2
