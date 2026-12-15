/- Reading edition
Defines specialization and valuation conditions and combines them to obtain finitely many
geometric orbits of smooth forms over finitely generated subrings.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces2

def GeometricOrbitFiniteness : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    IsSmoothForm2 F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

def ValuationFrameSpecialization : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s p m : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K) (f : K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  (∃ l, aeval x (ψ l) ≠ 0) → AlgebraicIndependent ℚ τ → f ≠ 0 → (∀ O : ValuationSubring K, Over ℚ O → ∃ ρ,
    Frame ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ ρ ∧
      ∀ i, f * one2 τ i * ρ ^ m ∈ O) →
  ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
    ∀ (F : Type) [Field F] [CharZero F] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      {v : Fin p → F | ∃ y : ι → F, (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) ∧ aeval y u ≠ 0 ∧
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ∧
          ∀ a, v a = aeval y (w a) / aeval y u}.Finite

def FixedParameterOrbitFiniteness : Prop := ∀ (n d p : ℕ) (K : Type) [Field K] [CharZero K] (x : degreeMonomials n d → K) (τ : Fin p → K)
  (g : GL (Fin n) (AlgebraicClosure K)) (Q : MultiIndex n → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (degreeMonomials n d) ℚ) (w : Fin p → MvPolynomial (degreeMonomials n d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((subst g.val (map (algebraMap K (AlgebraicClosure K)) (formOfCoefficients x))).coeff α) = 0) →
  ∃ u : MvPolynomial (degreeMonomials n d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
    ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : degreeMonomials n d → Ω,
      (∀ P : MvPolynomial (degreeMonomials n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ a, v a = aeval y (w a) / aeval y u₀) → ∃ h : GL (Fin n) Ω, subst h.val (formOfCoefficients y) ∈ s

def GenericOrbitFiniteness : Prop := ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (x : degreeMonomials n d → K), 3 ≤ d →
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u : MvPolynomial (degreeMonomials n d) ℚ, aeval x u ≠ 0 ∧
    ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (T : Finset F),
      (⊤ : IntermediateField ℚ F).FG → ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : degreeMonomials n d → F,
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → GoodReduction3 O (formOfCoefficients y)) →
        (∀ P : MvPolynomial (degreeMonomials n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
          ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (formOfCoefficients y)) ∈ s

structure SpecializationInputs : Prop where
  fixedOrbitFiniteness : SubstitutionLaws → FixedParameterOrbitFiniteness
  genericOrbitFiniteness : EliminationExists → SubstitutionLaws → GoodReductionCriterion → UniformFrameExistence → ValuationFrameSpecialization → FixedParameterOrbitFiniteness → GenericOrbitFiniteness
  quantitative_consequence : SubstitutionLaws → GenericOrbitFiniteness → GeometricOrbitFiniteness

theorem geometric_finiteness_of_specialization (l : SpecializationInputs) (e : EliminationExists) (s : SubstitutionLaws) (g : GoodReductionCriterion) (f : UniformFrameExistence) (x : ValuationFrameSpecialization) :
    GeometricOrbitFiniteness := l.quantitative_consequence s (l.genericOrbitFiniteness e s g f x (l.fixedOrbitFiniteness s))

end SmoothHypersurfaces2
