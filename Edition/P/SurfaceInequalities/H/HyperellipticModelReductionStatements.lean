/- Reading edition
Formulates reductions from integral closure, dualising derivations and degree-eight
hyperelliptic charts to a rational curve model satisfying the local condition at one but
failing it at zero.
-/

import P.SurfaceInequalities.N.NodalModelsAndVolumeInequality
import P.Curves.N.NodalFamiliesAndRelativeHeightBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open SmoothCurveData AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

def ExistsModelAtOneNotZero : Prop := ∃ (C : SmoothCurveData ℚ) (O : ValuationSubring ℚ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ ∧ 3 ≤ C.genus2 ∧ IsBoundedNodalModel C O 1 t i ∧ ¬IsBoundedNodalModel C O 0 t i

namespace EquivariantFiltrationPair

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

structure NodalClosureChart (ψ : K) (a : O[X]) : Prop where
  fin : Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)
  is_fraction_ring_of_adjoin_eq_top2 : IsFractionRing (integralClosureAdjoin O ψ) K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] integralClosureAdjoin O ψ)
  exists_dualising_nodal_derivation2 : ∃ δ : Derivation O (integralClosureAdjoin O ψ) (integralClosureAdjoin O ψ), δ ≠ 0 ∧ IsDualising2 δ ∧ IsNodal2 δ ∧
    ∀ (k : Type) [Field k] [Algebra O k], Nonempty ({p : integralClosureAdjoin O ψ →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0})

def HyperellipticPresentation (x y : K) (a : F[X]) : Prop := Transcendental F x ∧ adjoin F {x, y} = ⊤ ∧ y ^ 2 = aeval x a ∧ y ∉ F⟮x⟯

end

def HyperellipticClosureDescription : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → HyperellipticPresentation x y (a.map O.subtype) → Squarefree a →
    ∀ z : K, z ∈ integralClosureAdjoin O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y

def HyperellipticNodalChartCriterion : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → HyperellipticPresentation x y (a.map O.subtype) → Squarefree a →
  (∃ n, IsUnit (a.coeff n)) → Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) → NodalClosureChart O x a

def OcticFunctionFieldExistence : Prop := ∀ a : ℚ[X], Squarefree a → a.natDegree = 8 → ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K)
  (x y : K), HyperellipticPresentation x y a ∧ HyperellipticPresentation x⁻¹ (y / x ^ 4) a.reverse ∧ IsFunctionField2 ℚ K ∧
    LinearIndependent ℚ (fun i : Fin 3 => (x ^ i.1 / y) • D ℚ K x) ∧
      ∀ i : Fin 3, (x ^ i.1 / y) • D ℚ K x ∈ regularFormsAtAllValuationRings ℚ K

def ExistsOcticWithUniqueSingularRoot : Prop := ∃ (O : ValuationSubring ℚ) (_ : IsDiscreteValuationRing O) (a : O[X]), O ≠ ⊤ ∧ IsUnit (2 : O) ∧
  a.Monic ∧ a.natDegree = 8 ∧ Squarefree (a.map O.subtype) ∧ Squarefree a ∧ Squarefree a.reverse ∧
  Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) ∧ IsCoprime a.reverse a.reverse.derivative ∧
  (∀ (k : Type) [Field k] [Algebra O k] (c : k), aeval c a = 0 → aeval c a.derivative = 0 → c = 0) ∧
  ¬IsUnit (a.coeff 0) ∧ ¬IsUnit (a.coeff 1)

def DualisingSmoothnessCriterion : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  IsDualising2 δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime],
    Algebra.FormallySmooth A (Localization.AtPrime p) ↔ ∃ b, δ b ∉ p

def AffineChartData : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] [Nontrivial B] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion j] (δ : Derivation O B B),
  CategoryTheory.CategoryStruct.comp j t = spec (algebraMap O B) → δ ≠ 0 → IsDualising2 δ → IsNodal2 δ →
    ∃ θ, IsNodalChart2 t j.opensRange θ

def ModelFromReciprocalCharts : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (x : K) (a a' : O[X]), IsFunctionField2 F K → Transcendental F x → NodalClosureChart O x a → NodalClosureChart O x⁻¹ a' →
  IsCoprime a' a'.derivative → ∃ (C : SmoothCurveData F) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳), Nonempty (C.field ≃ₐ[F] K) ∧ ∀ ν : ℕ, IsBoundedNodalModel C O ν t i ↔
      ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ ν

def ClosureDescriptionInput : Prop := HyperellipticClosureDescription
def NodalChartReduction : Prop := WeightedCopyFamily.JacobianDerivationExists → HyperellipticClosureDescription → HyperellipticNodalChartCriterion
def OcticFunctionFieldReduction : Prop := CurveArithmeticPrerequisites → OcticFunctionFieldExistence
def OcticPolynomialInput : Prop := ExistsOcticWithUniqueSingularRoot
def DualisingSmoothnessReduction : Prop := WeightedCopyFamily.IndependentDerivationsAtDualisingZero → WeightedCopyFamily.BoundedLinearSystemSolution → WeightedCopyFamily.SmoothLocusOfJacobianDerivation → DualisingSmoothnessCriterion
def SectorPieceOfCramerBound : Prop := WeightedCopyFamily.BoundedLinearSystemSolution → AffineChartData
def ReciprocalChartModelReduction : Prop := CurveArithmeticPrerequisites → DualisingSmoothnessCriterion → AffineChartData → ModelFromReciprocalCharts
def ModelAtOneNotZeroReduction : Prop := CurveArithmeticPrerequisites → HyperellipticNodalChartCriterion → OcticFunctionFieldExistence → ExistsOcticWithUniqueSingularRoot → ModelFromReciprocalCharts → ExistsModelAtOneNotZero

end EquivariantFiltrationPair

end ArithmeticCore.BogomolovMiyaokaYauTheory
