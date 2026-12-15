/- Reading edition
Defines the alternative between fixing a coordinate at a bounded integer and obtaining a
polynomial relation, together with coordinate certificates and root height bounds.
-/

module
public import P.Arithmetic.E.EffectiveNullstellensatzStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
open MvPolynomial StatementData ArithmeticCore.V.Vojta
open Fintype (card)

def promoteOptionVar {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i

def BoundedCoordinateElimination : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, Bounded2 g (Y i)) →
  (∃ t : ℕ, t ≤ ArithmeticCore.HeightGrowth.certificateBound M g ∧ ArithmeticCore.HeightGrowth.HasCommonZeroAt (fun i => rename promoteOptionVar (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ ArithmeticCore.HeightGrowth.certificateBound M g ∧
      (∀ k, Bounded2 (ArithmeticCore.HeightGrowth.certificateBound M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0

def CoordinateAlternativeAssembly : Prop := ArithmeticCore.HeightGrowth.ConstructibleSolvability → BoundedCoordinateElimination

def BoundedCoordinateCertificates : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, Bounded2 g (Y i)) →
  ArithmeticCore.HeightGrowth.HasCommonZeroAt Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ ArithmeticCore.HeightGrowth.certificateBound M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ ArithmeticCore.HeightGrowth.certificateBound M g ∧
        (∀ k, Bounded2 (ArithmeticCore.HeightGrowth.certificateBound M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))

def CoordinateCertificateInduction : Prop := BoundedCoordinateElimination → BoundedCoordinateCertificates

def SpecializedRootHeightBound : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, Bounded2 B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))

def CommonZeroHeightAssembly : Prop := BoundedCoordinateCertificates → SpecializedRootHeightBound → ArithmeticCore.HeightGrowth.SmallHeightSolutionExists

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
