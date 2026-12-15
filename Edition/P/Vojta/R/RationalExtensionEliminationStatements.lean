/- Reading edition
Defines recursive bounds and polynomial nonvanishing conditions for rational extensions
and formulates elimination steps that reduce the set of free coordinates.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.SubstMap
open MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemDerivativeElimination)
open Fintype (card)

def importedProjectiveLevelBound (a A L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1) + 2

def backwardMultiplicityBound (a A L m n : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 2 * (backwardMultiplicityBound a A L m n k + 2) ^ size (A * (importedProjectiveLevelBound a A L (n - k) + endpointCutWeight a 1))

def ratio_const_of_sq_eq (a A L m n i : ℕ) : ℕ := backwardMultiplicityBound a A L m n (n - i)

def AvoidsBoundedRelations (N m : ℕ) (J : ℝ) {ι : Type} (y : ι → ℚ) : Prop :=
  ∀ H : MvPolynomial ι ℤ, H ≠ 0 → ArithmeticCore.SmallHeight N m J H → aeval y H ≠ 0

def System (X L : ℕ) {σ τ : Type} [Fintype τ] (p : σ → ℚ) (ω : τ → ℚ) (U : Finset τ) : Prop :=
  ∃ ρ : τ → MvPolynomial (σ ⊕ τ) ℤ, (∀ i, Small2 X (size L) (ρ i)) ∧ IsRegularSystemAt U (fun i => subst p (ρ i)) ω

def BaseRelationFromZeroSubstitution : Prop := ∀ (σ υ : Type) (p : σ → ℚ) (H : MvPolynomial (σ ⊕ υ) ℤ), H ≠ 0 → subst p H = 0 →
  ∃ H' : MvPolynomial σ ℤ, H' ≠ 0 ∧ H'.totalDegree ≤ H.totalDegree ∧ (∀ b, ∃ e, H'.coeff b = H.coeff e) ∧
    aeval p H' = 0

def RegularSystemCoordinateElimination : Prop := ∀ (σ τ : Type) [Fintype τ] [DecidableEq τ] (p : σ → ℚ) (U : Finset τ)
  (ρ : τ → MvPolynomial (σ ⊕ τ) ℤ) (ω : τ → ℚ) (H : MvPolynomial (σ ⊕ U) ℤ),
  IsRegularSystemAt U (fun i => subst p (ρ i)) ω → subst p H ≠ 0 → aeval (Sum.elim p (ω ∘ Subtype.val)) H = 0 →
    ∃ j ∈ U, ∃ H' : MvPolynomial (σ ⊕ τ) ℤ, H'.totalDegree ≤ H.totalDegree ∧
      coeffNatAbsSum5 H' ≤ H.totalDegree ^ H.totalDegree * coeffNatAbsSum5 H ∧
      IsRegularSystemAt (U.erase j) (fun i => subst p (Function.update ρ j H' i)) ω

def EliminationCoeffNormBound : Prop := ∀ (ι : Type) [Fintype ι] (a ℓ m X : ℕ) (J : ℝ) (H : MvPolynomial ι ℤ), card ι ≤ a → a ≤ ℓ →
  0 < m → 2 ≤ X → ArithmeticCore.SmallHeight (size ℓ) m J H →
    size ℓ ^ size ℓ * coeffNatAbsSum5 H ≤ max X ⌈Real.exp (J / m)⌉₊ ^ size (ℓ + 2)

def ForwardStep : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L ℓ m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ) (U : Finset τ), s + card τ ≤ a → a ≤ ℓ → L ≤ ℓ + 2 → 0 < m → 2 ≤ X → System X L p ω U →
  ¬ AvoidsBoundedRelations (size ℓ) m J (Sum.elim p (ω ∘ Subtype.val : U → ℚ)) →
    ¬ AvoidsBoundedRelations (size ℓ) m J p ∨ ∃ j ∈ U, System (max X ⌈Real.exp (J / m)⌉₊) (ℓ + 2) p ω (U.erase j)

def ExtensionLevelGrowth : Prop := ∀ a A L i : ℕ, endpointCutWeight a 3 ≤ A → 0 < L →
  L ≤ importedProjectiveLevelBound a A L i ∧ importedProjectiveLevelBound a A L i ≤ importedProjectiveLevelBound a A L (i + 1) ∧ importedProjectiveLevelBound a A L i + endpointCutWeight a 1 ≤ A ^ (2 * i + 1) * L

def TerminalExtensionLevelBound : Prop := ∀ a A L n : ℕ, endpointCutWeight a 3 ≤ A → 0 < L → n ≤ a →
  A * (importedProjectiveLevelBound a A L n + endpointCutWeight a 1) + n + 1 ≤ A ^ (2 * n + 2) * L

def RatioConstraintStatement : Prop := ∀ (a A L m n X : ℕ) (J : ℝ), endpointCutWeight a 3 ≤ A → 0 < L → 2 ≤ X → n ≤ a →
  ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X ≤ J → ∀ i ≤ n,
    0 < ratio_const_of_sq_eq a A L m n i ∧ m ≤ ratio_const_of_sq_eq a A L m n i ∧
    4 * ((ratio_const_of_sq_eq a A L m n i + 2) ^ size (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)) : ℕ) * Real.log X ≤ J ∧
    (i < n → ratio_const_of_sq_eq a A L m n i = 2 * (ratio_const_of_sq_eq a A L m n (i + 1) + 2) ^ size (A * (importedProjectiveLevelBound a A L (i + 1) + endpointCutWeight a 1)))

def RegularExtensionSelection : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L A m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ), s + card τ ≤ a → endpointCutWeight a 3 ≤ A → a ≤ L → 0 < L → 2 ≤ X →
  ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J →
  AvoidsBoundedRelations (size (A ^ (2 * card τ + 2) * L)) m J p →
    ∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + endpointCutWeight a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + endpointCutWeight a 1)) : ℕ) * Real.log X' ≤ J ∧
      AvoidsBoundedRelations (size (A * (L' + endpointCutWeight a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))

def BoundedRationalExtensionReduction : Prop := GermBasicProperties → GermPointExtension → RegularExtensionSelection → RationalExtensionExistence

def CoordinateEliminationFromRegularity : Prop := RegularSystemDerivativeElimination → RegularSystemCoordinateElimination
def ForwardStepReduction2 : Prop := BaseRelationFromZeroSubstitution → RegularSystemCoordinateElimination → EliminationCoeffNormBound → ForwardStep
def RatioConstraintReduction : Prop := ExtensionLevelGrowth → TerminalExtensionLevelBound → RatioConstraintStatement
def ExtensionSelectionFromForwardStep : Prop := ForwardStep → ExtensionLevelGrowth → RatioConstraintStatement → RegularExtensionSelection

end ArithmeticCore.V.AtlasAssembly.SubstMap
