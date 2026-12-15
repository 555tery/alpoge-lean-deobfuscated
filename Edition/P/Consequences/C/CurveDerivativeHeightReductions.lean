/- Reading edition
Defines a chain of reductions from rigidity of the basis multiplication table through
normalized derivatives and Taylor coefficients to specialized form coefficient heights.
-/

module
public import P.Consequences.D.DualDerivativeAndFormHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

def MultiplicationTableRigidity : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : points2 F K),
    BoundedSmoothModel 𝓑 P₀ y g H → IsGoodPoint 𝓑 y H O → ∀ v : Fin (𝓑.m + 1) → F,
      (∀ l l', v l * residueValue O (𝓑.ω l') + residueValue O (𝓑.ω l) * v l' =
        ∑ a, (𝓑.table l l' a).eval (residueValue O 𝓑.t) * v a) → v = 0

def NormalizedBasisDerivativeHeightBound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : points2 F K),
    BoundedSmoothModel 𝓑 P₀ y g H → IsGoodPoint 𝓑 y H O → ∀ l (k : ℕ),
      ht (residueValue O (𝓑.D^[k] (𝓑.ω l)) / k.factorial) ≤ G (g + k) * (1 + H)

def IteratedRatioDerivativeHeightBound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.Index2 → points2 F K) (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (z : RationalPoint2 P.L F),
    BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) → IsAdmissiblePointFamily 𝓑 q →
    CompatibleSpecialization P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.Index2, ∀ w : List 𝓑.Index2,
      w.foldr (fun a f => coordinateDerivation P a f) (shiftedParameterProduct P e / shiftedParameterProduct P 0) ∈ z.A ∧
        ht (z.val (w.foldr (fun a f => coordinateDerivation P a f) (shiftedParameterProduct P e / shiftedParameterProduct P 0))) ≤
          G (g + w.length) * (1 + H)

def TaylorCoefficientHeightAndSupportBound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.Index2 → points2 F K) (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (z : RationalPoint2 P.L F),
    BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) → IsAdmissiblePointFamily 𝓑 q →
    CompatibleSpecialization P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.Index2, ∀ m : ℕ,
      (∀ β, (taylorCoeff P (shiftedParameterProduct P e / shiftedParameterProduct P 0) m).coeff β ∈ z.A ∧
        ht (z.val ((taylorCoeff P (shiftedParameterProduct P e / shiftedParameterProduct P 0) m).coeff β)) ≤ G (g + m) * (1 + H)) ∧
      (taylorCoeff P (shiftedParameterProduct P e / shiftedParameterProduct P 0) m).support.card ≤ (m + 1) ^ g

def TableRigidityFromResidueProperties : Prop := PlaceResidueProperties → MultiplicationTableRigidity

def BasisDerivativeHeightReduction : Prop :=
  PlaceResidueProperties → MultiplicationTableRigidity → ∀ G : ℕ → ℕ, Good G → NormalizedBasisDerivativeHeightBound (G^[3])

def DualHeightFromBasisDerivativeHeight : Prop :=
  PlaceResidueProperties → ∀ G : ℕ → ℕ, Good G → NormalizedBasisDerivativeHeightBound G → NormalizedDualDerivativeHeightBound (G^[3])

def RatioDerivativeHeightReduction : Prop :=
  PlaceResidueProperties → ∀ G : ℕ → ℕ, Good G → NormalizedDualDerivativeHeightBound G → IteratedRatioDerivativeHeightBound (G^[3])

def TaylorCoefficientHeightReduction : Prop :=
  ∀ G : ℕ → ℕ, Good G → IteratedRatioDerivativeHeightBound G → TaylorCoefficientHeightAndSupportBound (G^[3])

def SpecializedHeightFromTaylorBounds : Prop :=
  PlaceResidueProperties → ∀ G : ℕ → ℕ, Good G → TaylorCoefficientHeightAndSupportBound G → SpecializedFormCoefficientHeight (G^[3])

def DualDerivativeHeightAssembly : Prop :=
  TableRigidityFromResidueProperties → BasisDerivativeHeightReduction → DualHeightFromBasisDerivativeHeight →
      DualDerivativeHeightReduction

def SpecializedFormHeightAssembly : Prop :=
  RatioDerivativeHeightReduction → TaylorCoefficientHeightReduction → SpecializedHeightFromTaylorBounds → SpecializedFormHeightReduction

end ArithmeticResults.Curves2
