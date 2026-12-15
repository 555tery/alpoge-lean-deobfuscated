/- Reading edition
Defines reductions from arithmetic bounds and local conditions at admissible curve points
to nonarchimedean integrality of specialized Taylor Hankel determinant coefficients.
-/

module
public import P.Consequences.L.LocalBoundsPipelineStatements
public import P.Consequences.C.CurveDerivativeHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

def CurvePointBounds (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : IntegralBasisData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K),
    BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) → IsAdmissiblePointFamily 𝓑 q →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          (∀ j b (k : ℕ), w (residueValue (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) ∧ (∀ j, w (residueValue (q j) 𝓑.t) ≤ 1) ∧
          (∀ j, ∀ e ≤ Fintype.card 𝓑.Index2, w (((e : ℕ) : F) - residueValue (q j) 𝓑.t)⁻¹ ≤ 1) ∧
          w ((Matrix.of fun j b => residueValue (q j) (𝓑.s b)).det)⁻¹ ≤ 1

def LocalHankelCoefficientIntegrality : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (y : K) (H : ℝ) (q : 𝓑.Index2 → points2 F K) (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty))
  (z : RationalPoint2 P.L F) (w : AbsoluteValue F ℝ) (L : ℕ), (∀ j, IsGoodPoint 𝓑 y H (q j)) → IsAdmissiblePointFamily 𝓑 q →
    CompatibleSpecialization P z (Sum.elim q Empty.elim) → IsNonarchimedean w → w (L.factorial : F) = 1 →
    (∀ j b (k : ℕ), w (residueValue (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) → (∀ j, w (residueValue (q j) 𝓑.t) ≤ 1) →
    (∀ j, ∀ e ≤ Fintype.card 𝓑.Index2, w (((e : ℕ) : F) - residueValue (q j) 𝓑.t)⁻¹ ≤ 1) →
    w ((Matrix.of fun j b => residueValue (q j) (𝓑.s b)).det)⁻¹ ≤ 1 →
      ∀ e ≤ Fintype.card 𝓑.Index2, ∀ (D : ℕ) β, 4 * D ≤ L →
        w ((projectiveForm2 z (taylorHankelDet P e D)).coeff β) ≤ 1

def CurvePointBoundsReduction : Prop :=
  PlaceResidueProperties → MultiplicationTableRigidity → ∀ G G' : ℕ → ℕ, Lift G G' → FunctionArithmeticAndValueBounds G →
      CurvePointBounds G'

def IntegralityReductionAssembly : Prop :=
  TableRigidityFromResidueProperties → CurvePointBoundsReduction → LocalHankelCoefficientIntegrality → IntegralityReduction

end ArithmeticResults.Curves2
