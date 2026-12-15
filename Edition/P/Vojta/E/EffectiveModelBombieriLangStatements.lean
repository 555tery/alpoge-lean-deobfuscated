/- Reading edition
Defines a computable-bound candidate and formulates a height alternative for projective
points using regular pluricanonical forms on an auxiliary model with algebraically
independent ratios.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2
def modelHeightConstant : ℕ → ℕ := Vojta.jump2 EffectiveHeights.weakAckermannJump
end ArithmeticCore.V.SchemeSetting2

noncomputable section
namespace ArithmeticCore.V.SchemeSetting2
open NumberField Module MvPolynomial ArithmeticCore.V.Vojta

def indeterminateValues2 {k : Type} [Field k] (V : ImportedProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField2 := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord2 i / V.coord2 b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def HasRegularIndependentForms {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K) (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm2 k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n t : PluriForm2 k K n m)
  IndependentRatios2 k n m ω ∧ ∀ i c (q : PrimeSpectrum (Y.chart2 c)), IsRegularOn2 k n m (Y.localRing2 c q) (ω i)

def ModelBombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ImportedProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (Y : ImportedModel k V.functionField2) (f : Fin (n + 1) → V.functionField2),
    let w := indeterminateValues2 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + Y.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize2 g t (w o)) →
      (∀ j, QuotOfSize2 g w (Y.x j)) → (∀ i, QuotOfSize2 g w (f i)) → HasRegularIndependentForms Y m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint2 x → x b ≠ 0 →
        (Exceptional2 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ModelBombieriLangReduction : Prop := TrdegOverRational → RationalDerivationBasis → PluriFormEvaluation → PairLogFormCriterion →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → Field.finiteFamilyBounds G → QuotientHeightBound G →
      EffectiveHeights.ImportedBombieriLangWith G →
    ModelBombieriLangWith G'
def ConsequenceOfModelBombieriLang : Prop := ∀ G, ModelBombieriLangWith G → ModelFormsNotDense

def EffectiveModelBombieriLang : Prop := Computable modelHeightConstant ∧ ModelBombieriLangWith modelHeightConstant

end ArithmeticCore.V.SchemeSetting2
