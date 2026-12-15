/- Reading edition
Defines valuation-covering charts with invertible Jacobian determinants and formulates
computable bounds, search conditions and reductions from height estimates to the
Bombieri–Lang statement.
-/

module
public import P.Vojta.E.EncodedPolynomialAndAtlasCertificates
public import P.Vojta.E.EffectiveModelBombieriLangStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2
def effectiveGrowth (h : CertificateSearchTotal) : ℕ → ℕ :=
  Vojta.jump2 fun g => EffectiveHeights.weakAckermannJump g + certificateSearchBound h g
end ArithmeticCore.V.SchemeSetting2

noncomputable section
namespace ArithmeticCore.V.SchemeSetting2
open NumberField Module MvPolynomial ArithmeticCore.V.Vojta

structure JacobianChart {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) (n : ℕ) where
  s : ℕ
  x : Fin n ⊕ Fin s → K
  ρ : Fin s → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  inv : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  ne : ∀ i, x i ≠ 0
  root : ∀ i, aeval (Sum.elim y x) (ρ i) = 0
  unit : aeval (Sum.elim y x) (inv * (Matrix.of fun i j => pderiv (.inr (.inr j)) (ρ i)).det) = 1
  top : gen (Sum.elim y x) = ⊤

def CoversValuations {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K} (A : Fin J → JacobianChart y n) : Prop :=
  ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, ∀ i, (A j).x i ∈ O

def FiniteAtlasExistence : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (Y : Fin a ⊕ Fin n → K) (ϑ : K),
  AlgebraicIndependent ℚ Y → IsAlgebraic (gen Y) ϑ → (gen fun o : Option _ => o.elim ϑ Y) = ⊤ →
    ∃ (J : ℕ) (A : Fin J → JacobianChart (Y ∘ .inl) n), CoversValuations A
def BoundedAtlas (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (a n : ℕ)
  (Y : Fin a ⊕ Fin n → K) (w : ι → K), a + n + Fintype.card ι ≤ g → AlgebraicIndependent ℚ Y →
    (∀ l, AlgOfSize2 g Y (w l)) → gen (Sum.elim Y w) = ⊤ → ∃ J ≤ G g, ∃ A : Fin J → JacobianChart (Y ∘ .inl) n,
      CoversValuations A ∧ ∀ j, (A j).s ≤ G g ∧ (∀ i, AlgOfSize2 (G g) Y ((A j).x i)) ∧ (∀ i, Bounded2 (G g) ((A j).ρ i)) ∧
        Bounded2 (G g) (A j).inv
def SearchCertificateAtlasBound (G : ℕ → ℕ) : Prop := ∀ (a n : ℕ) (w : List SearchProcedure2) (c : List FactorCertificate),
  checkFactorization (a, n, w) c = true → ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K),
    (AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) → (SearchProcedure2.monicPolynomial (a + n) w).val x = 0 →
    (gen fun i : Fin (a + n + 1) => x i) = ⊤ → let g := G (Encodable.encode c)
      ∃ J ≤ g, ∃ A : Fin J → JacobianChart (fun i : Fin a => x i) n, CoversValuations A ∧ ∀ j, (A j).s ≤ g ∧
        (∀ i, QuotOfSize2 g (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧ (∀ i, Bounded2 g ((A j).ρ i)) ∧
          Bounded2 g (A j).inv
def SearchInputEncodingBound (G : ℕ → ℕ) : Prop := ∀ (g a n : ℕ) (w : List SearchProcedure2), a + n + w.length ≤ g →
  (∀ p ∈ w, p.length ≤ 2 ^ g ∧ ∀ m ∈ p, m.2.length ≤ g ∧ ∀ i ∈ m.2, i ≤ g) → Encodable.encode (a, n, w) ≤ G g
def ChartDifferentialExpansion : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (y : Fin 0 → K) (A : JacobianChart y n), HasTrdeg2 k K n → IsRegularAffineChart n (Algebra.adjoin k (Set.range A.x)) ∧
    ∀ q, ∀ z ∈ localizationSet (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ localizationSet (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i))

def BigDivisorial2 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm2 k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n t : PluriForm2 k K n m)
  IndependentRatios2 k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial2 k n O → IsRegularOn2 k n m (O : Set K) (ω i)
def ImportedBombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ImportedProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField2),
    let w := indeterminateValues2 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize2 g t (w o)) →
      (∀ i, QuotOfSize2 g w (f i)) → BigDivisorial2 k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint2 x → x b ≠ 0 →
        (Exceptional2 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AtlasExistenceReduction : Prop := ValuationCoverByAlgebras → FiniteAtlasExistence
def AtlasSearchReduction : Prop := SignedPolynomialCorrectness → FiniteAtlasExistence → CertificateSearchTotal
def CertificateBoundReduction : Prop := SignedPolynomialCorrectness → ∀ G G', Lift G G' → SearchCertificateAtlasBound G'
def EncodingBoundReduction : Prop := ∀ G G', Lift G G' → SearchInputEncodingBound G'
def BoundedAtlasReduction : Prop := V.DualDerivationsExist → SignedPolynomialCorrectness → ∀ h G G', Lift G G' →
    (∀ b, certificateSearchBound h b ≤ G b) →
  Size2.BoxEstimates G → Field.ChartDescentStatement G → SearchInputEncodingBound G → SearchCertificateAtlasBound G → BoundedAtlas G'
def ChartHeightReduction : Prop := TrdegOverRational → RationalDerivationBasis → PluriFormEvaluation → ChartDifferentialExpansion →
  DivisorialRegularity → LocalFormGenerator → ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAtlas G →
    EffectiveHeights.ImportedLangVojtaWith G → ImportedBombieriLangWith G'
def BombieriLangReduction : Prop := ∀ G, ImportedBombieriLangWith G → ImportedBombieriLang

def EffectiveAtlasAndHeightBounds (h : CertificateSearchTotal) : Prop :=
  Computable (effectiveGrowth h) ∧ BoundedAtlas (effectiveGrowth h) ∧ ImportedBombieriLangWith (effectiveGrowth h)

end ArithmeticCore.V.SchemeSetting2
