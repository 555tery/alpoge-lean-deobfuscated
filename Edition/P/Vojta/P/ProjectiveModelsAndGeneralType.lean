/- Reading edition
Defines projective varieties, function fields, regularity conditions and criteria for
general type using pluricanonical forms over valuation subrings or local rings of model
charts.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial

structure ImportedProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ImportedProjVariety.isPrime

namespace ImportedProjVariety

variable {k : Type} [Field k] (V : ImportedProjVariety k)

abbrev FracField2 : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord2 (i : Fin (V.M + 1)) : V.FracField2 :=
  algebraMap _ V.FracField2 (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField2 : IntermediateField k V.FracField2 :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord2 i / V.coord2 j}

def IsPoint2 {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def PointsNotDense2 (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint2 x → aeval x G = 0

instance [CharZero k] : CharZero V.functionField2 :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField2).injective

end ImportedProjVariety

structure ImportedModel (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  auxProof : IntermediateField.adjoin k (Set.range x) = ⊤

namespace ImportedModel

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K)

def chart2 (b : Fin (Y.M + 1)) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b)

def localRing2 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chart2 b)) : Set K :=
  {y | ∃ s : Y.chart2 b, s ∉ q.asIdeal ∧ (s : K) * y ∈ Y.chart2 b}

def IsRegular2 : Prop :=
  ∀ b (q : PrimeSpectrum (Y.chart2 b)), IsRegularLocalRing (Localization.AtPrime q.asIdeal)

def ImportedIsSmooth (n : ℕ) : Prop :=
  Y.IsRegular2 ∧ ∀ b (q : PrimeSpectrum (Y.chart2 b)), ∃ y : Fin n → K,
    (∀ i, y i ∈ Y.localRing2 b q) ∧ ∀ z ∈ Y.localRing2 b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ Y.localRing2 b q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end ImportedModel

section importedCharts

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def localizationSet (A : Subalgebra k K) (q : PrimeSpectrum A) : Set K :=
  {y | ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A}

def IsRegularAffineChart (n : ℕ) (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ y : K, ∃ a s : K, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) ∧
    (∀ q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime q.asIdeal)) ∧
      ∀ q : PrimeSpectrum A, ∃ y : Fin n → K, (∀ i, y i ∈ localizationSet A q) ∧
        ∀ z ∈ localizationSet A q, ∃ c : Fin n → K, (∀ i, c i ∈ localizationSet A q) ∧
          KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end importedCharts

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD2 (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm2 (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn2 (n m : ℕ) (S : Set K) (ω : PluriForm2 k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD2 k n (z a e) : PluriForm2 k K n m)

variable (K) in
def HasTrdeg2 (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial2 (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios2 (n m : ℕ) (ω : Fin (n + 1) → PluriForm2 k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType2 (n : ℕ) : Prop :=
  HasTrdeg2 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm2 k K n m), IndependentRatios2 k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial2 k n O → IsRegularOn2 k n m (O : Set K) (ω i)

variable {k} in
def ImportedModel.IsGeneralType3 (Y : ImportedModel k K) (n : ℕ) : Prop :=
  HasTrdeg2 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm2 k K n m), IndependentRatios2 k n m ω ∧
    ∀ i b (q : PrimeSpectrum (Y.chart2 b)), IsRegularOn2 k n m (Y.localRing2 b q) (ω i)

end ArithmeticCore.V.SchemeSetting2
