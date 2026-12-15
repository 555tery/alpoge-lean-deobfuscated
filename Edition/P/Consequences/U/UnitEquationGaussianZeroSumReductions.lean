/- Reading edition
Defines S-unit equation solution sets, hyperplane covers, and equal-norm Gaussian integer
zero-sum counts, and states the implication chain reducing uniform counting bounds to a
pair height conjecture.
-/

module
public import P.Consequences.P.PairHeightConsequencesAndReductions
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField Height IsDedekindDomain Real Module StatementData Heights7

namespace PolynomialLinearSystemHeight

section AuxLemmas13

variable {F : Type} [Field F] [NumberField F]

def IsSUnit (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v, v ∉ S → v.valuation F x = 1

def normalizedLogNormSum2 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def unitEquationSolutions {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) :
    Set (Fin n → F) :=
  {x | (∀ i, IsSUnit S (x i)) ∧ ∑ i, a i * x i = 1 ∧ NoVanishingSubsum3 fun i => a i * x i}

open scoped Classical in
def coordinateValuationSupport {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (t : Fin n → F) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  S.filter fun v => ∃ i, v.valuation F (t i) ≠ 1

def pairWeight {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S ∧ ∃ i, v.valuation F (a i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def heightWindowSolutions {n : ℕ} (CellAssignment : Finset (HeightOneSpectrum (𝓞 F))) (V κ : ℝ) :
    Set (Fin n → F) :=
  {t | (∀ i, IsSUnit CellAssignment (t i)) ∧ ∑ i, t i = 1 ∧ V ≤ normalizedLogHeight2 t ∧ normalizedLogHeight2 t ≤ κ * V}

end AuxLemmas13

def CoveredByHyperplanes {K : Type} [Field K] {n : ℕ} (T : Set (Fin n → K)) (B : ℕ) : Prop :=
  ∃ γ : Fin B → Fin n → K, (∀ j, γ j ≠ 0) ∧ ∀ t ∈ T, ∃ j, ∑ i, γ j i * t i = 0

def gaussianOfNorm (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).image
    fun p => (⟨p.1, p.2⟩ : GaussianInt)).filter fun z => z.norm = m

def IsMinimalZeroSum {ι R : Type} [AddCommMonoid R] (x : ι → R) (b : Finset ι) : Prop :=
  b.Nonempty ∧ ∑ i ∈ b, x i = 0 ∧ ∀ c ⊂ b, c.Nonempty → ∑ i ∈ c, x i ≠ 0

def IsPairedCancellation {R : Type} [AddCommGroup R] {r : ℕ} (x : Fin r → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ ∀ i, x (σ i) = -x i

open scoped Classical in
def nondegenerateZeroSums (l m : ℕ) : Finset (Fin (2 * l) → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussianOfNorm m).filter fun x => ∑ j, x j = 0 ∧ ¬ IsPairedCancellation x

def splitPrimeCount (m : ℕ) : ℕ := (m.primeFactors.filter fun p => p % 4 = 1).card

open scoped Classical in
def minimalZeroSumsFrom (k m : ℕ) (z : GaussianInt) : Finset (Fin (k + 1) → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussianOfNorm m).filter fun x => x 0 = z ∧ IsMinimalZeroSum x .univ

open scoped Classical in
def partitionZeroSums {r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ) :
    Finset (Fin r → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussianOfNorm m).filter fun x => ∀ b ∈ P.parts, IsMinimalZeroSum x b

def UnitEquationBound2 (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ) : Prop :=
  ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (unitEquationSolutions S a).Finite ∧ ((unitEquationSolutions S a).ncard : ℝ) ≤ C * (1 + η) ^ S.card

end PolynomialLinearSystemHeight

open PolynomialLinearSystemHeight

def UnitEquationUniformBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∀ η > (0 : ℝ), ∃ C : ℝ, UnitEquationBound2 F n η C

def GaussianZeroSumBound : Prop :=
  ∀ (l : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ m : ℕ,
    ((nondegenerateZeroSums l m).card : ℝ) ≤ C * ((gaussianOfNorm m).card : ℝ) ^ ((l : ℝ) - 2 + e)

def PairHeightImpliesUnitBound : Prop := PairHeightConjecture → UnitEquationUniformBound

def PairHeightImpliesGaussianBound : Prop := PairHeightConjecture → GaussianZeroSumBound

namespace PolynomialLinearSystemHeight

def HeightWindowHyperplaneCover : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (κ : ℝ), ∃ B : ℕ,
    ∀ (V : ℝ) (CellAssignment : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ V → normalizedLogNormSum2 CellAssignment ≤ κ * V →
      CoveredByHyperplanes (heightWindowSolutions (n := n) CellAssignment V κ) B

def PairHeightImpliesHyperplaneCover : Prop := PairHeightConjecture → HeightWindowHyperplaneCover

def WeightedCoveringLemma : Prop :=
  ∀ β > (0 : ℝ), ∀ (ι α : Type) (S : Finset ι) (ω : ι → ℝ), (∀ i ∈ S, 0 < ω i) →
    ∀ T : α → Finset ι, (∀ x, T x ⊆ S) →
      ∃ (m : ℕ) (component2 : α → Fin m) (V : Fin m → ℝ) (U : Fin m → Finset ι),
        m ≤ 1 + S.card ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * S.card⌋₊ + 1), S.card.choose j ∧
        ∀ j, 0 ≤ V j ∧ ∑ i ∈ U j, ω i ≤ (2 + 1 / β) * V j ∧
          ∀ x, component2 x = j → V j ≤ ∑ i ∈ T x, ω i ∧ T x ⊆ U j

def BinomialSubexponential : Prop :=
  ∀ η > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C : ℝ, ∀ s : ℕ,
    ((1 + s ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * s⌋₊ + 1), s.choose j : ℕ) : ℝ) ≤ C * (1 + η) ^ s

def SupportHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t : Fin n → F), (∀ i, t i ≠ 0) →
    conductorHeight t ≤ 2 * n * normalizedLogHeight2 t

def SupportWeightDecomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (a x : Fin n → F)
    (S : Finset (HeightOneSpectrum (𝓞 F))), (∀ i, a i ≠ 0) → (∀ i, IsSUnit S (x i)) →
      conductorHeight (fun i => a i * x i) =
        pairWeight S a + normalizedLogNormSum2 (coordinateValuationSupport S fun i => a i * x i)

def BoundedHeightFinite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | normalizedLogHeight2 t ≤ H}.Finite

def LargeSupportHyperplaneCover : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 2 ≤ n → ∀ β > (0 : ℝ), ∃ B : ℕ,
    ∀ (a : Fin n → F) (S U : Finset (HeightOneSpectrum (𝓞 F))) (V : ℝ), 0 ≤ V →
      normalizedLogNormSum2 U ≤ (2 + 1 / β) * V →
      CoveredByHyperplanes {x | x ∈ unitEquationSolutions S a ∧
        V ≤ normalizedLogNormSum2 (coordinateValuationSupport S fun i => a i * x i) ∧
        coordinateValuationSupport S (fun i => a i * x i) ⊆ U} B

def LargeSupportCoverReduction : Prop :=
  UnitEquationHeightConjecture → HeightWindowHyperplaneCover → SupportHeightBound → SupportWeightDecomposition → BoundedHeightFinite → LargeSupportHyperplaneCover

def HyperplaneSliceBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ), 0 < η →
    (∀ k < n, UnitEquationBound2 F k η C) →
    ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))) (γ : Fin n → F), γ ≠ 0 →
      {x | x ∈ unitEquationSolutions S a ∧ ∑ i, γ i * x i = 0}.Finite ∧
        (({x | x ∈ unitEquationSolutions S a ∧ ∑ i, γ i * x i = 0}.ncard : ℕ) : ℝ) ≤
          2 ^ n * n * C ^ 2 * (1 + η) ^ (2 * S.card)

def UnitBoundAssembly : Prop :=
  LargeSupportHyperplaneCover → WeightedCoveringLemma → BinomialSubexponential → HyperplaneSliceBound → UnitEquationUniformBound

def ZeroSumMinimalPartition : Prop :=
  ∀ (R : Type) [AddCommGroup R] (r : ℕ) (x : Fin r → R), ∑ i, x i = 0 →
    ∃ P : Finpartition (Finset.univ : Finset (Fin r)), ∀ b ∈ P.parts, IsMinimalZeroSum x b

def OddEqualNormSumNonzero : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (ι : Type) (b : Finset ι) (x : ι → GaussianInt),
    (∀ i ∈ b, (x i).norm = m) → Odd b.card → ∑ i ∈ b, x i ≠ 0

def NoMinimalFourTermSum : Prop :=
  ∀ (m : ℕ) (ι : Type) (b : Finset ι) (x : ι → GaussianInt), (∀ i ∈ b, (x i).norm = m) →
    b.card = 4 → ¬ IsMinimalZeroSum x b

def GaussianNormCountLower : Prop :=
  ∀ m : ℕ, 0 < m → (gaussianOfNorm m).Nonempty → 2 ^ splitPrimeCount m ≤ (gaussianOfNorm m).card

def GaussianRatioSUnits : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : GaussianInt →+* K) (m : ℕ), 0 < m →
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ finrank ℚ K * splitPrimeCount m ∧
      ∀ z ∈ gaussianOfNorm m, ∀ w ∈ gaussianOfNorm m, IsSUnit S (φ z / φ w)

def MinimalZeroSumCountBound : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ (m : ℕ) (z : GaussianInt),
    ((minimalZeroSumsFrom k m z).card : ℝ) ≤ C * ((gaussianOfNorm m).card : ℝ) ^ e

def MinimalCountReduction : Prop := UnitEquationUniformBound → GaussianNormCountLower → GaussianRatioSUnits → MinimalZeroSumCountBound

def PartitionZeroSumBound : Prop :=
  ∀ (r : ℕ) (e : ℝ), 0 < r → 0 < e → ∃ C : ℝ,
    ∀ (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ),
      ((partitionZeroSums P m).card : ℝ) ≤ C * ((gaussianOfNorm m).card : ℝ) ^ ((P.parts.card : ℝ) + e)

def MinimalToPartitionBound : Prop := MinimalZeroSumCountBound → PartitionZeroSumBound

def GaussianZeroSumAssembly : Prop :=
  ZeroSumMinimalPartition → OddEqualNormSumNonzero → NoMinimalFourTermSum → PartitionZeroSumBound →
    GaussianZeroSumBound

end PolynomialLinearSystemHeight

end ArithmeticResults
