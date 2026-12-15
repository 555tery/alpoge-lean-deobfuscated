/- Reading edition
Defines a reduction datum for a function field extension via a valuation subring with
surjective residue maps, plus good parameters, good-reduction conditions, separating
reductions and compatibility with places over number fields.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorAndSpaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module

structure FrobeniusPointReduction (k L residueField6 boundedField : Type) [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField]
    [Algebra residueField6 boundedField] where
  W : ValuationSubring L
  residueMap10 : W →+* boundedField
  baseMap9 : W.comap (algebraMap k L) →+* residueField6
  residue_surjective2 : Function.Surjective residueMap10
  redEqZeroIff : ∀ f : W, residueMap10 f = 0 ↔ W.valuation (f : L) < 1
  baseRedSurjective : Function.Surjective baseMap9
  redAlgebraMap : ∀ a : W.comap (algebraMap k L),
    residueMap10 ⟨algebraMap k L a, a.2⟩ = algebraMap residueField6 boundedField (baseMap9 a)

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  (R : FrobeniusPointReduction k L residueField6 boundedField)

abbrev baseValuationSubring : ValuationSubring k := R.W.comap (algebraMap k L)

abbrev valuation4 : Valuation L R.W.ValueGroup := R.W.valuation

open Classical in
def residueMap8 (f : L) : boundedField := if h : f ∈ R.W then R.residueMap10 ⟨f, h⟩ else 0

open Classical in
def reduceBase (a : k) : residueField6 := if h : a ∈ R.baseValuationSubring then R.baseMap9 ⟨a, h⟩ else 0

def reducedSubmodule (E : Submodule k L) : Submodule residueField6 boundedField := Submodule.span residueField6 (R.residueMap8 '' (E : Set L))

structure IsGoodReductionParameter (x : L) : Prop where
  mem : x ∈ R.W
  transcendental : Transcendental residueField6 (R.residueMap8 x)
  finrank_eq : finrank residueField6⟮R.residueMap8 x⟯ boundedField = finrank k⟮x⟯ L

structure IsGoodReduction : Prop where
  exists_base_element : ∃ x, R.IsGoodReductionParameter x
  genusEq : genus2 k L = genus2 residueField6 boundedField

structure IsGoodReductionOver (K : Type) [Field K] [Algebra K L] : Prop where
  exists_base_element : ∃ x : K, R.IsGoodReductionParameter (algebraMap K L x)
  genusEq : genus2 k L = genus2 residueField6 boundedField
  heightBound22 : adjoin residueField6 (Set.range fun f : K => R.residueMap8 (algebraMap K L f)) = ⊤

def LiesOverFinitePlace {F : Type} [Field F] [NumberField F] [Algebra F L]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∀ a : F, algebraMap F L a ∈ R.W ↔ l.valuation F a ≤ 1

structure HasIndependentReductions {ι : Type} (u : ι → L) : Prop where
  mem : ∀ i, u i ∈ R.W
  linearIndependent : LinearIndependent residueField6 fun i => R.residueMap8 (u i)

structure IsFrame2 {ι : Type} (x : L) (y : ι → L) : Prop where
  regular4 : R.IsGoodReductionParameter x
  mem : ∀ j, y j ∈ R.W
  linearIndependent : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun j => R.residueMap8 (y j)
  span_eq_top : Submodule.span residueField6⟮R.residueMap8 x⟯ (Set.range fun j => R.residueMap8 (y j)) = ⊤

structure IsSeparatingReduction (z : L) : Prop where
  mem : z ∈ R.W
  isSeparating : IsSeparatingElement k z
  reductionCondition : IsSeparatingElement residueField6 (R.residueMap8 z)
  derivMem : ∀ f ∈ R.W, derivativeWrt k z f ∈ R.W
  mapDeriv : ∀ f ∈ R.W, R.residueMap8 (derivativeWrt k z f) = derivativeWrt residueField6 (R.residueMap8 z) (R.residueMap8 f)

def preservesStageValues (sp : Place2 k L → Place2 residueField6 boundedField) : Prop :=
  ∀ D : Divisor3 k L, ∀ f ∈ combinedStageValue D, R.residueMap8 f ∈ combinedStageValue (D.mapDomain sp)

end FrobeniusPointReduction

def HasGoodFrobeniusReduction {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∃ (residueField6 boundedField : Type) (_ : Field residueField6) (_ : Field boundedField) (_ : Algebra residueField6 boundedField) (_ : IsAlgClosed residueField6) (_ : hasGraphSizeBound residueField6 boundedField)
    (R : FrobeniusPointReduction k L residueField6 boundedField), R.LiesOverFinitePlace l ∧ R.IsGoodReductionOver K

end ArithmeticCore.FrobeniusProjectiveFiltration
