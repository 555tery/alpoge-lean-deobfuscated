/- Reading edition
Defines the propositions for normed linear algebra, scaled points over a transcendental
element, integration over places, adelic degrees, slopes and Siegel type bounds, together
with their dependency chain and a bundling structure.
-/

import P.Arithmetic.N.NormMeanAndDegreeAxiomBundles
import P.Arithmetic.C.CurveFunctionFieldStatementCatalog

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField Module
open scoped NNReal

def OrthogonalBasisExtension2 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W W' : Submodule Ω V), HasOrthogonalBasis b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      IsOrthonormal2 b ν (Fin.append e e')

def VolumeTransformByDet : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), IsOrthonormal2 b ν e →
    determinantNorm Ω ν (fun i => ∑ j, g i j • e j) = b g.det

def CommonOrthogonalBasis : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ IsOrthonormal2 b ν e ∧ IsOrthonormal2 b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, size2 (b (c i))

def SupNormOrthogonalizable : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W → HasOrthogonalBasis b (ν ⊔ ν') W

def QuotientNormOrthogonalizable : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
  [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V),
    HasOrthogonalBasis b ν W → HasOrthogonalBasis b (quotientNorm2 ν f W) (W.map f) ∧ ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = quotientNorm2 ν f W y

def DropRestrictionBound : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W W' : Submodule Ω V) (c : ℝ≥0), HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * size2 c ≤ drop ν ν' W'

def DropLowerBoundByDet : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V) (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, size2 (c j) - size2 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

def PlaceRealizedByValuation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (P : Place5 L N.1), ∃ b : NormalizedPlace L t, ∀ a : N.1, b.1 a ≤ 1 ↔ a ∈ P.R

def IsPlaceProjection {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : FiniteIntermediateField L t)
    (π : NormalizedPlace L t → Place5 L N.1) : Prop :=
  Function.Surjective π ∧ (∀ b b', π b = π b' ↔ NormalizedPlace.MutuallyComparable N b b') ∧
    ∀ b (a : N.1), size2 (b.1 a) = (π b).order3 a * b.positiveOrderInf N

def ExistsPlaceProjection : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ N : FiniteIntermediateField L t, IsCurveFunctionField L N.1 ∧ ∃ π : NormalizedPlace L t → Place5 L N.1, IsPlaceProjection N π

def IntegralOfPlaceFunction : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (π : NormalizedPlace L t → Place5 L N.1), IsPlaceProjection N π → ∀ ψ : Place5 L N.1 →₀ ℝ,
    IsAdmissiblePlaceFunction (fun b => ψ (π b) * b.positiveOrderInf N) ∧
      mean2 (fun b => ψ (π b) * b.positiveOrderInf N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1

def FrameCanonicalFormula : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (π : NormalizedPlace L t → Place5 L N.1), IsPlaceProjection N π → ∀ X : Frame L N.1, (X.x : Ω) = t →
    ∀ b, X.K (π b) * b.positiveOrderInf N = 1 - b.positiveOrderInf N + 2 * min 0 (size2 (b.1 t))

def FirstMomentIsIntegral : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  IsPlaceAverage (mean2 (L := L) (t := t))

def LocallyConstantComp : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (f : ℝ → ℝ → ℝ) (φ ψ : NormalizedPlace L t → ℝ), f 0 0 = 0 → IsAdmissiblePlaceFunction φ → IsAdmissiblePlaceFunction ψ → IsAdmissiblePlaceFunction fun b => f (φ b) (ψ b)

def CofiniteAnd : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b

def CofiniteNotComparable : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), AlmostEverywhereOnPlaces fun b' => ¬NormalizedPlace.MutuallyComparable N b b'

def CofiniteFiniteCover : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (p : NormalizedPlace L t → Prop), AlmostEverywhereOnPlaces p →
    ∃ s : Finset (NormalizedPlace L t), ∀ b, p b ∨ ∃ b' ∈ s, NormalizedPlace.MutuallyComparable N b b'

def ProductFormula3 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ a : Ω, a ≠ 0 → IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (b.1 a)) ∧ mean2 (fun b : NormalizedPlace L t => size2 (b.1 a)) = 0

def GaloisActsOnPoints : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : NormalizedPlace L t), ∃ b', b.IsPullbackBy γ b'

def ComparableImpliesConjugate : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (b b' : NormalizedPlace L t), NormalizedPlace.MutuallyComparable N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.IsPullbackBy γ b'

def IntegralGaloisInvariant : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : NormalizedPlace L t → ℝ), IsAdmissiblePlaceFunction φ → (∀ b b', b.IsPullbackBy γ b' → ψ b = φ b') →
    IsAdmissiblePlaceFunction ψ ∧ mean2 ψ = mean2 φ

def ResidueFieldIsBase : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (b : NormalizedPlace L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1

def ValueGroupDiscrete : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), 0 < b.positiveOrderInf N ∧ (∃ w ∈ N.1, size2 (b.1 w) = b.positiveOrderInf N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, size2 (b.1 a) = n * b.positiveOrderInf N

def ExistsGaloisEnlargement : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N : FiniteIntermediateField L t) (s : Finset Ω), ∃ N' : FiniteIntermediateField L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧
    IsGalois L⟮t⟯ N'.1

def LocalRamificationStructure : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (N N' : FiniteIntermediateField L t) (b : NormalizedPlace L t) (w : Ω), w ∈ N.1 → size2 (b.1 w) = b.positiveOrderInf N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.IsPullbackBy γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧
      (∀ a ∈ N'.1, ∃ n : ℤ, size2 (b.1 a) = n * size2 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.IsPullbackBy γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

def AdelicSubspaceRestricts : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (W W' : Submodule Ω V), HasGaloisOrthonormalBasis ν W → W' ≤ W → HasGaloisOrthonormalBasis ν W'

def AdelicDegreeOfBasis : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → IsAdmissiblePlaceFunction (fun b => size2 (determinantNorm Ω (ν b) e)) ∧
      avgLogCovolume ν (.span Ω (Set.range e)) = mean2 (fun b => size2 (determinantNorm Ω (ν b) e)) ∧ (∃ N, IsGaloisEquivariantNormFamily N ν e) ∧
        AlmostEverywhereOnPlaces fun b => IsOrthonormal2 b.1 (ν b) e

def AdelicDegreeOfLine : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) (v : V), HasGaloisOrthonormalBasis ν W → v ∈ W → v ≠ 0 →
    IsAdmissiblePlaceFunction (fun b => size2 (ν b v)) ∧ avgLogCovolume ν (Ω ∙ v) = vectorDegree ν v

def AdelicDegreeDifference : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν ν' : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V), HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' W →
    IsAdmissiblePlaceFunction (fun b => drop (ν b) (ν' b) W) ∧ avgLogCovolume ν W - avgLogCovolume ν' W = mean2 fun b => drop (ν b) (ν' b) W

def AdelicDegreeOfImage : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V), HasGaloisOrthonormalBasis ν W →
    HasGaloisOrthonormalBasis (fun b => quotientNorm2 (ν b) f W) (W.map f) ∧
      avgLogCovolume (fun b => quotientNorm2 (ν b) f W) (W.map f) = avgLogCovolume ν W - avgLogCovolume ν (W ⊓ LinearMap.ker f)

def AdelicImageDegreeBound : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V)
    (φ : NormalizedPlace L t → ℝ≥0), HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' (W.map f) → (∀ b, 0 < φ b) → IsAdmissiblePlaceFunction (fun b => size2 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      avgLogCovolume ν W - avgLogCovolume ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * mean2 (fun b => size2 (φ b)) ≤
        avgLogCovolume ν' (W.map f)

def AdelicDegreeSubmodular : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (A B : Submodule Ω V), HasGaloisOrthonormalBasis ν (A ⊔ B) →
    avgLogCovolume ν A + avgLogCovolume ν B ≤ avgLogCovolume ν (A ⊔ B) + avgLogCovolume ν (A ⊓ B)

def AdelicDegreeOfProduct : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' W' →
    HasGaloisOrthonormalBasis (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      avgLogCovolume (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = avgLogCovolume ν W + avgLogCovolume ν' W'

def ExistsVectorNearAverage : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), HasGaloisOrthonormalBasis ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ avgLogCovolume ν W / finrank Ω W - ε ≤ vectorDegree ν v

def ExistsSlopeBound : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V), HasGaloisOrthonormalBasis ν W → ∃ a, IsSlopeBounded ν W a

def SlopeBoundOfBilinear : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (extendedNorm : NormalizedPlace L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') (W : Submodule Ω V) (W' : Submodule Ω V') (a a' : ℝ), HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' W' →
    HasGaloisOrthonormalBasis extendedNorm (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', extendedNorm b (f v v') ≤ ν b v * ν' b v') → IsSlopeBounded ν W a → IsSlopeBounded ν' W' a' →
      IsSlopeBounded extendedNorm (Submodule.map₂ f W W') (a + a')

def LocalBasisChangeInField : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : NormalizedPlace L t),
    LinearIndependent Ω e → IsGaloisEquivariantNormFamily N ν e → HasOrthogonalBasis b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        IsOrthonormal2 b.1 (ν b) fun i => c i • ∑ j, g i j • e j

def IndependentSmallSectionsBound : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → IsGaloisEquivariantNormFamily N ν e → HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * avgLogCovolume ν (.span Ω (Set.range e))

def IsUniformlyAdapted {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}
    (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  IsGaloisEquivariantNormFamily N ν e ∧ ∀ b : NormalizedPlace L t, ∃ g : Matrix (Fin r) (Fin r) Ω, (∀ i j, g i j ∈ N.1) ∧
    IsOrthonormal2 b.1 (ν b) fun i => ∑ j, g i j • e j

def ExistsUniformlyAdaptedLevel : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), LinearIndependent Ω e →
    IsGaloisEquivariantNormFamily N ν e → HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)) → ∃ N' : FiniteIntermediateField L t, N.1 ≤ N'.1 ∧ IsUniformlyAdapted N' ν e

def SiegelLemmaUniform : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ N : FiniteIntermediateField L t, ∃ h : ℝ, ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : NormalizedPlace L t → V → ℝ≥0) (r : ℕ)
    (e : Fin r → V), 0 < r → LinearIndependent Ω e → IsUniformlyAdapted N ν e → HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)) →
      ∃ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 ∧ avgLogCovolume ν (.span Ω (Set.range e)) / r - h ≤ vectorDegree ν v

def RankTwoVectorNearAverage : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), HasGaloisOrthonormalBasis ν W → finrank Ω W = 2 → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ avgLogCovolume ν W / 2 - ε ≤ vectorDegree ν v


def NormScalingInvarianceAll : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  (b : Valuation Ω ℝ≥0), LocalNormProperties Ω V V' b

def ScaledPointStructure : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → MeanValueAxioms L t

def OrthogonalBasisExtension : Prop := OrthogonalBasisExtension2

def VolumeDetStep : Prop := VolumeTransformByDet

def NormComparisonCriterion : Prop := OrthogonalBasisExtension2 → VolumeTransformByDet → CommonOrthogonalBasis

def CommonBasisToSupNorm : Prop := CommonOrthogonalBasis → SupNormOrthogonalizable

def BasisExtensionToQuotient : Prop := OrthogonalBasisExtension2 → QuotientNormOrthogonalizable

def DropRestrictionStep : Prop := OrthogonalBasisExtension2 → VolumeTransformByDet → CommonOrthogonalBasis → QuotientNormOrthogonalizable → DropRestrictionBound

def DropDetBoundStep : Prop := VolumeTransformByDet → CommonOrthogonalBasis → DropLowerBoundByDet

def FiniteLevelExistence : Prop := ExistsGaloisEnlargement

def GaloisActionStep : Prop := GaloisActsOnPoints

def FiniteLevelPlaceCriterion : Prop := FunctionFieldInputs → ExistsGaloisEnlargement → PlaceRealizedByValuation

def PlaceProjectionStep : Prop := FunctionFieldInputs → PlaceRealizedByValuation → ExistsPlaceProjection

def ValueGroupStep : Prop := FunctionFieldInputs → ExistsPlaceProjection → ValueGroupDiscrete

def PlaceValueCriterion : Prop := FunctionFieldInputs → ExistsPlaceProjection → ResidueFieldIsBase

def ConjugacyStep : Prop := FunctionFieldInputs → ExistsGaloisEnlargement → ExistsPlaceProjection → ComparableImpliesConjugate

def CofiniteAndStep : Prop := FunctionFieldInputs → ExistsGaloisEnlargement → ExistsPlaceProjection → ValueGroupDiscrete → CofiniteAnd

def LocallyConstantCompStep : Prop := ExistsGaloisEnlargement → CofiniteAnd → LocallyConstantComp

def CofiniteNotComparableStep : Prop := FunctionFieldInputs → ExistsPlaceProjection → ValueGroupDiscrete → CofiniteNotComparable

def FiniteCoverStep : Prop := FunctionFieldInputs → ExistsGaloisEnlargement → ExistsPlaceProjection → CofiniteFiniteCover

def IntegralFunctionalStep : Prop := FunctionFieldInputs → ExistsGaloisEnlargement → ExistsPlaceProjection → ValueGroupDiscrete → CofiniteFiniteCover → CofiniteNotComparable → FirstMomentIsIntegral

def PlaceSumCriterion : Prop := FunctionFieldInputs → ExistsPlaceProjection → ValueGroupDiscrete → CofiniteNotComparable → FirstMomentIsIntegral → IntegralOfPlaceFunction

def FiniteLevelOrderCriterion : Prop := FunctionFieldInputs → ExistsPlaceProjection → ValueGroupDiscrete → FrameCanonicalFormula

def ProductFormulaCriterion : Prop := FunctionFieldInputs → ExistsGaloisEnlargement → ExistsPlaceProjection → ValueGroupDiscrete → FirstMomentIsIntegral → IntegralOfPlaceFunction → ProductFormula3

def GaloisInvarianceStep : Prop := FunctionFieldInputs → ExistsGaloisEnlargement → ExistsPlaceProjection → ValueGroupDiscrete → GaloisActsOnPoints → ComparableImpliesConjugate → CofiniteFiniteCover → FirstMomentIsIntegral → IntegralOfPlaceFunction → IntegralGaloisInvariant

def PlaceExtensionCriterion : Prop := FunctionFieldInputs → ExistsGaloisEnlargement → ExistsPlaceProjection → ValueGroupDiscrete → ComparableImpliesConjugate → LocalRamificationStructure

def SubspaceRestrictStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts

def BasisDegreeStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis

def LineDegreeStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeOfLine

def DegreeDifferenceStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicDegreeOfBasis → AdelicDegreeDifference

def ProductDegreeStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicDegreeOfBasis → AdelicDegreeOfProduct

def ImageDegreeStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeDifference → AdelicDegreeOfImage

def ImageBoundStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeOfImage → AdelicImageDegreeBound

def SubmodularityStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeOfProduct → AdelicDegreeOfImage → AdelicImageDegreeBound → AdelicDegreeSubmodular

def SlopeExistenceStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeOfLine → ExistsSlopeBound

def LocalBasisChangeStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → LocalBasisChangeInField

def SmallSectionsStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → FunctionFieldInputs → AdelicSubspaceRestricts → AdelicDegreeOfBasis → LocalBasisChangeInField → IndependentSmallSectionsBound

def UniformAdaptationStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis → LocalBasisChangeInField → ExistsUniformlyAdaptedLevel

def SiegelLemmaStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → FunctionFieldInputs → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeOfLine → SiegelLemmaUniform

def RankTwoStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → FunctionFieldInputs → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeOfLine → ExistsUniformlyAdaptedLevel → SiegelLemmaUniform → RankTwoVectorNearAverage

def VectorNearAverageStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeOfLine → AdelicDegreeOfImage → ExistsSlopeBound → AdelicDegreeSubmodular → RankTwoVectorNearAverage → ExistsVectorNearAverage

def BilinearSlopeStep : Prop := NormScalingInvarianceAll → ScaledPointStructure → AdelicSubspaceRestricts → AdelicDegreeOfBasis → AdelicDegreeOfLine → AdelicDegreeOfImage → AdelicImageDegreeBound → ExistsSlopeBound → ExistsVectorNearAverage → SlopeBoundOfBilinear

structure AdelicFoundations : Prop where
  sub : OrthogonalBasisExtension
  init2 : VolumeDetStep
  common : NormComparisonCriterion
  inter : CommonBasisToSupNorm
  reduceStep : BasisExtensionToQuotient
  descend2 : DropRestrictionStep
  levelBound3 : DropDetBoundStep
  level : FiniteLevelExistence
  move : GaloisActionStep
  extend : FiniteLevelPlaceCriterion
  restr : PlaceProjectionStep
  exists_local_uniformizer_pow_factorization : ValueGroupStep
  residue : PlaceValueCriterion
  conj : ConjugacyStep
  both : CofiniteAndStep
  map₂ : LocallyConstantCompStep
  off : CofiniteNotComparableStep
  finite : FiniteCoverStep
  linear2 : IntegralFunctionalStep
  sum : PlaceSumCriterion
  frame : FiniteLevelOrderCriterion
  product : ProductFormulaCriterion
  inv : GaloisInvarianceStep
  components2 : PlaceExtensionCriterion
  setup3 : SubspaceRestrictStep
  normalize2 : BasisDegreeStep
  compare2 : LineDegreeStep
  prodBound : DegreeDifferenceStep
  dProd : ProductDegreeStep
  estimate : ImageDegreeStep
  refineBound : ImageBoundStep
  combine7 : SubmodularityStep
  localize2 : SlopeExistenceStep
  selectData : LocalBasisChangeStep
  transfer9 : SmallSectionsStep
  extend6 : UniformAdaptationStep
  glue3 : SiegelLemmaStep
  assemble8 : RankTwoStep
  conclude : VectorNearAverageStep
  residueKernelDifferential : BilinearSlopeStep

end ArithmeticCore.ValuedFunctionFields
