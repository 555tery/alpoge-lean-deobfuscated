/- Reading edition
Packages axioms for averaging functions over scaled valuations, including linearity,
finiteness, Galois invariance and residue behaviour, together with norm and degree axioms
into a single combined hypothesis structure.
-/

import P.Arithmetic.A.AveragedVolumesOverScaledPoints
import P.Arithmetic.P.PlacesDivisorsAndFramesOfFunctionFields

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField Module
open scoped NNReal

structure LocalNormProperties (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0) : Prop where
  sub : ∀ (ν : V → ℝ≥0) W W', HasOrthogonalBasis b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      IsOrthonormal2 b ν (Fin.append e e')
  change2 : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), IsOrthonormal2 b ν e →
    determinantNorm Ω ν (fun i => ∑ j, g i j • e j) = b g.det
  common : ∀ (ν ν' : V → ℝ≥0) W, HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ IsOrthonormal2 b ν e ∧ IsOrthonormal2 b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, size2 (b (c i))
  inter : ∀ (ν ν' : V → ℝ≥0) W, HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W → HasOrthogonalBasis b (ν ⊔ ν') W
  quotient2 : ∀ (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') W, HasOrthogonalBasis b ν W → HasOrthogonalBasis b (quotientNorm2 ν f W) (W.map f) ∧
    ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = quotientNorm2 ν f W y
  comparison10 : ∀ (ν ν' : V → ℝ≥0) W W' (c : ℝ≥0), HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * size2 c ≤ drop ν ν' W'
  linearForms2 : ∀ (ν ν' : V → ℝ≥0) W (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, size2 (c j) - size2 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure MeanValueAxioms : Prop where
  linear2 : IsPlaceAverage (mean2 (L := L) (t := t))
  map₂ : ∀ (f : ℝ → ℝ → ℝ) (φ ψ : NormalizedPlace L t → ℝ), f 0 0 = 0 → IsAdmissiblePlaceFunction φ → IsAdmissiblePlaceFunction ψ → IsAdmissiblePlaceFunction fun b => f (φ b) (ψ b)
  both : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b
  off : ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), AlmostEverywhereOnPlaces fun b' => ¬NormalizedPlace.MutuallyComparable N b b'
  finite : ∀ (N : FiniteIntermediateField L t) (p : NormalizedPlace L t → Prop), AlmostEverywhereOnPlaces p →
    ∃ s : Finset (NormalizedPlace L t), ∀ b, p b ∨ ∃ b' ∈ s, NormalizedPlace.MutuallyComparable N b b'
  product : ∀ a : Ω, a ≠ 0 → IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (b.1 a)) ∧ mean2 (fun b : NormalizedPlace L t => size2 (b.1 a)) = 0
  move : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : NormalizedPlace L t), ∃ b', b.IsPullbackBy γ b'
  conj : ∀ (N : FiniteIntermediateField L t) (b b' : NormalizedPlace L t), NormalizedPlace.MutuallyComparable N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.IsPullbackBy γ b'
  inv : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : NormalizedPlace L t → ℝ), IsAdmissiblePlaceFunction φ → (∀ b b', b.IsPullbackBy γ b' → ψ b = φ b') →
    IsAdmissiblePlaceFunction ψ ∧ mean2 ψ = mean2 φ
  residue : ∀ (b : NormalizedPlace L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1
  exists_local_uniformizer_pow_factorization : ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), 0 < b.positiveOrderInf N ∧ (∃ w ∈ N.1, size2 (b.1 w) = b.positiveOrderInf N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, size2 (b.1 a) = n * b.positiveOrderInf N
  level : ∀ (N : FiniteIntermediateField L t) (s : Finset Ω), ∃ N' : FiniteIntermediateField L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧ IsGalois L⟮t⟯ N'.1
  slot_optional_label_card_le : ∀ N : FiniteIntermediateField L t, IsCurveFunctionField L N.1 ∧ ∃ π : NormalizedPlace L t → Place5 L N.1, Function.Surjective π ∧
    (∀ b b', π b = π b' ↔ NormalizedPlace.MutuallyComparable N b b') ∧ (∀ b (a : N.1), size2 (b.1 a) = (π b).order3 a * b.positiveOrderInf N) ∧
    (∀ ψ : Place5 L N.1 →₀ ℝ, IsAdmissiblePlaceFunction (fun b => ψ (π b) * b.positiveOrderInf N) ∧
      mean2 (fun b => ψ (π b) * b.positiveOrderInf N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1) ∧
    ∀ X : Frame L N.1, (X.x : Ω) = t → ∀ b, X.K (π b) * b.positiveOrderInf N = 1 - b.positiveOrderInf N + 2 * min 0 (size2 (b.1 t))
  components2 : ∀ (N N' : FiniteIntermediateField L t) (b : NormalizedPlace L t) (w : Ω), w ∈ N.1 → size2 (b.1 w) = b.positiveOrderInf N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.IsPullbackBy γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧ (∀ a ∈ N'.1, ∃ n : ℤ, size2 (b.1 a) = n * size2 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.IsPullbackBy γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

structure AdelicNormProperties (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    [AddCommGroup V''] [Module Ω V''] : Prop where
  sub : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) W W', HasGaloisOrthonormalBasis ν W → W' ≤ W → HasGaloisOrthonormalBasis ν W'
  basis : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → IsAdmissiblePlaceFunction (fun b => size2 (determinantNorm Ω (ν b) e)) ∧
      avgLogCovolume ν (.span Ω (Set.range e)) = mean2 (fun b => size2 (determinantNorm Ω (ν b) e)) ∧ (∃ N, IsGaloisEquivariantNormFamily N ν e) ∧
        AlmostEverywhereOnPlaces fun b => IsOrthonormal2 b.1 (ν b) e
  line : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) W v, HasGaloisOrthonormalBasis ν W → v ∈ W → v ≠ 0 →
    IsAdmissiblePlaceFunction (fun b => size2 (ν b v)) ∧ avgLogCovolume ν (Ω ∙ v) = vectorDegree ν v
  drop_eq : ∀ (ν ν' : NormalizedPlace L t → V → ℝ≥0) W, HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' W →
    IsAdmissiblePlaceFunction (fun b => drop (ν b) (ν' b) W) ∧ avgLogCovolume ν W - avgLogCovolume ν' W = mean2 fun b => drop (ν b) (ν' b) W
  shift_div_gen_eq : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (f : V →ₗ[Ω] V') W, HasGaloisOrthonormalBasis ν W →
    HasGaloisOrthonormalBasis (fun b => quotientNorm2 (ν b) f W) (W.map f) ∧
      avgLogCovolume (fun b => quotientNorm2 (ν b) f W) (W.map f) = avgLogCovolume ν W - avgLogCovolume ν (W ⊓ LinearMap.ker f)
  map_le : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') W (φ : NormalizedPlace L t → ℝ≥0),
    HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' (W.map f) → (∀ b, 0 < φ b) → IsAdmissiblePlaceFunction (fun b => size2 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      avgLogCovolume ν W - avgLogCovolume ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * mean2 (fun b => size2 (φ b)) ≤ avgLogCovolume ν' (W.map f)
  stacked_rank_le_of_commuting_square : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) A B, HasGaloisOrthonormalBasis ν (A ⊔ B) → avgLogCovolume ν A + avgLogCovolume ν B ≤ avgLogCovolume ν (A ⊔ B) + avgLogCovolume ν (A ⊓ B)
  prod : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) W W', HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' W' →
    HasGaloisOrthonormalBasis (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      avgLogCovolume (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = avgLogCovolume ν W + avgLogCovolume ν' W'
  small : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) W (ε : ℝ), HasGaloisOrthonormalBasis ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ avgLogCovolume ν W / finrank Ω W - ε ≤ vectorDegree ν v
  bounded : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) W, HasGaloisOrthonormalBasis ν W → ∃ a, IsSlopeBounded ν W a
  tensor : ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (extendedNorm : NormalizedPlace L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') W W' a a', HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' W' → HasGaloisOrthonormalBasis extendedNorm (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', extendedNorm b (f v v') ≤ ν b v * ν' b v') → IsSlopeBounded ν W a → IsSlopeBounded ν' W' a' →
      IsSlopeBounded extendedNorm (Submodule.map₂ f W W') (a + a')
  exists_bounded_basis2 : ∀ (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : NormalizedPlace L t),
    LinearIndependent Ω e → IsGaloisEquivariantNormFamily N ν e → HasOrthogonalBasis b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        IsOrthonormal2 b.1 (ν b) fun i => c i • ∑ j, g i j • e j
  sections : ∀ (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → IsGaloisEquivariantNormFamily N ν e → HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * avgLogCovolume ν (.span Ω (Set.range e))

structure NormMeanDegreeAxioms : Prop where
  norm : ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0), LocalNormProperties Ω V V' b
  mean : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → MeanValueAxioms L t
  degree : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ (V V' V'' : Type)
    [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V''] [Module Ω V''],
      AdelicNormProperties L t V V' V''

end ArithmeticCore.ValuedFunctionFields
