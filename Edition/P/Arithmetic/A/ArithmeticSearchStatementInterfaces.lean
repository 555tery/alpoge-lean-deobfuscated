/- Reading edition
Defines Jacobian determinants, the valuative general case property, coordinate
certificates and their standardness, and the propositional interfaces linking exceptional
sets, generic realizations and height bounds by discriminant for the arithmetic search.
-/

import P.Arithmetic.C.ComputableDefinabilityFramework
import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial NumberField Module Height StatementData V.SchemeSetting2 V.Vojta

def jacobianDet8 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K) (z : Fin n → K) : K :=
  (Matrix.of fun i j => δ j (z i)).det

def ImportedGeneralCase (K : Type) [Field K] [CharZero K] : Prop := ∀ (n : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K)), 0 < n →
  ∃ (m : ℕ) (f : Fin (n + 1) → K), (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧
    ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, jacobianDet8 δ fun a => z e a}

def prefixField (N : ℕ) (x : ℕ → ℂ) : IntermediateField ℚ ℂ := .adjoin ℚ (x '' Set.Iio N)

def HasDiscriminantHeightBound (c : ℕ → ℕ) (N : ℕ) (x : ℕ → ℂ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* ℂ) (y : Fin N → F),
  (∀ j, i (y j) = x j) → logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ c (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def EffectiveHeightSearch : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∃ P : (ℕ × List SearchProcedure2) × ℕ → Prop, REPred P ∧ ∀ N E,
  (∀ s, P ((N, E), s) → ∀ x, HasAuxiliarySolution E x → HasDiscriminantHeightBound (c s) N x) ∧
    ((∀ x, HasAuxiliarySolution E x → ImportedGeneralCase (prefixField N x)) → ∃ s, P ((N, E), s))

def PairHeightBound (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K),
  P.M + P.r ≤ g → AlgebraicIndependent ℚ (P.x ∘ T) → (∀ b, AlgOfSize2 g (P.x ∘ T) (P.x b)) → (∀ j, Bounded2 g (P.g j)) →
  m + (P.n + 1) ≤ g → (∀ i, QuotOfSize2 g P.x (f i / P.logJacobian2 (P.x ∘ T) ^ m)) → (∃ j, P.g j = 1) →
  (∀ i, P.IsLogForm2 m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y → Exceptional2 (G g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

abbrev Certificate : Type := SearchProcedure2 × List SearchProcedure2 × List SearchProcedure2 × ℕ × List (SearchProcedure2 × SearchProcedure2) × List SearchProcedure2 ×
  List (List (ℕ × List (SearchProcedure2 × List (List ℕ))))

def IsSimpleRootRelation (Q : SearchProcedure2) (a : ℂ) (t : ℕ → ℂ) : Prop := Q.val (prepend a t) = 0 ∧ (Q.partialDerivative 0).val (prepend a t) ≠ 0

namespace Certificate

variable (c : Certificate) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

def coord2 (j : ℕ) : ℂ := (c.2.1.getD j []).val (prepend (1 / c.1.val (selectCoordinates T η)) (selectCoordinates (List.range N) η))

def implicitDerivCoeff (l j : ℕ) : ℂ := 0 - ((c.2.2.1.getD j []).partialDerivative (l + 1)).val (prepend (c.coord2 N T η j) (selectCoordinates T η)) /
  ((c.2.2.1.getD j []).partialDerivative 0).val (prepend (c.coord2 N T η j) (selectCoordinates T η))

def tripleForm (i : ℕ) : ℂ :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (c.coord2 N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (c.coord2 N T η)

def columnMinor (b : ℕ) (I : List ℕ) : ℂ := (Matrix.of fun a l : Fin T.length =>
  (c.implicitDerivCoeff N T η l (I.getD a 0) * c.coord2 N T η b - c.coord2 N T η (I.getD a 0) * c.implicitDerivCoeff N T η l b) /
    c.coord2 N T η b ^ 2).det

def IsValidCertificate : Prop := c.1.val (selectCoordinates T η) ≠ 0 ∧ c.coord2 N T η 0 = 1 ∧ c.2.2.1.length = c.2.1.length ∧
  (∀ j < c.2.1.length, c.coord2 N T η j ≠ 0 ∧ IsSimpleRootRelation (c.2.2.1.getD j []) (c.coord2 N T η j) (selectCoordinates T η)) ∧
  (∀ i < N, η i = 0 ∨ ∃ j < c.2.1.length, η i = c.coord2 N T η j) ∧
  (∀ l < T.length, IsSimpleRootRelation (c.2.2.2.2.2.1.getD l []) (selectCoordinates T η l)
    (selectCoordinates (List.range T.length) fun i => c.tripleForm N T η (i + 1) / c.tripleForm N T η 0)) ∧
  ∀ i < T.length + 1, ∀ b < c.2.1.length, let e := (c.2.2.2.2.2.2.getD i []).getD b (0, [])
    (e.1 + 1) * c.tripleForm N T η i = (e.2.map fun u => u.1.val (fun j => c.coord2 N T η j / c.coord2 N T η b) *
      ((List.range c.2.2.2.1).map fun k => c.columnMinor N T η b (u.2.getD k [])).prod).sum

end Certificate

def PrefixSpecialises (N : ℕ) (η x : ℕ → ℂ) : Prop := Specialises2 (fun i : Fin N => η i) fun i => x i

def IsExceptionalOn (s : ℕ) (T : List ℕ) (x : ℕ → ℂ) : Prop := Exceptional2 s fun l : Fin T.length => x (T.get l)

def AllSubtuplesDependent (s N r : ℕ) (x : ℕ → ℂ) : Prop := ∀ T : List ℕ, T.length = r → (∀ i ∈ T, i < N) → IsExceptionalOn s T x

def HasCoordinateRelations (N : ℕ) (T : List ℕ) (Q : List SearchProcedure2) (x : ℕ → ℂ) : Prop :=
  ∀ i < N, i ∈ T ∨ IsSimpleRootRelation (Q.getD i []) (x i) (selectCoordinates T x)

def CertificateDefinability : Prop := (IsDecidableDiophantine fun (a : (ℕ × List ℕ) × Certificate) η => a.2.IsValidCertificate a.1.1 a.1.2 η) ∧
  IsDecidableDiophantine fun (a : (ℕ × List ℕ) × List SearchProcedure2) η => HasCoordinateRelations a.1.1 a.1.2 a.2 η

def CertificateHeightBound : Prop := ∃ σ : List ℕ × Certificate → ℕ, Computable σ ∧ ∀ G : ℕ → ℕ, PairHeightBound G → ∀ N T c η x s,
  (∀ i ∈ T, i < N) → SelectedAlgebraicIndependent T η → Certificate.IsValidCertificate c N T η → PrefixSpecialises N η x → σ (T, c) ≤ s →
    IsExceptionalOn (G s + s) T x ∨ HasDiscriminantHeightBound (fun d => d * G (s + d)) N x

def RegularJacobianModelExists : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K))
  (η : Fin N → K), 0 < n → IntermediateField.adjoin ℚ (Set.range η) = ⊤ → ImportedGeneralCase K →
    ∃ (M m : ℕ) (x : Fin (M + 1) → K) (f : Fin (n + 1) → K), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ (∀ i, η i = 0 ∨ ∃ j, η i = x j) ∧
      (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧ ∀ i b,
        f i ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
          (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, jacobianDet8 δ fun a => x (I e a) / x b)

def DualBasisAndAlgebraicRelations : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis ℚ t →
  (∃ δ : Basis (Fin n) K (Derivation ℚ K K), ∀ l a, δ l (t a) = if l = a then 1 else 0) ∧ ∀ a : K, ∃ Q : SearchProcedure2,
    Q.val (prepend a ((List.ofFn t).getD · 0)) = 0 ∧ (Q.partialDerivative 0).val (prepend a ((List.ofFn t).getD · 0)) ≠ 0

def CertificateExistence2 : Prop := ∀ N T Q η, T ≠ [] → (∀ i ∈ T, i < N) → SelectedAlgebraicIndependent T η → HasCoordinateRelations N T Q η → ImportedGeneralCase (prefixField N η) →
  ∃ c : Certificate, c.IsValidCertificate N T η

def GenericRealizationExists : Prop := ∀ N T Q x, T.Nodup → (∀ i ∈ T, i < N) → HasCoordinateRelations N T Q x →
  ∃ η, SelectedAlgebraicIndependent T η ∧ HasCoordinateRelations N T Q η ∧ PrefixSpecialises N η x

def FiniteSpecialisationClasses : Prop := ∀ N T Q, (∀ i ∈ T, i < N) →
  (∃ Z : Finset (ℕ → ℂ), ∀ η, SelectedAlgebraicIndependent T η → HasCoordinateRelations N T Q η → ∃ ζ ∈ Z, PrefixSpecialises N η ζ ∧ PrefixSpecialises N ζ η) ∧
    ∀ η x, SelectedAlgebraicIndependent T x → HasCoordinateRelations N T Q η → PrefixSpecialises N η x → ∃ σ : ℂ →+* ℂ, ∀ i < N, σ (η i) = x i

def ComputableCoordinateRelationSearch : Prop := ∃ l : (ℕ × ℕ) × ℕ → List (List SearchProcedure2), Computable l ∧ ∀ s N T x, (∀ i ∈ T, i < N) →
  AllSubtuplesDependent s N (T.length + 1) x → IsExceptionalOn (s * s + s + 1) T x ∨ T.Nodup ∧ ∃ Q ∈ l ((N, T.length), s), HasCoordinateRelations N T Q x

def SingleCoordinateHeightBound : Prop := ∀ s N x, AllSubtuplesDependent s N 1 x → HasDiscriminantHeightBound (fun d => d * (N * (s + 1))) N x

def EnumerableHeightOrDependenceCriterion : Prop := ∃ P : ((ℕ × List SearchProcedure2) × List ℕ × List SearchProcedure2) × ℕ → Prop, REPred P ∧ ∀ N E T Q, (∀ i ∈ T, i < N) →
  (∀ s, P (((N, E), T, Q), s) → ∀ G : ℕ → ℕ, PairHeightBound G → T.Nodup → ∀ x, HasAuxiliarySolution E x → HasCoordinateRelations N T Q x →
    IsExceptionalOn (G s + s) T x ∨ HasDiscriminantHeightBound (fun d => d * G (s + d)) N x) ∧
  (T ≠ [] → (∀ x, HasAuxiliarySolution E x → ImportedGeneralCase (prefixField N x)) → ∃ s₀, ∀ s, s₀ ≤ s → P (((N, E), T, Q), s))

def GeneralCaseTransfer : Prop := (∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg2 k K n → (0 < n → HasValuativeForms k K n) → ImportedGeneralCase K) ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L], K ≃+* L → ImportedGeneralCase K → ImportedGeneralCase L

def HyperbolicGeneralCase : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S Δ : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N) (e : ℕ) (h : MvPolynomial (Fin N) k), Hyperbolic2.importedHyperbolicModulo S Δ → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → h.IsHomogeneous e → (∀ x ∈ Δ, aeval x h = 0) → aeval y h ≠ 0 →
      ImportedGeneralCase (IntermediateField.adjoin k (Set.range y))

def CertificateDefinabilityStep : Prop := PolyFamilyClosure → DiophantineRelationClosure → DefinableFunctionClosure → CertificateDefinability

def CertificateHeightBoundStep : Prop := SignedPolynomialCorrectness → PolynomialBoundProperties → PolyFamilyClosure → PairLogFormCriterion → DualBasisAndAlgebraicRelations → CertificateHeightBound

def RegularFormsToModelStep : Prop := PluriFormEvaluation → ModelRegularForms → RegularJacobianModelExists

def DualBasisAndRelationsStep : Prop := SignedPolynomialCorrectness → RationalDerivationBasis → DualBasisAndAlgebraicRelations

def CertificateExistenceStep : Prop := SignedPolynomialCorrectness → DualBasisAndAlgebraicRelations → RegularJacobianModelExists → CertificateExistence2

def RealizationExistenceStep : Prop := SignedPolynomialCorrectness → GenericRealizationExists

def FiniteSpecialisationClassesStep : Prop := SignedPolynomialCorrectness → FiniteSpecialisationClasses

def CoordinateRelationSearchStep : Prop := SignedPolynomialCorrectness → PolynomialBoundProperties → PolyFamilyClosure → REPredClosure → ComputableCoordinateRelationSearch

def UnimodularSectorStep : Prop := SignedPolynomialCorrectness → PolynomialBoundProperties → PolyFamilyClosure → REPredClosure → DiophantineRelationClosure → DefinableFunctionClosure → CommonDenominatorBound2 →
  EmptinessSemidecidable → CertificateDefinability → CertificateHeightBound → CertificateExistence2 → GenericRealizationExists → FiniteSpecialisationClasses → EnumerableHeightOrDependenceCriterion

def HeightSearchAssemblyStep : Prop := (∃ G, Computable G ∧ Monotone G ∧ PairHeightBound G) → PolynomialBoundProperties → REPredClosure → ComputableCoordinateRelationSearch →
  SingleCoordinateHeightBound → EnumerableHeightOrDependenceCriterion → EffectiveHeightSearch

def GeneralCaseTransferStep : Prop := TrdegOverRational → RationalDerivationBasis → PluriFormEvaluation → GeneralCaseTransfer

def HyperbolicGeneralCaseStep : Prop := Hyperbolic2.ValuativeFormsOfChainSeparation → GeneralCaseTransfer → HyperbolicGeneralCase

end ArithmeticCore.SearchHeights2
