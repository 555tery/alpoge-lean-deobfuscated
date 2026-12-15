/- Reading edition
Defines quantitative conditions on curve models, bases, specializations and auxiliary
forms, together with statements bounding exceptional points and constructing models of
controlled height.
-/

module
public import P.Consequences.U.UniformCurvePointCountSpecifications
public import P.Consequences.A.AsymptoticRestrictionStatements
public import P.Consequences.C.CurveSpecializationAndHeightReductions
public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds Finset

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

open Classical in
def residueValue (O : points2 F K) (f : K) : F := if h : f ∈ O.1 then (O.2.2 f h).choose else 0

def DegreeCompatible (F : Type) [Field F] [NumberField F] [Algebra F K] (t y : K) (g : ℕ) (H : ℝ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ DegreeLe2 A g ∧ B.natDegree ≤ g ∧ (∀ i j, ht ((A.coeff i).coeff j) ≤ H) ∧
    (∀ j, ht (B.coeff j) ≤ H) ∧ aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

structure BoundedSmoothModel (𝓑 : IntegralBasisData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where
  saturated_of_lift_base : IsCurveFunctionField F K
  model : importedIsModel P 𝓑.t y
  degree : DegreeLe2 P g
  height_le : height2 P ≤ H
  smooth : 𝓑.Smooth2
  integral : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l
  integral_inv : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)
  card_le : Fintype.card 𝓑.Index2 ≤ g
  hSuccDegreeLePow : ∀ l, 𝓑.d l ≤ g
  basis : ∀ l, DegreeCompatible F 𝓑.t y g H (𝓑.ω l) ∧ DegreeCompatible F 𝓑.t y g H (𝓑.dual l)
  table : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H

def IsGoodPoint (𝓑 : IntegralBasisData F K) (y : K) (H : ℝ) (O : points2 F K) : Prop := (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (residueValue O 𝓑.t) ≠ 0 ∧
  ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1 ∧ ht (residueValue O f) ≤ H

def IsAdmissiblePointFamily (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) : Prop :=
  Function.Injective (fun j => residueValue (q j) 𝓑.t) ∧ (∀ j, ∀ e ≤ Fintype.card 𝓑.Index2, residueValue (q j) 𝓑.t ≠ (e : ℕ)) ∧
    (Matrix.of fun j b => residueValue (q j) (𝓑.s b)).det ≠ 0

structure CompatibleSpecialization {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : IndependentCurveCopies D ι)
    (z : RationalPoint2 P.L F)
    (O : ι → points2 F K) : Prop where
  mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = residueValue (O i) f
  const : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c
  bounded_images_form_sublattice : ∀ i, ∀ a ∈ z.A, P.pd i a ∈ z.A
  inv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A

def projectiveForm2 {L A : Type} [Field L] (z : RationalPoint2 L F) (H : MvPolynomial A L) : MvPolynomial A F :=
  ∑ β ∈ H.support, MvPolynomial.monomial β (z.val (H.coeff β))

structure SpecializationRestrictions (𝓑 : IntegralBasisData F K) (q : 𝓑.Index2 → points2 F K) {M : Type}
    [DecidableEq M] (x : M → points2 F K)
    (Γ : Finset K) {L : ℕ} (S : LeveledWeightedFiltration F M L) : Prop where
  deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ L → residueValue (x i) (𝓑.D^[j] f) ∈ S.V (Pi.single i (j : ℤ)) 1 0
  diff : ∀ i (c : F), (∃ l ≠ i, c = residueValue (x l) 𝓑.t) ∨ (∃ j, c = residueValue (q j) 𝓑.t) ∨
    (∃ e ≤ Fintype.card 𝓑.Index2, c = (e : ℕ)) → residueValue (x i) 𝓑.t ≠ c ∧ (residueValue (x i) 𝓑.t - c)⁻¹ ∈ S.V (Pi.single i 1) 0 0
end Defs

variable (G : ℕ → ℕ)

def modelDegreeBound (g : ℕ) : ℕ := 12 * g ^ 3

def FunctionArithmeticAndValueBounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K)
  (D : Derivation F K K) (g : ℕ) (H : ℝ), importedIsModel P t y → D t = 1 → DegreeLe2 P g → height2 P ≤ H →
    {O : points2 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G g ∧
    ∀ a b, DegreeCompatible F t y g H a → DegreeCompatible F t y g H b →
      (∀ f, f = a + b ∨ f = a * b ∨ f = a⁻¹ ∨ f = D a → DegreeCompatible F t y (G g) (G g * (1 + H)) f) ∧
      (a ≠ 0 → {O : points2 F K | residueValue O a = 0 ∨
        G g * (1 + H + ht (residueValue O t) + ht (residueValue O y)) < ht (residueValue O a)}.encard ≤ G g) ∧
      (D a ≠ 0 → {O : points2 F K | G g * (1 + H + ht (residueValue O a)) < ht (residueValue O b)}.encard ≤ G g)

def SizedBasisExistence : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K)
  (g : ℕ) (H : ℝ), IsCurveFunctionField F K → importedIsModel P₀ t₀ y₀ → DegreeLe2 P₀ g → height2 P₀ ≤ H →
    ∃ (𝓑 : IntegralBasisData F K) (P : F[X][X]) (y : K), BoundedSmoothModel 𝓑 P y (G g) (G g * (1 + H)) ∧
      DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) t₀ ∧ DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) y₀

def LocalAuxiliaryFunctionBounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), BoundedSmoothModel 𝓑 P y g H → ∃ (Ξ : Finset K) (S : Finset F), Ξ.card + S.card ≤ G g ∧
    (∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) u) ∧ (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G g * (1 + H)) ∧
    ∀ (O : points2 F K) (H' : ℝ), IsGoodPoint 𝓑 y H' O → (∀ u ∈ Ξ, residueValue O u ≠ 0) → ∀ w : AbsoluteValue F ℝ,
      (∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ u ∈ Ξ, ∀ a,
        IsLocallyBounded w (G g) (residueValue O (𝓑.s a)) (ν ^ G g * w (residueValue O (𝓑.D u / u)))) ∧
      (IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ u ∈ Ξ, w (residueValue O u) = 1 ∧ ∀ a b,
        w (residueValue O (𝓑.s a)) ≤ w (residueValue O (𝓑.D u)) ∧
          w (residueValue O (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a))) ≤ w (residueValue O (𝓑.D u)) ^ 3)

def CompatibleSpecializationExistence : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (D : Derivation F K K)
  (ι : Type) [Fintype ι] [DecidableEq ι] (P : IndependentCurveCopies D ι) (O : ι → points2 F K), (∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) →
    ∃ z, CompatibleSpecialization P z O

def SpecializedFormsCommonZero : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K) (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty))
  (z : RationalPoint2 P.L F), BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) →
      IsAdmissiblePointFamily 𝓑 q → CompatibleSpecialization P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.Index2 → AlgebraicClosure F, (∀ e ≤ Fintype.card 𝓑.Index2, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      MvPolynomial.aeval v (projectiveForm2 z (taylorHankelDet P e D)) = 0) → v = 0

def SpecializedFormCoefficientHeight : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (𝓑 : IntegralBasisData F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K) (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty))
  (z : RationalPoint2 P.L F), BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) →
      IsAdmissiblePointFamily 𝓑 q → CompatibleSpecialization P z (Sum.elim q Empty.elim) →
    ∀ e ≤ Fintype.card 𝓑.Index2, ∀ D β, ht ((projectiveForm2 z (taylorHankelDet P e D)).coeff β) ≤ G (g + D) * (1 + H)

def SubstitutedFormRestrictions : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.Index2 → points2 F K) (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty))
  (z : RationalPoint2 P.L F), BoundedSmoothModel 𝓑 P₀ y g H → (∀ j, IsGoodPoint 𝓑 y H (q j)) →
      IsAdmissiblePointFamily 𝓑 q → CompatibleSpecialization P z (Sum.elim q Empty.elim) →
    ∃ Γ : Finset K, Γ.card ≤ G g ∧ (∀ f ∈ Γ, DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → points2 F K) (k D L : ℕ) (S : LeveledWeightedFiltration F M L),
        Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D → 4 * D ≤ L → SpecializationRestrictions 𝓑 q x Γ S →
          ∀ e ≤ Fintype.card 𝓑.Index2, ∀ β : M →₀ ℕ,
            (segmentPoint (fun i a => residueValue (x i) (𝓑.s a)) (projectiveForm2 z (taylorHankelDet P e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D))

def PointSelectionWithErrorBound : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), DenseRelativeHeightBound N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t y : K) (D : Derivation F K K)
    (g g' : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M] [Fintype φ] [DecidableEq A] [DecidableEq M]
    (P : IndependentCurveCopies D (A ⊕ M)) (q : A → points2 F K) (Φ : φ → K) (𝒰 : Finset P.L) (S : Finset F) (T : Set (points2 F K)),
    importedIsModel P₀ t y → D t = 1 → DegreeLe2 P₀ g → height2 P₀ ≤ H → (∀ j, ∀ f ∈ (q j).1, D f ∈ (q j).1) →
    Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, DegreeCompatible F t y g H (Φ f)) →
    (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize2 g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    G g ≤ g' → Q g' (finrank ℚ F) → G (g + N g') < T.encard →
      ∃ (x : M → points2 F K) (z : RationalPoint2 P.L F), (∀ i, x i ∈ T ∧ (∀ f, Φ f ∈ (x i).1) ∧ ∀ f ∈ (x i).1, D f ∈ (x i).1) ∧
        CompatibleSpecialization P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, z.val u ≠ 0) ∧ ∀ Ξ : M → Finset P.L, Basic2 (P.pd ∘ Sum.inr) Ξ →
          (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) →
            Small2 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ
              (G g * (1 + H + ∑ i, (ht (residueValue (x i) t) + ht (residueValue (x i) y))) / (g' + 1) +
                max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)))

def AuxiliaryRatioHeightBounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.Index2 → points2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2), BoundedSmoothModel 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, IsGoodPoint 𝓑 y H (q b)) → IsAdmissiblePointFamily 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ targetFiltration : M → Finset P.L) (B : Set (points2 F K)),
      n + 𝒰.card + S.card ≤ G (g + k) ∧ (∀ f, DegreeCompatible F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize2 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G (g + k) * (1 + H)) ∧ Basic2 (P.pd ∘ Sum.inr) Ξ ∧ Basic2 (P.pd ∘ Sum.inr) targetFiltration ∧
      (∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ targetFiltration i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) ∧ B.encard ≤ G g ∧
      ∀ (x : M → points2 F K) (z : RationalPoint2 P.L F) (E : ℝ), 0 ≤ E → (∀ i, x i ∉ B ∧ IsGoodPoint 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        CompatibleSpecialization P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        Small2 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E →
        Small2 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) targetFiltration E →
          (∀ i, ht (residueValue (x i) 𝓑.t) ≤ G g * (1 + H₀ + E + H / (k + 1)) + G (g + k)) ∧
          (Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (normalizedEvaluation P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (normalizedEvaluation P j a₀ i) ≠ 0 ∧ z.val (normalizedFactor2 P j o a₀ a₁ i) ≠ 0 ∧
            (∀ a, ht (z.val (ratio_const_of_sq_eq P j o a₀ a i)) ≤ G g * (E + H / (k + 1)) + G (g + k)) ∧
            ∀ i' ∉ insert o (Set.range j), (i ≠ i' → z.val (ratio_const_of_sq_eq P j o a₀ a₁ i) ≠
                z.val (ratio_const_of_sq_eq P j o a₀ a₁ i')) ∧
              ht (z.val (normalizedFactor2 P j o a₀ a₁ i) / z.val (normalizedFactor2 P j o a₀ a₁ i')) ≤ G g *
                  (E + H / (k + 1)) + G (g + k)

def BoundedModelFromRatios : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K) (y : K)
  (H B : ℝ) (q : 𝓑.Index2 → points2 F K) (M : Type) [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M))
  (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2) (x : M → points2 F K) (z : RationalPoint2 P.L F), IsCurveFunctionField F K → 𝓑.Smooth2 →
    o ∉ Set.range j → genus2 F K + 2 * modelDegreeBound (genus2 F K) ^ 2 + 2 ≤ Fintype.card M → (∀ i, IsGoodPoint 𝓑 y H (x i)) →
    CompatibleSpecialization P z (Sum.elim q x) → (Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b)).det ≠ 0 →
    (∀ a, z.val (normalizedEvaluation P j a o) ≠ 0) →
    (∀ i ∉ insert o (Set.range j), z.val (normalizedEvaluation P j a₀ i) ≠ 0 ∧ z.val (normalizedFactor2 P j o a₀ a₁ i) ≠ 0 ∧
      (∀ a, ht (z.val (ratio_const_of_sq_eq P j o a₀ a i)) ≤ B) ∧ ∀ i' ∉ insert o (Set.range j),
        (i ≠ i' → z.val (ratio_const_of_sq_eq P j o a₀ a₁ i) ≠ z.val (ratio_const_of_sq_eq P j o a₀ a₁ i')) ∧
          ht (z.val (normalizedFactor2 P j o a₀ a₁ i) / z.val (normalizedFactor2 P j o a₀ a₁ i')) ≤ B) →
      ∃ (P' : F[X][X]) (t' y' : K), importedIsModel P' t' y' ∧ DegreeLe2 P' (modelDegreeBound (genus2 F K)) ∧
        height2 P' ≤ G (genus2 F K) * (1 + B)

def LargeHeightPointCountBound : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), DenseRelativeHeightBound N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g g' : ℕ), IsCurveFunctionField F K →
    2 ≤ genus2 F K → importedIsModel P t y → DegreeLe2 P g → G g ≤ g' → Q g' (finrank ℚ F) →
      {O : points2 F K | G g * (1 + height2 P + max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|))) <
        ht (residueValue O t) + ht (residueValue O y)}.encard ≤ G (g + N g')

def SmallModelAndPointExistence : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), DenseRelativeHeightBound N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g k g' : ℕ) (H E : ℝ)
    (T : Set (points2 F K)), IsCurveFunctionField F K → 2 ≤ genus2 F K → importedIsModel P t y → DegreeLe2 P g → height2 P ≤ H →
    (∀ O ∈ T, ht (residueValue O t) ≤ H) → G (g + k) ≤ g' → Q g' (finrank ℚ F) → G (g + k + N g') < T.encard →
    H / (k + 1) + G g * max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + G (g + k) ≤ E →
      (∃ (P' : F[X][X]) (t' y' : K), importedIsModel P' t' y' ∧ DegreeLe2 P' (modelDegreeBound (genus2 F K)) ∧ height2 P' ≤ E) ∧
        ∃ O ∈ T, ht (residueValue O t) + ht (residueValue O y) ≤ G g * height2 P + E

end ArithmeticResults.Curves2
