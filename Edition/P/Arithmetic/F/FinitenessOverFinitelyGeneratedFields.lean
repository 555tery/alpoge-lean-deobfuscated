/- Reading edition
Defines valuative integrality and combines local height estimates with specialization
finiteness to derive finite ratio images, a density obstruction and finiteness on a
projective open subset.
-/

import P.Arithmetic.W.WeightedDifferentialsAndHeightStatements

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def WeightedEquationSystem.IsValuativelyIntegral {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : Prop := ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) →
  (∃ l, 1 ≤ O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j)) ∨ ∃ x, O.valuation x < 1 ∧
    ∀ l, O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

def FiniteIntegralRatioImage : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), (⊤ : IntermediateField ℚ k).FG → Δ.HasIndependentRegularPowers m τ f → c ≠ 0 →
  (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {v : Fin p → F | ∃ y, IsPointOf2 Y y ∧ aeval y G ≠ 0 ∧ Δ.IsValuativelyIntegral T y ∧
          ∀ i, v i * aeval y (q 0) = aeval y (q i.succ)}.Finite

def FinitelyGeneratedDensityObstruction : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : ImportedProjVariety k) (F : Type) [Field F]
  [Algebra k F] [FiniteDimensional k F], (⊤ : IntermediateField ℚ k).FG → ¬ V.PointsNotDense2 F →
    NoIndependentRegularPowers k V.functionField2

def FiniteOpenPointsOfValuativeForms : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : ImportedProjVariety k) (n : ℕ),
  0 < n → (⊤ : IntermediateField ℚ k).FG → HasValuativeForms k V.functionField2 n →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ G ∉ V.ideal ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {x : Projectivization F (Fin (V.M + 1) → F) | V.IsPoint2 x.rep ∧ aeval x.rep G ≠ 0}.Finite

def LocalJacobianData : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.HasIndependentRegularPowers m τ f →
  AlgebraicIndependent k τ ∧ (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation k K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧ logJacobian4 D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / logJacobian4 D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.IsLocalEquationValue O j x ∧ y = x ^ Δ.weight j))

def WeightedEquationSystem.IsGeometricallyGood {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y) {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F)
    (w : FinitePlace F) : Prop := ∀ j b l, aeval Y.x (Δ.eqn j l) ≠ 0 →
  (∀ i, Y.x i / Y.x b ∈ z.A ∧ w (z.val (Y.x i / Y.x b)) ≤ 1) →
  (∀ l', aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) ∈ z.A ∧
    w (z.val (aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l))) ≤ 1) →
  aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j ∈ z.A → w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 →
    w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def IsPlaceOn {F : Type} [Field F] (z : RationalPoint2 K F) (G : Finset K) : Prop :=
  ∀ a ∈ G, a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)

def SpecializedJacobianComparison : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.HasIndependentRegularPowers m τ f →
  ∃ (D : Fin p → Derivation k K K) (r : ℕ) (u : Fin r → Fin p → K) (G G₀ : Finset K) (S : Finset k) (C : ℝ),
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ (∀ β, logJacobian4 D (u β) ≠ 0 ∧ ∀ i, u β i ∈ G₀) ∧
    (∀ a ∈ G₀, a ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F) (T : Finset F), IsPlaceOn z G → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.IsGeometricallyGood z w) → ∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * placeLogSum (fun β => z.val (logJacobian4 D (u β))) (fun β i => z.val (u β i)) a b +
          C * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + ∑ c ∈ T, logHeight₁ c)

def AlgebraicSpecializationHeightBound : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (g : ι → K) (G₀ : Finset K),
  (∀ a ∈ G₀, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) a) → ∃ (h : MvPolynomial ι ℤ) (C : ℝ),
    aeval g h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F), (∀ i, g i ∈ z.A) → (aeval g h)⁻¹ ∈ z.A →
      ∀ a ∈ insert (aeval g h)⁻¹ (G₀ : Set K), a ∈ z.A →
        logHeight₁ (z.val a) ≤ C * (finrank ℚ F + ∑ i, logHeight₁ (z.val (g i)))

def SpecializationHeightBound4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m r : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (t : Fin r → k), (⊤ : IntermediateField ℚ k).FG →
  IsTranscendenceBasis ℚ t → Δ.HasIndependentRegularPowers m τ f → ∃ G G₀ : Finset K, (∀ i, f i / f 0 ∈ G₀) ∧ ∀ d, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F) (T : Finset F), finrank ℚ F = d → IsPlaceOn z G →
      (∀ a ∈ G₀, a ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) → (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.IsGeometricallyGood z w) →
        ∀ a ∈ G₀, logHeight₁ (z.val a) ≤ C * (1 + Real.log |(discr F : ℝ)| +
          ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + ∑ c ∈ T, logHeight₁ c)

def IsFieldPlace {F E : Type} [Field F] [Field E] (π : RationalPoint2 F E) : Prop := ∀ a, a ∈ π.A ∨ (a⁻¹ ∈ π.A ∧ π.val a⁻¹ = 0)

def SimpleRootSpecializationLift : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (r : ℕ) (t : Fin r → F)
  (θ : F) (P : Polynomial (MvPolynomial (Fin r) ℚ)) (t₀ : Fin r → ℚ) (alpha6 : E), AlgebraicIndependent ℚ t →
  IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤ → P.Monic → Irreducible P →
  P.eval₂ (aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0 →
  Polynomial.aeval alpha6 (P.map (eval t₀)) = 0 → Polynomial.aeval alpha6 (P.map (eval t₀)).derivative ≠ 0 →
    ∃ π : RationalPoint2 F E, IsFieldPlace π ∧ θ ∈ π.A ∧ π.val θ = alpha6 ∧ ∀ i, t i ∈ π.A ∧ π.val (t i) = t₀ i

def BoundedRationalFunctionFiniteness : Prop := ∀ (r : ℕ) (ι : Type) [Finite ι] (h : MvPolynomial (Fin r) ℚ) (C : ℝ), h ≠ 0 →
  {c : ι → FractionRing (MvPolynomial (Fin r) ℚ) | ∀ (a : ι → MvPolynomial (Fin r) ℚ) (b : MvPolynomial (Fin r) ℚ)
    (t₀ : Fin r → ℤ), (∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i)) → eval (fun j => (t₀ j : ℚ)) (h * b) ≠ 0 →
      ∀ i, logHeight₁ (eval (fun j => (t₀ j : ℚ)) (a i) / eval (fun j => (t₀ j : ℚ)) b) ≤
        C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))}.Finite

def BoundedSpecializationFiniteness : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (r : ℕ) (t : Fin r → F)
  (C : ℕ → ℝ), (⊤ : IntermediateField ℚ F).FG → IsTranscendenceBasis ℚ t →
  {σ : ι → F | ∀ (E : Type) [Field E] [NumberField E] (π : RationalPoint2 F E), IsFieldPlace π → (∀ j, t j ∈ π.A) → (∀ i, σ i ∈ π.A) →
    ∀ i, logHeight₁ (π.val (σ i)) ≤
      C (finrank ℚ E) * (1 + Real.log |(discr E : ℝ)| + ∑ j, logHeight₁ (π.val (t j)))}.Finite

def LocalJacobianDataStep : Prop := ExistsMaximalLogJacobian → WedgeIndependenceAndEvaluation → LocalJacobianData

def SpecializedJacobianComparisonStep : Prop := ValuationCoverCompactness → SpecializationValuationLift → LocalJacobianData → SpecializedJacobianComparison

def SpecializationHeightBoundOfFrames : Prop := Frames2 → LocalJacobianData → SpecializedJacobianComparison → AlgebraicSpecializationHeightBound → SpecializationHeightBound4

def SpecializationFinitenessStep : Prop := SimpleRootSpecializationLift → BoundedRationalFunctionFiniteness → BoundedSpecializationFiniteness

def IntegralRatioFinitenessStep : Prop :=
  SpecializationValuationLift → ModelPointSpecializationLift → AlgebraicSpecializationHeightBound → SpecializationHeightBound4 → BoundedSpecializationFiniteness → FiniteIntegralRatioImage

def RatioFinitenessToDensityStep : Prop := FiniteIntegralRatioImage → FinitelyGeneratedDensityObstruction

def RatioFinitenessToOpenPointsStep : Prop := FiniteIntegralRatioImage → FiniteOpenPointsOfValuativeForms

theorem finiteness_conclusions_of_inputs (frames : Frames2) (loc : ExistsMaximalLogJacobian) (ev : WedgeIndependenceAndEvaluation) (hCompact2 : ValuationCoverCompactness)
    (place : SpecializationValuationLift) (point : ModelPointSpecializationLift) (alg : AlgebraicSpecializationHeightBound) (above : SimpleRootSpecializationLift)
    (rat : BoundedRationalFunctionFiniteness) (bound : LocalJacobianDataStep) (rel : SpecializedJacobianComparisonStep) (height : SpecializationHeightBoundOfFrames)
    (bounded_height_finiteness : SpecializationFinitenessStep) (image : IntegralRatioFinitenessStep) (dense : RatioFinitenessToDensityStep)
    (lang : RatioFinitenessToOpenPointsStep) : FiniteIntegralRatioImage ∧ FinitelyGeneratedDensityObstruction ∧ FiniteOpenPointsOfValuativeForms :=
  have h := image place point alg (height frames (bound loc ev) (rel hCompact2 place (bound loc ev)) alg) (bounded_height_finiteness above rat)
  ⟨h, dense h, lang h⟩

end ArithmeticCore.ImportedLogarithmicSpecialAck
