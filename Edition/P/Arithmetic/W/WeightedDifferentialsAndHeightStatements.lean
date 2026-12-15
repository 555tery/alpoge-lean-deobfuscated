/- Reading edition
Defines weighted systems of homogeneous equations, regular pluriforms, exceptional finite
places and the intermediate statements connecting logarithmic differentials to height
bounds and non-density.
-/

import P.Vojta.G.GeneralTypeDegeneracyStatements
import P.Vojta.P.PairHeightConjectureReduction

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k) in
def power2 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : PluriForm2 k K p m :=
  f • (PiTensorProduct.tprod K fun _ => wedgeD2 k p τ : PluriForm2 k K p m)

variable (k K) in
def NoIndependentRegularPowers : Prop := ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
  IndependentRatios2 k p m (fun i => power2 k m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
    (∀ a : k, algebraMap k K a ∈ O) → IsRegularOn2 k p m (O : Set K) (power2 k m τ (f i))

def NumberFieldDensityObstruction : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ImportedProjVariety k) (F : Type) [Field F]
  [NumberField F] [Algebra k F], ¬ V.PointsNotDense2 F → NoIndependentRegularPowers k V.functionField2

structure WeightedEquationSystem (Y : ImportedModel k K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (Y.M + 1)) k
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  levelPos : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval Y.x (eqn j l) ≠ 0

namespace WeightedEquationSystem
variable {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y)

def IsLocalEquationValue (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, Y.x i / Y.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval Y.x (Δ.eqn j l')) ≤ O.valuation (aeval Y.x (Δ.eqn j l))

def HasLocalRepresentation {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm2 k K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (component2 : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (component2 a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.IsLocalEquationValue O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.IsLocalEquationValue O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (component2 a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD2 k p (z a e) : PluriForm2 k K p m)

def HasIndependentRegularPowers {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios2 k p m (fun i => power2 k m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.HasLocalRepresentation O (power2 k m τ (f i))

def IsExceptionalPlace {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∃ j, (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j < 1 ∧
    1 < ((⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level

def exceptionalPlaceLogSum {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) : ℝ :=
  ∑ᶠ (w : FinitePlace F) (_ : Δ.IsExceptionalPlace y w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)

end WeightedEquationSystem

def IsPointOf2 (Y : ImportedModel k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

def ProjectiveHeightBound : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), Δ.HasIndependentRegularPowers m τ f → (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ y : Fin (Y.M + 1) → F, IsPointOf2 Y y →
        aeval y G ≠ 0 → Height.logHeight (fun i => aeval y (q i)) ≤
          (1 + ε) * m * Δ.exceptionalPlaceLogSum y + C * (1 + Real.log |(discr F : ℝ)|)

def ExceptionalPlaceNonDensity : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.HasIndependentRegularPowers m τ f →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (FinitePlace F)),
      ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
        ∀ y : Fin (Y.M + 1) → F, IsPointOf2 Y y → (∀ w, Δ.IsExceptionalPlace y w → w ∈ S) → aeval y G = 0

variable (k) in
def logDifferential2 (y : K) : Ω[K⁄k] := y⁻¹ • KaehlerDifferential.D k K y

variable (k) in
def logDifferentialSpan2 (O : ValuationSubring K) (E : Set K) : Submodule O Ω[K⁄k] := Submodule.span O (logDifferential2 k '' E)

variable (k) in
def augmentedLogLattice (O : ValuationSubring K) (l : K → ℚ) (E : Set K) : Submodule O (Ω[K⁄k] × K) := Submodule.span O
  ((fun y => (logDifferential2 k y, (l y : K))) '' (E \ {0}) ∪ (fun c => (0, c)) '' {c | O.valuation c < 1})

def IsValuationCharacter (O : ValuationSubring K) (l : K → ℚ) : Prop :=
  (∀ x y, x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y) ∧ ∀ x, O.valuation x = 1 → l x = 0

def DecompositionFixedLogDescent : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → ∀ y : E, (∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) →
    logDifferential2 k y ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E))

def InvariantValuationLogDescent : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → (∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O) → ∀ y : E,
    logDifferential2 k y ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E))

def AlgebraicLogDifferentialMemSpan : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) → IsAlgebraic E y →
    logDifferential2 k y ∈ logDifferentialSpan2 k O E

def AlgebraicLogPairMemSpan : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) →
    IsValuationCharacter O l → y ≠ 0 → IsAlgebraic E y → (logDifferential2 k y, (l y : L)) ∈ augmentedLogLattice k O l E

variable (k) in
def IsLogLatticeRetraction (O : ValuationSubring K) (l : K → ℚ) (E T : Set K) (r : (Ω[K⁄k] × K) →ₗ[K] Ω[K⁄k] × K) : Prop :=
  (∀ y ∈ E, ∀ c, r (KaehlerDifferential.D k K y, c) = (KaehlerDifferential.D k K y, c)) ∧
    ∀ z ∈ T, z ≠ 0 → r (logDifferential2 k z, (l z : K)) ∈ augmentedLogLattice k O l E

def SimpleTranscendentalRetraction : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (l : L → ℚ) (E : IntermediateField k L) [IsAlgClosed E] (t : L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    IsValuationCharacter O l → Transcendental E t → (∀ z ∈ T, z ∈ IntermediateField.adjoin E {t}) → ∃ r, IsLogLatticeRetraction k O l E T r

def ExistsLogPairRetraction : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    IsValuationCharacter O l → ∃ r, IsLogLatticeRetraction k O l E T r

def logJacobian4 {p : ℕ} (D : Fin p → Derivation k K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

def ExistsMaximalLogJacobian : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (O : ValuationSubring K)
  (E : IntermediateField k K) (p : ℕ) (τ : Fin p → E) (T : Finset K), (∀ a : k, algebraMap k K a ∈ O) →
  IsTranscendenceBasis k τ → ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ logJacobian4 D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
      O.valuation (logJacobian4 D z) ≤ O.valuation (logJacobian4 D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
        (∀ i, O.valuation (z i) = 1) → O.valuation (logJacobian4 D z) < O.valuation (logJacobian4 D u))

def WedgeIndependenceAndEvaluation : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p : ℕ),
  (∀ τ : Fin p → K, wedgeD2 k p τ ≠ 0 → AlgebraicIndependent k τ) ∧ ∀ (m : ℕ) (D : Fin p → Derivation k K K),
    ∃ ev : PluriForm2 k K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
      ev (PiTensorProduct.tprod K fun e => wedgeD2 k p (z e)) = ∏ e, (Matrix.of fun a i => D a (z e i)).det

def ValuationCoverCompactness : Prop := ∀ (K ι : Type) [Field K] (A B : ι → Finset K),
  (∀ O : ValuationSubring K, ∃ i, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1) →
    ∃ s : Finset ι, ∀ O : ValuationSubring K, ∃ i ∈ s, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1

def SpecializationValuationLift : Prop := ∀ (K F : Type) [Field K] [Field F] (z : RationalPoint2 K F) (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ O : ValuationSubring K, ∀ a ∈ z.A,
    (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1)

def ValuativeSpecializationBound : Prop := ∀ (K B : Type) [Field K] [CharZero K] [Fintype B] (g : B → K) (f : K), (∀ β, g β ≠ 0) →
  (∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∃ β, f / g β ∈ O) → ∃ (G : Finset K) (N C : ℕ), 0 < N ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : RationalPoint2 K F), (∀ a ∈ G, a ∈ z.A) → ∀ w : AbsoluteValue F ℝ,
      w N * w (z.val f) ≤ C * ⨆ β, w (z.val (g β))

def IsExplicitPairDescent {p : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (P : StatementData.Pair) (ι : P.K →+* K) (h : P.n = p)
    (τ₀ : Fin P.n → P.K) (f₀ : Fin (p + 1) → P.K) : Prop := (∀ a : k, algebraMap k K a ∈ ι.range) ∧
  (∀ i, ι (τ₀ i) = τ (i.cast h)) ∧ (∀ i, ι (f₀ i) = f i) ∧ IsTranscendenceBasis ℚ τ₀ ∧
    ∀ a i, P.shiftDerivation a (τ₀ i) = if a = i then 1 else 0

def ExistsExplicitPairDescent : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.HasIndependentRegularPowers m τ f →
    ∃ P ι h τ₀ f₀, IsExplicitPairDescent (k := k) τ f P ι h τ₀ f₀

def LocalLogJacobianIntegrality : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.HasIndependentRegularPowers m τ f →
  IsExplicitPairDescent (k := k) τ f P ι h τ₀ f₀ → ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∃ (u : Fin P.n → P.K) (y : K), P.logJacobian2 u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / ι (P.logJacobian2 u) ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (ι (u i)) = 1) ∧ y = 1) ∨ ∃ x, O.valuation x < 1 ∧
        (y = x ^ Δ.level ∨ ∃ j, Δ.IsLocalEquationValue O j x ∧ y = x ^ Δ.weight j))

def FiniteFrameHeightComparison : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.HasIndependentRegularPowers m τ f →
  IsExplicitPairDescent (k := k) τ f P ι h τ₀ f₀ → ∃ (r : ℕ) (u : Fin r → Fin P.n → P.K) (G : Finset K) (C : ℝ),
    (∀ β, P.logJacobian2 (u β) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : RationalPoint2 K F),
      (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) → ∃ a b,
        Height.logHeight (fun i => z.val (f i)) ≤
          m * placeLogSum (fun β => z.val (ι (P.logJacobian2 (u β)))) (fun β i => z.val (ι (u β i))) a b +
            m * Δ.exceptionalPlaceLogSum (fun i => z.val (Y.x i)) + C * finrank ℚ F

def SpecializedCoefficientHeightBound : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (Δ : WeightedEquationSystem Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.HasIndependentRegularPowers m τ f → ∀ ε > (0 : ℝ),
    ∃ G : Finset K, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d →
      ∀ z : RationalPoint2 K F, (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) →
        Height.logHeight (fun i => z.val (f i)) ≤
          (1 + ε) * m * Δ.exceptionalPlaceLogSum (fun i => z.val (Y.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def ModelPointSpecializationLift : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K) (T : Finset K),
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F), IsPointOf2 Y y → aeval y G ≠ 0 → ∃ z : RationalPoint2 K F,
      (∀ a ∈ T, a ∈ z.A) ∧ (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) ∧
        ∀ i, Y.x i ∈ z.A ∧ y i = y 0 * z.val (Y.x i)

def Frames2 : Prop := LogJacobianHeightBound3 Set.univ fun C L => C * (1 + L)

end ArithmeticCore.ImportedLogarithmicSpecialAck
