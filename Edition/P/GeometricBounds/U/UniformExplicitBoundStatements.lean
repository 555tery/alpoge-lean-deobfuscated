/- Reading edition
States uniform versions of logarithmic Wronskian, root height, separation, approximation,
binary form and superelliptic bounds with explicit parameters, and shows each existential
form is equivalent to the corresponding original statement.
-/

import P.GeometricBounds.S.SuperellipticHeightStatements

noncomputable section

open NumberField Height Module Polynomial

namespace ArithmeticCore.MilnorWood2

def LogWronskianValuationBound : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ)
  (D : Basis (Fin n) K (Derivation k K K)) (y : Fin (d + 2) → K), Function.Injective y → y 0 = 0 → y 1 = 1 →
  FiniteDimensional (IntermediateField.adjoin k (Set.range y)) K → ∀ j : ℕ, ∃ f : K, f ≠ 0 ∧
    ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
      ((∀ a b, a ≠ b → O.valuation (y a - y b) = 1) → ∀ i, O.valuation (u i) = 1) ∧
        ∀ a, O.valuation (y a ^ j * f) ≤ O.valuation (placeVolumeSum D u) ^ (j + n + 3)

variable (d m r : ℕ) (ε B : ℝ)

def UniformDifferenceHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ y : Fin d → F, Function.Injective y →
    diffHeight2 y ≤ (1 + ε) * (primeSum2 (collisionPlaces y) + Real.log |(NumberField.discr F : ℝ)|) + B

def UniformRootsHeightBound : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E), Function.Injective α →
    f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      diffHeight2 α / finrank F E ≤ (1 + ε) * (primeSum2 {w | ¬ HasGoodReductionAt4 f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def UniformIntegerRadicalBound : Prop := ∀ y : Fin d → ℤ, Function.Injective y →
  (Finset.univ.gcd fun p : Fin d × Fin d => y p.1 - y p.2) = 1 →
    ∀ a b, |(y a - y b : ℝ)| ≤ B * radical3 (∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j)) ^ (1 + ε)

def UniformRootSeparation : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * reducedDiscriminantSize f * radical3 (f.leadingCoeff * f.discr) ^ ε ∧
    |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * radical3 f.leadingCoeff * min |(f.discr : ℝ)| (radical3 f.discr * √|(f.discr : ℝ)|) *
      radical3 (f.leadingCoeff * f.discr) ^ ε

def UniformMonicRootSeparation : Prop := ∀ f : ℤ[X], f.Monic → f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * reducedDiscriminantSize f ^ (1 + ε)

def UniformRationalApproximation : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ∀ q : ℚ, aeval q f ≠ 0 → ‖α - q‖ ≤ ‖α - β‖ →
    B / (reducedDiscriminantSize f * (q.den : ℝ) ^ 2 * (size f * q.den) ^ ε) ≤ ‖α - q‖

def UniformBinaryFormValueBound : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ x y V : ℤ, IsCoprime x y → V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 →
    max |(x : ℝ)| |(y : ℝ)| ^ (d - 2) ≤
      B * radical3 V * min (radical3 f.discr) √|(f.discr : ℝ)| * size f ^ (d - 2) * radical3 (V * f.discr) ^ ε

def BinaryFormRadicalBoundWith : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x y : ℤ) (H : ℝ), IsCoprime x y → MvPolynomial.eval ![x, y] G ≠ 0 → H = max |(x : ℝ)| |(y : ℝ)| →
    H ^ (d - 2) ≤ B * radical3 (MvPolynomial.eval ![x, y] G) * L ^ (2 * d - 3) * (H * L) ^ ε

def UniformSuperellipticRootBound : Prop := ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E),
    Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      (diffHeight2 α - localPairScore α / m) / finrank F E ≤
        (1 + ε) * (primeSum2 {w | ¬ HasTwistedGoodReduction m f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def UniformSuperellipticPointBound : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ),
  G.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x z y : ℤ) (H : ℝ), IsCoprime x z → y ≠ 0 → y ^ m = MvPolynomial.eval ![x, z] G → H = max |(x : ℝ)| |(z : ℝ)| →
    H ^ (d - 2 - d / m : ℝ) ≤ B * L ^ (2 * d - 3 + 1 / m : ℝ) * (H * L) ^ ε

def NormalizedDifferenceHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : Fin d → F), Function.Injective y →
  diffHeight2 y / finrank ℚ F ≤ (1 + ε) * (primeSum2 (collisionPlaces y) / finrank ℚ F) +
    B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ B)

def AllUniformBounds : Prop := UniformDifferenceHeightBound d r ε B ∧ UniformRootsHeightBound d r ε B ∧
    UniformIntegerRadicalBound d ε B ∧ UniformRootSeparation d ε B ∧
  UniformMonicRootSeparation d ε B ∧ UniformRationalApproximation d ε B⁻¹ ∧ (∀ m, m ∣ d → d < m * (d - 2) →
      UniformSuperellipticRootBound d m r ε B) ∧
    (3 ≤ d → UniformBinaryFormValueBound d ε B ∧ BinaryFormRadicalBoundWith d ε B ∧ ∀ m, 0 < m → UniformSuperellipticPointBound d m ε B)

def AckermannUniformBounds : Prop := ∀ g d : ℕ, d ≤ g → AllUniformBounds d g (1 / (g + 1)) (ack 16 (g + 5))

def AckermannNormalizedBound : Prop := ∀ g d : ℕ, d ≤ g → NormalizedDifferenceHeightBound d (1 / (g + 1)) (ack 16 (g + 5))

theorem conjectures_iff_uniform_bounds : (PointBounds2 ↔ ∀ d r, ∀ ε > 0, ∃ B, UniformDifferenceHeightBound d r ε B) ∧
    (PolynomialRootsHeightBound ↔ ∀ d r, ∀ ε > 0, ∃ B, UniformRootsHeightBound d r ε B) ∧
        (IntegerDifferencesRadicalBound ↔ ∀ d, ∀ ε > 0, ∃ B, UniformIntegerRadicalBound d ε B) ∧
    (RootSeparationUpperBound ↔ ∀ d, ∀ ε > 0, ∃ B, UniformRootSeparation d ε B) ∧ (MonicRootSeparationBound ↔
        ∀ d, ∀ ε > 0, ∃ B, UniformMonicRootSeparation d ε B) ∧
    (RootApproximationLowerBound ↔ ∀ d, ∀ ε > 0, ∃ c > 0, UniformRationalApproximation d ε c) ∧
        (BinaryFormValueRadicalBound ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, UniformBinaryFormValueBound d ε B) ∧
    (BinaryFormRadicalBound2 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, BinaryFormRadicalBoundWith d ε B) ∧
    (SuperellipticRootHeightBound ↔ ∀ d m r, m ∣ d → d < m * (d - 2) → ∀ ε > 0, ∃ B, UniformSuperellipticRootBound d m r ε B) ∧
    (SuperellipticPointBound2 ↔ ∀ d m, 3 ≤ d → 0 < m → ∀ ε > 0, ∃ B, UniformSuperellipticPointBound d m ε B) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

end ArithmeticCore.MilnorWood2
