/- Reading edition
Specifies quantitative polynomial elimination, prime divisor counts, height estimates and
induction steps leading to explicit power-free density error bounds in integer boxes.
-/

module
public import P.Consequences.E.ExplicitMultivariateSieveConstants

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset Real NumberField IsDedekindDomain Module StatementData ArithmeticResults

def EffectivePowerFreeBoxDensity (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, DegreeHeightBound e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsAdmissibleBox2 X (1 / ((a : ℝ) + 1)) lo hi →
        |(powerFreeBoxCount F k lo hi : ℝ) - powerFreeBoxDensity F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def BoxDensityFromEffectiveIndex : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, EffectiveProjectiveLineIndexBound C → EffectivePowerFreeBoxDensity (powerFreeBoxThreshold C)

def PowerFreeBoxThresholdComputable : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      powerFreeBoxThreshold C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def PolynomialProductSizeBound : Prop :=
  ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) ℤ) (e₁ e₂ H₁ H₂ : ℕ), DegreeHeightBound e₁ H₁ P → DegreeHeightBound e₂ H₂ Q →
    DegreeHeightBound (e₁ + e₂) ((e₁ + 1) ^ n * H₁ * H₂) (P * Q)

def PolynomialFactorSizeBound : Prop :=
  ∀ (n : ℕ) (F A B : MvPolynomial (Fin n) ℤ) (e H : ℕ), F = A * B → F ≠ 0 → DegreeHeightBound e H F →
    DegreeHeightBound e (factorHeightBound n e H) A

def EffectivePairElimination : Prop :=
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), CoprimeOverRat ![A, B] →
    DegreeHeightBound e H A → DegreeHeightBound e H B →
      ∃ (α β : MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        α * A + β * B = MvPolynomial.rename Fin.succ R ∧
        DegreeHeightBound (pairEliminationDegree e) (pairEliminationHeight n e H) R

def PairEliminationFromProductBound : Prop := PolynomialProductSizeBound → EffectivePairElimination

def EffectiveFamilyElimination : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), CoprimeOverRat G →
    (∀ i, DegreeHeightBound e H (G i)) →
      ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        ∑ i, u i * G i = MvPolynomial.rename Fin.succ R ∧
        DegreeHeightBound (familyEliminationDegree s e) (familyEliminationHeight s n e H) R

def FamilyEliminationFromPairBounds : Prop :=
  PolynomialProductSizeBound → PolynomialFactorSizeBound → EffectivePairElimination → EffectiveFamilyElimination

open scoped Classical in
def EffectivePolynomialZeroCounts : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (e : ℕ), R ≠ 0 → R.totalDegree ≤ e →
    (∀ (p : ℕ) (lo hi : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ)) →
        (#{y ∈ Icc lo hi | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤
          zeroCountConstant n e * #(Icc lo hi) / p) ∧
    (∀ (lo hi : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((hi i - lo i : ℤ) : ℝ)) →
      (#{y ∈ Icc lo hi | MvPolynomial.eval y R = 0} : ℝ) ≤ zeroCountConstant n e * #(Icc lo hi) / L)

open scoped Classical in
def EffectiveFiberSieveBound : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ) (E HasTranslationFactorizations e : ℕ),
    R ≠ 0 → DegreeHeightBound E HasTranslationFactorizations R → G.totalDegree ≤ e → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ,
      (fiberSieveThreshold n E HasTranslationFactorizations a z : ℝ) ≤ X → ∀ lo hi : Fin (n + 1) → ℤ,
        IsAdmissibleBox2 X (1 / ((a : ℝ) + 1)) lo hi →
          (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
              (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
              (∃ j, ¬ (p : ℤ) ∣
                MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
              (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤
            fiberSieveConstant n E HasTranslationFactorizations e a / z * #(Icc lo hi)

def FiberSieveFromZeroCounts : Prop := EffectivePolynomialZeroCounts → EffectiveFiberSieveBound

def CommonPrimeBoundInDimension (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ)
    (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ) (e H : ℕ), CoprimeOverRat G →
    (∀ i, DegreeHeightBound e H (G i)) → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ, (X₀ s e H a z : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsAdmissibleBox2 X (1 / ((a : ℝ) + 1)) lo hi →
        (largeCommonPrimeCount G z lo hi : ℝ) ≤ (C s e H a : ℝ) / z * #(Icc lo hi)

def EffectiveCommonPrimeSieve : Prop :=
  ∀ n, CommonPrimeBoundInDimension n (commonPrimeSieveConstant n) (commonPrimeSieveThreshold n)

def CommonPrimeSieveBase : Prop :=
  CommonPrimeBoundInDimension 0 (commonPrimeSieveConstant 0) (commonPrimeSieveThreshold 0)

def CommonPrimeSieveStep : Prop :=
  ∀ n, CommonPrimeBoundInDimension n (commonPrimeSieveConstant n) (commonPrimeSieveThreshold n) →
    CommonPrimeBoundInDimension (n + 1) (commonPrimeSieveConstant (n + 1)) (commonPrimeSieveThreshold (n + 1))

def CommonPrimeStepFromElimination : Prop :=
  EffectiveFamilyElimination → EffectiveFiberSieveBound → CommonPrimeSieveStep

def EffectiveSquarefreeContentSplit : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F.map (Int.castRingHom ℚ)) → DegreeHeightBound e H F →
      ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
        F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
        Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
        CoprimeOverRat ![MvPolynomial.rename Fin.succ c, F₁] ∧
        (∀ q : MvPolynomial (Fin n) ℚ,
          MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) ∧
        DegreeHeightBound e (factorHeightBound (n + 1) e H) c ∧ DegreeHeightBound e (factorHeightBound (n + 1) e H) F₁

def ContentSplitFromFactorBound : Prop := PolynomialFactorSizeBound → EffectiveSquarefreeContentSplit

def EffectiveDerivativeBezoutBound : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) → DegreeHeightBound e H F₁ →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      CoprimeOverRat ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] ∧
      DegreeHeightBound (discDegree e) (scaledCoefficientBound2 n e H) ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)

def DerivativeBezoutFromProductBound : Prop := PolynomialProductSizeBound → EffectiveDerivativeBezoutBound

def EffectiveShiftValuationBound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s J : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤
        3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + shiftIndexConstant C s J

def ShiftValuationBoundFromIndex : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, EffectiveProjectiveLineIndexBound C → EffectiveShiftValuationBound C

def EffectiveRootHeightBound2 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ rootHeightConstant r A * log X

def EffectiveFieldDiscriminantBound : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ fieldDiscriminantConstant r A * log X

open scoped Classical in
def EffectiveLargeSquareShiftBound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a J : ℕ) (X : ℝ), (largeSquareShiftThreshold C r a J : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (1 / ((a : ℝ) + 1) / 2) < p ∧
          ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ largeSquareShiftCountBound r A a

def ShiftBoundFromValuationsAndHeights : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, RootValuationBoundOfPrimeSquareDvd → IrreducibleFactorWithRootAbovePrime → EffectiveShiftValuationBound C →
    EffectiveRootHeightBound2 → EffectiveFieldDiscriminantBound → EffectiveLargeSquareShiftBound C

open scoped Classical in
def EffectiveGoodPrimeSquareTail (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a b z : ℕ), goodPrimeCutoff r b ≤ z → ∀ X : ℝ,
    (goodPrimeSquareThreshold C r A a b z : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D t₀ : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (t₀ : ℝ) → (t₀ : ℝ) + H ≤ X → X ^ (1 / ((a : ℝ) + 1)) ≤ H →
        (#{m ∈ Ioc t₀ (t₀ + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ H / ((b : ℝ) + 1)

def GoodPrimeTailFromShiftBound : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, MediumPrimeSquareCountBound → ArithmeticProgressionCountingBound →
    EffectiveLargeSquareShiftBound C → EffectiveGoodPrimeSquareTail C

def LargeSquareTailInDimension (n : ℕ) (z₀ X₀ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → ∀ e H : ℕ,
    DegreeHeightBound e H F → ∀ (a b : ℕ) (X : ℝ), (X₀ e H a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsAdmissibleBox2 X (1 / ((a : ℝ) + 1)) lo hi →
        (largePrimeSquareBoxCount F (z₀ e H a b) lo hi : ℝ) ≤ #(Icc lo hi) / ((b : ℝ) + 1)

def EffectiveSquareTailFromIndex : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, EffectiveProjectiveLineIndexBound C →
    ∀ n, LargeSquareTailInDimension n (largeSquarePrimeCutoff n) (largeSquareBoxThreshold C n)

def LargeSquareTailBase : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, LargeSquareTailInDimension 0 (largeSquarePrimeCutoff 0) (largeSquareBoxThreshold C 0)

def LargeSquareTailStep (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n, LargeSquareTailInDimension n (largeSquarePrimeCutoff n) (largeSquareBoxThreshold C n) →
    LargeSquareTailInDimension (n + 1) (largeSquarePrimeCutoff (n + 1)) (largeSquareBoxThreshold C (n + 1))

def SquareTailStepFromSieveBounds : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, EffectiveCommonPrimeSieve → EffectiveGoodPrimeSquareTail C →
    EffectiveSquarefreeContentSplit → EffectiveDerivativeBezoutBound → LargeSquareTailStep C

def EulerProductErrorFromSquareTail : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) (δ η X₁ : ℝ), 2 ≤ k → 0 < η → η ≤ 1 →
    (∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, IsAdmissibleBox2 X η lo hi →
      (largePrimeSquareBoxCount F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) →
    0 ≤ partialLocalDensityProduct F k z - powerFreeBoxDensity F k ∧
      partialLocalDensityProduct F k z - powerFreeBoxDensity F k ≤ δ

def EffectiveDensityFromSieveBounds : Prop :=
  SiftedResidueBoxCardinality → PeriodicBoxCountingBound → EulerProductErrorFromSquareTail → EffectiveSquareTailFromIndex →
    BoxDensityFromEffectiveIndex

end ArithmeticResults.PolynomialSieveBounds
