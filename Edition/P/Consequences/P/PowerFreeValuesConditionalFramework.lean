/- Reading edition
Formulates local densities and asymptotics for k-free values of polynomials in short
intervals and boxes, and assembles them conditionally on a radical height bound via
implication chains and dimension induction.
-/

module
public import P.Consequences.G.GapPrincipleAndRadicalHeightStatements

@[expose] public section

noncomputable section

open scoped Classical

namespace ArithmeticResults.SquarefreeValues

open NumberField IsDedekindDomain Real Module Polynomial StatementData Filter Topology

def IsPowerFree2 (k : ℕ) (v : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ v)

def rootCountMod (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card

def localDensity (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (rootCountMod f (p ^ k) : ℝ) / ((p : ℝ) ^ k)

def truncatedLocalProduct (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, localDensity f k p

def powerFreeDensity3 (f : ℤ[X]) (k : ℕ) : ℝ := ⨅ z : ℕ, truncatedLocalProduct f k z

def powerFreeCountShort (f : ℤ[X]) (k : ℕ) (X h : ℝ) : ℕ :=
  ((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ => IsPowerFree2 k (f.eval m)).card

def integerBox {n : ℕ} (a b : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (a i) (b i)

def IsAdmissibleBox {n : ℕ} (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i + 1 : ℤ) : ℝ)

def residueBox2 (n q : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q

def rootCountMod2 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  ((residueBox2 n q).filter fun x => (q : ℤ) ∣ MvPolynomial.eval x F).card

def multivariateLocalDensity {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (rootCountMod2 F (p ^ k) : ℝ) / ((p : ℝ) ^ k) ^ n

def mvTruncatedLocalProduct {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, multivariateLocalDensity F k p

def mvPowerFreeDensity {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ := ⨅ z : ℕ, mvTruncatedLocalProduct F k z

def mvPowerFreeCountBox {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  ((integerBox a b).filter fun x => IsPowerFree2 k (MvPolynomial.eval x F)).card

def PowerFreeShortIntervalAsymptotic2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(powerFreeCountShort f k X h : ℝ) - powerFreeDensity3 f k * h| ≤ δ * h

def ShortIntervalAsymptoticOfRadical : Prop := RadicalHeightBound → PowerFreeShortIntervalAsymptotic2

def DensityPositiveIffLocal : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < powerFreeDensity3 f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m))

def InfinitelyManyPowerFree : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m)) → {m : ℤ | IsPowerFree2 k (f.eval m)}.Infinite

def InfinitudeOfRadicalBound : Prop := RadicalHeightBound → InfinitelyManyPowerFree

def SquarefreeShortIntervalAsymptotic : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 → ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    |(((Finset.Ioc ⌊X⌋ ⌊X + X ^ η⌋).filter fun m : ℤ => Squarefree m).card : ℝ) - 6 / π ^ 2 * X ^ η|
      ≤ δ * X ^ η

def SquarefreeShortIntervalReduction : Prop := RadicalHeightBound → SquarefreeShortIntervalAsymptotic

def SquarefreeInShortIntervals : Prop :=
  ∀ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ m : ℤ, X < m ∧ (m : ℝ) ≤ X + X ^ η ∧ Squarefree m

def SquarefreeExistsOfRadicalBound : Prop := RadicalHeightBound → SquarefreeInShortIntervals

def MvPowerFreeBoxAsymptotic : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ,
      IsAdmissibleBox X η a b →
        |(mvPowerFreeCountBox F k a b : ℝ) - mvPowerFreeDensity F k * (integerBox a b).card| ≤ δ * (integerBox a b).card

def MvAsymptoticOfDifferenceSharp : Prop := UniformSeparablePolynomialHeightBound → MvPowerFreeBoxAsymptotic

def MvTailNegligible {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, IsAdmissibleBox X η a b →
    (((integerBox a b).filter fun x =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F).card : ℝ)
      ≤ δ * (integerBox a b).card

def TailNegligible (f : ℤ[X]) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
    (((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * h

def primorialPower (k z : ℕ) : ℕ := ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, p ^ k

def PeriodicBoxCountingAsymptotic : Prop :=
  ∀ (n Q : ℕ), 0 < Q → ∀ P : (Fin n → ℤ) → Prop,
    (∀ x y : Fin n → ℤ, (∀ i, (Q : ℤ) ∣ x i - y i) → (P x ↔ P y)) →
      ∀ δ > (0 : ℝ), ∃ L : ℤ, ∀ a b : Fin n → ℤ, (∀ i, L ≤ b i - a i + 1) →
        |(((integerBox a b).filter P).card : ℝ)
            - (((residueBox2 n Q).filter P).card : ℝ) / (Q : ℝ) ^ n * (integerBox a b).card|
          ≤ δ * (integerBox a b).card

def LocalDensityProductFormula : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    (((residueBox2 n (primorialPower k z)).filter fun x =>
        ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ^ k ∣ MvPolynomial.eval x F)).card : ℝ)
      / (primorialPower k z : ℝ) ^ n = mvTruncatedLocalProduct F k z

def MvLocalProductTendsto : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => mvTruncatedLocalProduct F k z) atTop (𝓝 (mvPowerFreeDensity F k))

def LocalProductTendsto : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), Tendsto (fun z => truncatedLocalProduct f k z) atTop (𝓝 (powerFreeDensity3 f k))

def MvAsymptoticOfTail : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), MvTailNegligible F η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, IsAdmissibleBox X η a b →
      |(mvPowerFreeCountBox F k a b : ℝ) - mvPowerFreeDensity F k * (integerBox a b).card| ≤ δ * (integerBox a b).card

def MvAsymptoticOfTailFromInputs : Prop :=
  PeriodicBoxCountingAsymptotic → LocalDensityProductFormula → MvLocalProductTendsto → MvAsymptoticOfTail

def AsymptoticOfTail : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), TailNegligible f η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(powerFreeCountShort f k X h : ℝ) - powerFreeDensity3 f k * h| ≤ δ * h

def AsymptoticOfTailFromInputs : Prop :=
  PeriodicBoxCountingAsymptotic → LocalDensityProductFormula → LocalProductTendsto → AsymptoticOfTail

def SeparableBezoutIdentity : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def PrimePowerRootCountBound2 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k → u * f + v * derivative f = Polynomial.C D →
    ¬ ((p : ℤ) ∣ D) → rootCountMod f (p ^ k) ≤ f.natDegree

def MediumPrimeSquareDivisorBound : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D → ∀ (A : ℤ) (H z : ℕ), 1 ≤ z →
    (((Finset.Ioc A (A + H)).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) ≤ (H : ℝ) / z ∧
        ¬ ((p : ℤ) ∣ D) ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ 2 * f.natDegree * H / z

def MediumPrimeBoundOfRootCount : Prop := PrimePowerRootCountBound2 → MediumPrimeSquareDivisorBound

def ArithmeticProgressionDoubleCount : Prop :=
  ∀ (S : Finset ℤ) (A : ℤ) (H l J j : ℕ), 0 < J → S ⊆ Finset.Ioc A (A + H) →
    (∀ m : ℤ, A - (J : ℤ) * l < m → m ≤ A + H →
      ((Finset.range J).filter fun i => m + (i : ℤ) * l ∈ S).card ≤ j) →
        (S.card : ℝ) * J ≤ j * ((H : ℝ) + J * l)

def ShiftedProductSeparable : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ,
    ((∏ i ∈ Finset.range J, f.comp (Polynomial.X + Polynomial.C ((i : ℤ) * l))).map
      (Int.castRingHom ℚ)).Separable

def FewLargeSquareDivisorsOnProgression : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), ∃ j₀ : ℕ, ∃ l : ℕ, 0 < l ∧
    ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ m : ℤ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ) * l)).card ≤ j₀

def FewLargeDivisorsOfRadical : Prop := ShiftedProductSeparable → RadicalHeightBound → FewLargeSquareDivisorsOnProgression

def TailNegligibleSeparable : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), TailNegligible f η

def TailNegligibleFromInputs : Prop :=
  SeparableBezoutIdentity → MediumPrimeSquareDivisorBound → ArithmeticProgressionDoubleCount →
      FewLargeSquareDivisorsOnProgression → TailNegligibleSeparable

def DensityPositivityFromInputs : Prop :=
  SeparableBezoutIdentity → PrimePowerRootCountBound2 → LocalProductTendsto → DensityPositiveIffLocal

def SquarefreeDensityOfX : Prop := powerFreeDensity3 Polynomial.X 2 = 6 / π ^ 2

def SquareFreeIffSquarefree : Prop := ∀ v : ℤ, IsPowerFree2 2 v ↔ Squarefree v

def InfinitudeFromAsymptotic : Prop :=
  PowerFreeShortIntervalAsymptotic2 → DensityPositiveIffLocal → InfinitelyManyPowerFree

def SquarefreeShortFromAsymptotic : Prop :=
  PowerFreeShortIntervalAsymptotic2 → SquarefreeDensityOfX → SquareFreeIffSquarefree → SquarefreeShortIntervalAsymptotic

def SquarefreeExistsFromDensity : Prop :=
  SquarefreeShortIntervalAsymptotic → SquarefreeInShortIntervals

def ModPrimeZeroCountBound : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), ∃ c : ℝ, ∀ p : ℕ, p.Prime → (∃ s, ¬ ((p : ℤ) ∣ R.coeff s)) →
    ∀ a b : Fin n → ℤ, (∀ i, (p : ℤ) ≤ b i - a i + 1) →
      (((integerBox a b).filter fun x => (p : ℤ) ∣ MvPolynomial.eval x R).card : ℝ)
        ≤ c * (integerBox a b).card / p

def ZeroSetBoxBound : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ c : ℝ, ∀ L : ℤ, 0 < L → ∀ a b : Fin n → ℤ,
    (∀ i, L ≤ b i - a i + 1) →
      (((integerBox a b).filter fun x => MvPolynomial.eval x R = 0).card : ℝ) ≤ c * (integerBox a b).card / L

def IsRationallyCoprime {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ d : MvPolynomial (Fin n) ℚ, (∀ i, d ∣ MvPolynomial.map (Int.castRingHom ℚ) (G i)) → IsUnit d

def CommonLargePrimeDivisorBound (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), IsRationallyCoprime G → ∀ η > (0 : ℝ), ∃ c : ℝ,
    ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, IsAdmissibleBox X η a b →
      (((integerBox a b).filter fun x =>
          ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)).card : ℝ)
        ≤ c * (integerBox a b).card / z

def CommonDivisorBoundAllDims : Prop := ∀ n, CommonLargePrimeDivisorBound n

def CommonDivisorBoundDimZero : Prop := CommonLargePrimeDivisorBound 0

def EliminationResultant : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), IsRationallyCoprime G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
      ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

def CoeffsCoprimeAfterElim : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), IsRationallyCoprime G →
    ∀ d : MvPolynomial (Fin n) ℚ,
      (∀ i j, d ∣ MvPolynomial.map (Int.castRingHom ℚ) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) →
        IsUnit d

def CommonDivisorBoundStep : Prop := ∀ n, CommonLargePrimeDivisorBound n → CommonLargePrimeDivisorBound (n + 1)

def CommonDivisorStepFromInputs : Prop :=
  ModPrimeZeroCountBound → ZeroSetBoxBound → EliminationResultant → CoeffsCoprimeAfterElim → CommonDivisorBoundStep

def RootHeightLeLogCoeffAbsSum : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → aeval α f = 0 →
    ht α ≤ log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|)

def DiscriminantLogBound : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → f.natDegree ≤ r →
    aeval α f = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
      log |(discr K : ℝ)| ≤ c * (1 + log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|))

def SquareDivisorValuationLift : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f u v φ : ℤ[X]) (D : ℤ) (α : K) (m : ℤ) (p : ℕ), p.Prime →
    u * f + v * derivative f = Polynomial.C D → ¬ ((p : ℤ) ∣ D) → φ ∣ f →
      Irreducible (φ.map (Int.castRingHom ℚ)) → aeval α φ = 0 → (p : ℤ) ∣ φ.eval m → (p : ℤ) ^ 2 ∣ f.eval m →
        ∃ w : HeightOneSpectrum (𝓞 K),
          w.valuation K (p : K) < 1 ∧ w.valuation K (α - m) ≤ w.valuation K (p : K) ^ 2

def TruncHeightValuationBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K) (J : ℕ), (∀ i : ℕ, i < J → x ≠ (i : K)) →
    ∀ (I : Finset ℕ) (w : ℕ → HeightOneSpectrum (𝓞 K)) (y : ℕ → K), I ⊆ Finset.range J →
      (∀ i ∈ I, (w i).valuation K (y i) < 1 ∧ (w i).valuation K (x - i) ≤ (w i).valuation K (y i) ^ 2) →
        truncCount2 (∏ i ∈ Finset.range J, (Polynomial.X - Polynomial.C (i : ℚ))) x
          ≤ ((J : ℝ) + 1) * ht x + J * log (2 * J)
            - (∑ i ∈ I, log (Ideal.absNorm (w i).asIdeal)) / finrank ℚ K

def UniformFewLargeSquareDivisors : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), 1 ≤ f.natDegree → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ m : ℤ, |(m : ℝ)| ≤ 2 * X →
        (∀ i : ℕ, i < J → f.eval (m + i) ≠ 0) →
          ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + i)).card ≤ j₀

def UniformFewDivisorsFromInputs : Prop :=
  UniformSeparablePolynomialHeightBound → RootHeightLeLogCoeffAbsSum → DiscriminantLogBound → SquareDivisorValuationLift →
      TruncHeightValuationBound → UniformFewLargeSquareDivisors

def UniformTailNegligible : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ A B : ℤ, -X ≤ (A : ℝ) → (B : ℝ) ≤ X →
        X ^ η ≤ ((B - A + 1 : ℤ) : ℝ) →
          (((Finset.Icc A B).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * ((B - A + 1 : ℤ) : ℝ)

def UniformTailFromInputs : Prop := MediumPrimeSquareDivisorBound → ArithmeticProgressionDoubleCount →
    UniformFewLargeSquareDivisors → UniformTailNegligible

def MvSeparableBezout : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ (u v : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      u * MvPolynomial.finSuccEquiv ℤ n F + v * derivative (MvPolynomial.finSuccEquiv ℤ n F) = Polynomial.C D

def PrimitiveTailNegligible : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    (MvPolynomial.finSuccEquiv ℤ n F).IsPrimitive → ∀ η > (0 : ℝ), MvTailNegligible F η

def PrimitiveTailFromInputs : Prop := MvSeparableBezout → UniformTailNegligible → CommonDivisorBoundAllDims →
    ZeroSetBoxBound → PrimitiveTailNegligible

def TailNegligibleInductionStep : Prop :=
  ∀ n : ℕ, (∀ G : MvPolynomial (Fin n) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) →
      ∀ η > (0 : ℝ), MvTailNegligible G η) →
    ∀ F : MvPolynomial (Fin (n + 1)) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
      ∀ η > (0 : ℝ), MvTailNegligible F η

def TailInductionStepFromInputs : Prop := PrimitiveTailNegligible → CommonDivisorBoundAllDims → TailNegligibleInductionStep

def TailNegligibleDimZero : Prop :=
  ∀ F : MvPolynomial (Fin 0) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), MvTailNegligible F η

def TailNegligibleAllDims : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), MvTailNegligible F η

theorem common_divisor_bound_all_dims (h₀ : CommonDivisorBoundDimZero) (hs : CommonDivisorBoundStep) : CommonDivisorBoundAllDims := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem tail_negligible_all_dims (h₀ : TailNegligibleDimZero) (hs : TailNegligibleInductionStep) : TailNegligibleAllDims := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem power_free_short_interval_asymptotic (hs : AsymptoticOfTail) (ht : TailNegligibleSeparable) :
    PowerFreeShortIntervalAsymptotic2 :=
  fun f hf k hk η hη => hs f k hk η hη (ht f hf η hη)

theorem mv_power_free_box_asymptotic (hs : MvAsymptoticOfTail) (ht : TailNegligibleAllDims) : MvPowerFreeBoxAsymptotic :=
  fun n F hF k hk η hη => hs n F k hk η hη (ht n F hF η hη)

theorem short_interval_asymptotic_of_radical (hS : AsymptoticOfTail) (hB : SeparableBezoutIdentity)
    (hM : MediumPrimeSquareDivisorBound) (hD : ArithmeticProgressionDoubleCount) (hP : ShiftedProductSeparable)
        (hT : TailNegligibleFromInputs)
    (hL : FewLargeDivisorsOfRadical) : ShortIntervalAsymptoticOfRadical :=
  fun hR => power_free_short_interval_asymptotic hS (hT hB hM hD (hL hP hR))

theorem mv_asymptotic_of_difference_sharp (hS : MvAsymptoticOfTail) (hM : MediumPrimeSquareDivisorBound) (hD :
    ArithmeticProgressionDoubleCount)
    (hH : RootHeightLeLogCoeffAbsSum) (hC : DiscriminantLogBound) (hQ : SquareDivisorValuationLift) (hU : TruncHeightValuationBound)
    (hL : UniformFewDivisorsFromInputs) (hF : UniformTailFromInputs) (hB : MvSeparableBezout) (hE :
        CommonDivisorBoundAllDims) (hDataZ : ZeroSetBoxBound)
    (hP : PrimitiveTailFromInputs) (h₀ : TailNegligibleDimZero) (hI : TailInductionStepFromInputs) : MvAsymptoticOfDifferenceSharp :=
  fun hR => mv_power_free_box_asymptotic hS
    (tail_negligible_all_dims h₀ (hI (hP hB (hF hM hD (hL hR hH hC hQ hU)) hE hDataZ) hE))

theorem infinitude_of_radical_bound (hK : ShortIntervalAsymptoticOfRadical) (hI : InfinitudeFromAsymptotic)
    (hP : DensityPositiveIffLocal) : InfinitudeOfRadicalBound :=
  fun hR => hI (hK hR) hP

theorem squarefree_density_of_radical_bound (hK : ShortIntervalAsymptoticOfRadical) (hF : SquarefreeShortFromAsymptotic)
    (hV : SquarefreeDensityOfX) (hT : SquareFreeIffSquarefree) : SquarefreeShortIntervalReduction :=
  fun hR => hF (hK hR) hV hT

theorem squarefree_exists_of_radical_bound (hS : SquarefreeShortIntervalReduction)
    (hF : SquarefreeExistsFromDensity) : SquarefreeExistsOfRadicalBound :=
  fun hR => hF (hS hR)

end ArithmeticResults.SquarefreeValues
