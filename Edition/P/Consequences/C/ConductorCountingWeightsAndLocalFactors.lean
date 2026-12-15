/- Reading edition
Defines residue averages, local conductor corrections, Euler factors, signed counting
weights and explicit constants for counting primitive short Weierstrass models by
conductor.
-/

module
public import P.Consequences.D.DiscriminantLatticeCountReductions
public import P.Consequences.C.ConductorCountingArithmeticReductions
public import P.Consequences.L.LocalReductionTypesAndConductor

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

noncomputable def residuePairAverage (m : ℕ) (φ : ℤ → ℤ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b) / (m : ℝ) ^ 2

def IsPeriodicMod (m : ℕ) (φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ A B A' B' : ℤ, A ≡ A' [ZMOD m] → B ≡ B' [ZMOD m] → φ A B = φ A' B'

open Classical in
noncomputable def realIndicator (P : Prop) : ℝ := if P then 1 else 0

def IsLocallyFourthSixthPrimitive (p : ℕ) (A B : ℤ) : Prop := ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def discriminantFactorValuation (p : ℕ) (A B : ℤ) : ℕ := padicValInt p (discriminantForm A B)

def IsStableAtTwoAndThree (f : ℕ → ℤ → ℤ → ℕ) : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ A B A' B' : ℤ, discriminantForm A B ≠ 0 →
    A ≡ A' [ZMOD (p : ℤ) ^ (6 * (discriminantFactorValuation p A B + 2))] →
    B ≡ B' [ZMOD (p : ℤ) ^ (6 * (discriminantFactorValuation p A B + 2))] → f p A B = f p A' B'

theorem zero_stable_at_two_and_three : IsStableAtTwoAndThree fun _ _ _ => 0 :=
  fun _ _ _ _ _ _ _ _ _ => rfl

def conductorWithLocalExponents (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) : ℕ :=
  2 ^ f 2 A B * 3 ^ f 3 A B * conductorAwayFromTwoThree A B

noncomputable def smallPrimeValuationTerm (f : ℕ → ℤ → ℤ → ℕ) (p k : ℕ) : ℝ :=
  residuePairAverage (p ^ (6 * (k + 2))) fun A B =>
    realIndicator (discriminantForm A B ≠ 0 ∧ IsLocallyFourthSixthPrimitive p A B ∧ discriminantFactorValuation p A B = k) *
      ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6)

noncomputable def smallPrimeEulerFactor (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ := ∑' k : ℕ, smallPrimeValuationTerm f p k

noncomputable def largePrimeFactorPolynomial (x : ℝ) : ℝ :=
  1 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
    3 * x ^ 14 + x ^ 15 + x ^ 16

noncomputable def largePrimeEulerFactor (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * largePrimeFactorPolynomial ((p : ℝ) ^ (-(1 : ℝ) / 6))

noncomputable def conductorLocalFactor (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ :=
  if p < 5 then smallPrimeEulerFactor f p else largePrimeEulerFactor p

noncomputable def archimedeanVolumeFactor : ℝ := unitDiscriminantVolume 1 + unitDiscriminantVolume (-1)

noncomputable def conductorLeadingConstant (f : ℕ → ℤ → ℤ → ℕ) : ℝ :=
  archimedeanVolumeFactor * ∏' p : Nat.Primes, conductorLocalFactor f p

noncomputable def conductorCountingConstant : ℝ := conductorLeadingConstant shortLocalConductorExponent

def largePrimeConductorExponent (p : ℕ) (A B : ℤ) : ℕ :=
  if p < 5 then 0 else if (p : ℤ) ∣ discriminantForm A B then if (p : ℤ) ∣ A then 2 else 1 else 0

def excessDiscriminantExponent (p : ℕ) (A B : ℤ) : ℕ := discriminantFactorValuation p A B - largePrimeConductorExponent p A B

def discriminantToLargeConductorRatio (A B : ℤ) : ℕ := (discriminantForm A B).natAbs / conductorAwayFromTwoThree A B

def IsLocalCorrectionPrime (p : ℕ) (A B : ℤ) : Prop :=
  p < 5 ∨ ((p : ℤ) ^ 2 ∣ discriminantForm A B ∧ ((p : ℤ) ∣ A → (p : ℤ) ^ 2 ∣ B))

open Classical in
noncomputable def localSignedWeight (p e : ℕ) (A B : ℤ) : ℤ :=
  if e = 0 then 1
  else if e = 1 then if IsLocalCorrectionPrime p A B then -1 else 0
  else if discriminantForm A B ≠ 0 ∧ IsLocalCorrectionPrime p A B ∧ IsLocallyFourthSixthPrimitive p A B ∧
      excessDiscriminantExponent p A B + 2 = e
    then 1 else 0

noncomputable def localDiscriminantScale (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) : ℝ :=
  if e < 2 then 1 else (p : ℝ) ^ (e - 2) / (p : ℝ) ^ (if p < 5 then f p A B else 0)

noncomputable def signedWeight (n : ℕ) (A B : ℤ) : ℤ :=
  n.factorization.prod fun p e => localSignedWeight p e A B

noncomputable def discriminantScale2 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ) : ℝ :=
  n.factorization.prod fun p e => localDiscriminantScale f p e A B

noncomputable def weightedResidueAverage (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  residuePairAverage (n ^ 6) fun A B => (signedWeight n A B : ℝ) * discriminantScale2 f n A B ^ ((5 : ℝ) / 6)

noncomputable def signedDiscriminantCutoff (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (A B : ℤ) : ℝ :=
  (signedWeight n A B : ℝ) * realIndicator (((|discriminantForm A B| : ℤ) : ℝ) ≤ discriminantScale2 f n A B * X)

def HasLargeSupportedIndex (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ) (A B : ℤ) : Prop :=
  discriminantForm A B ≠ 0 ∧ ∃ n : ℕ, Y < n ∧ signedWeight n A B ≠ 0 ∧
    ((|discriminantForm A B| : ℤ) : ℝ) ≤ discriminantScale2 f n A B * X

def HasUnitAAndDiscriminantDivisibility (p n : ℕ) (A B : ℤ) : Prop := ¬ (p : ℤ) ∣ A ∧ (p : ℤ) ^ n ∣ discriminantForm A B

def HasCoefficientDivisibility (p i j : ℕ) (A B : ℤ) : Prop := (p : ℤ) ^ i ∣ A ∧ (p : ℤ) ^ j ∣ B

def HasScaledDiscriminantDivisibility (p n : ℕ) (A B : ℤ) : Prop :=
  (p : ℤ) ^ 2 ∣ A ∧ ¬ (p : ℤ) ^ 3 ∣ A ∧ (p : ℤ) ^ 3 ∣ B ∧ (p : ℤ) ^ (n + 6) ∣ discriminantForm A B

noncomputable def exceptionalExcessWeight (p : ℕ) (A B : ℤ) : ℕ → ℝ
  | 1 => realIndicator (HasCoefficientDivisibility p 1 2 A B) - realIndicator (HasCoefficientDivisibility p 2 2 A B)
  | 2 => realIndicator (HasCoefficientDivisibility p 2 2 A B) - realIndicator (HasCoefficientDivisibility p 2 3 A B)
  | 4 => realIndicator (HasCoefficientDivisibility p 2 3 A B) - realIndicator (HasScaledDiscriminantDivisibility p 1 A B) -
      realIndicator (HasCoefficientDivisibility p 3 4 A B)
  | 6 => realIndicator (HasCoefficientDivisibility p 3 4 A B) - realIndicator (HasCoefficientDivisibility p 3 5 A B)
  | 7 => realIndicator (HasCoefficientDivisibility p 3 5 A B) - realIndicator (HasCoefficientDivisibility p 4 5 A B)
  | 8 => realIndicator (HasCoefficientDivisibility p 4 5 A B) - realIndicator (HasCoefficientDivisibility p 4 6 A B)
  | _ => 0

noncomputable def positiveExcessDensity (p k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) +
    (if 5 ≤ k then (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) else 0) +
    (if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) else 0)

def fixedCountingBound : ℕ := 6 ^ 17 * 3 ^ 240

def combinedCountingBound2 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 2 * zeroCoefficientCountConstant n + 8 * (C₁ n + C₂ n)

def explicitCountingErrorBound (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ :=
  48 + 2 * fixedCountingBound + 9 * primeFactorPowerConstant (3 * n + 2) ^ 2 * combinedCountingBound2 C₁ C₂ (3 * n + 2) +
    zeroCoefficientCountConstant n + C₁ n

end ArithmeticResults.ConductorCount2
