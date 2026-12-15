/- Reading edition
Defines Vojta-type height inequalities for points on generic prime ideals with bounded
transcendence data, in subset and full-place versions, plus uniform variants, rescaling
constants, and implications between them.
-/

module
public import P.Consequences.P.PairHeightRadicalAndGcdReductions
public import P.Vojta.A.ArithmeticHeightConjectureForms
public import P.Vojta.T.ThreeExceptionalHeightInequalities

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField Height Real Module MvPolynomial StatementData ArithmeticCore.V.Vojta QuadraticModelGenusFormula PairHeightReductions2

def IsBoundedTranscendenceBasis {N m : ℕ} (g : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N) : Prop :=
  (∀ p : MvPolynomial (Fin m) ℚ, rename I p ∈ P → p = 0) ∧
    ∀ a, ∃ H : MvPolynomial (Option (Fin m)) ℤ, H ≠ 0 ∧ Bounded2 g H ∧
      aeval (fun o : Option (Fin m) => o.elim (X a) fun j => X (I j)) H ∈ P

def SubsetPlaceVojtaBound (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsGenericPrime P → IsBoundedTranscendenceBasis g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), VanishesOnIdeal2 P e →
      DistinctNonzeroRoots e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        Exceptional2 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, normalizedLogHeight (restrictedReciprocalDifferences (S i) e (x i)) ≤ rootDifferenceLogRadical S e x +
            (1 / (g + 1) : ℝ) * normalizedLogHeight (configurationCoordinates e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def FullPlaceVojtaBound (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsGenericPrime P → IsBoundedTranscendenceBasis g P I →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), VanishesOnIdeal2 P e →
      DistinctNonzeroRoots e → (∀ i a, x i ≠ e a) →
        Exceptional2 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, normalizedLogHeight (invDiffVector e (x i)) ≤ exceptionalPlaceSum e x +
            (1 / (g + 1) : ℝ) * normalizedLogHeight (configurationCoordinates e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def UniformSubsetVojtaBound (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsGenericPrime P → IsBoundedTranscendenceBasis g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      VanishesOnIdeal2 P e → DistinctNonzeroRoots e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        Exceptional2 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, normalizedLogHeight (restrictedReciprocalDifferences (S i) e (x i)) ≤ rootDifferenceLogRadical S e x +
            (1 / (g + 1) : ℝ) * normalizedLogHeight (configurationCoordinates e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def UniformFullVojtaBound (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsGenericPrime P → IsBoundedTranscendenceBasis g P I →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      VanishesOnIdeal2 P e → DistinctNonzeroRoots e → (∀ i a, x i ≠ e a) →
        Exceptional2 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, normalizedLogHeight (invDiffVector e (x i)) ≤ exceptionalPlaceSum e x +
            (1 / (g + 1) : ℝ) * normalizedLogHeight (configurationCoordinates e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def dimensionBlowup (g : ℕ) : ℕ := (g + 3) ^ (g + 3)

def rescaledExceptionalBound (B : ℕ → ℕ) (g : ℕ) : ℕ := B (dimensionBlowup g)

def rescaledConstant (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := C (dimensionBlowup g) d

def rescaledUniformConstant (C : ℕ → ℕ) (g : ℕ) : ℕ := C (dimensionBlowup g)

def SubsetBoundOfPeriodHeight : Prop := ∀ B C, PeriodHeightTruncatedCountBound B C →
  SubsetPlaceVojtaBound (rescaledExceptionalBound B) (rescaledConstant C)

def FullBoundOfSubsetBound : Prop := ∀ B C, SubsetPlaceVojtaBound B C → FullPlaceVojtaBound B C

def UniformSubsetOfSpecialization : Prop := ∀ B C, ArithmeticCore.V.Main7.chartBoundsStatement B C →
  UniformSubsetVojtaBound (rescaledExceptionalBound B) (rescaledUniformConstant C)

def UniformFullOfUniformSubset : Prop :=
  ∀ B C, UniformSubsetVojtaBound B C → UniformFullVojtaBound B C

def RescalingComputable : Prop :=
  Computable dimensionBlowup ∧ (∀ B : ℕ → ℕ, Computable B → Computable (rescaledExceptionalBound B)) ∧
    ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (rescaledConstant C)

end ArithmeticResults
