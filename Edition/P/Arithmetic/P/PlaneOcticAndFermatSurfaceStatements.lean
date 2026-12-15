/- Reading edition
Defines the plane octic, its elliptic parametrization, arithmetic height and finiteness
statements, and the proposed classification of low genus curves on Fermat surfaces.
-/

import P.Arithmetic.M.MixedPowerAndExceptionalFiniteness

noncomputable section
namespace ArithmeticCore.PlaneOctic2
open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth

section Approximation3
variable {R : Type} [CommRing R]

def octicAuxiliaryPolynomial (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)

def planeOcticForm (u : Fin 4 → R) : R := octicAuxiliaryPolynomial ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)

def swapOneSucc (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

def OnPermutedOctic (u : Fin 4 → R) : Prop := ∃ j, planeOcticForm (u ∘ swapOneSucc j) = 0

variable (R) in
def hScale11 : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}

def ellipticToOctic (P : R × R) : Fin 4 → R :=
  ![(P.1 ^ 2 + 3 - 2 * P.2) ^ 2, (P.1 ^ 2 + 3 + 2 * P.2) ^ 2, -2 * (P.1 + 1) ^ 4, -32]

end Approximation3

def IsRightInvertible : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K),
  (∑ i, u i = 0 ∧ planeOcticForm u = 0) ↔ ∃ c : K, u = c • ![1, 1, -2, 0] ∨ ∃ P ∈ hScale11 K, u = c • ellipticToOctic P

def Birational2 : Prop := ∃ d : Polynomial ℚ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (F : Subfield K),
  ∀ P ∈ hScale11 K, Polynomial.aeval P.1 d ≠ 0 → (∀ i, ellipticToOctic P i ∈ F) → P.1 ∈ F ∧ P.2 ∈ F

def OcticIrreducibleAndPermutesDistinct : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  Irreducible (planeOcticForm ![.X 0, .X 1, .X 2, -(.X 0 + .X 1 + .X 2)] : MvPolynomial (Fin 3) K) ∧
    Function.Injective fun j => {u : Fin 4 → K | ∑ i, u i = 0 ∧ planeOcticForm (u ∘ swapOneSucc j) = 0}

def ValuationAdmissibility {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)

def FullTupleHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  ∀ a : Fin 4 → F, NondegenerateZeroSum a → ValuationAdmissibility S a → OnPermutedOctic a ∨
    logHeight a ≤ ack 13 28 * primeLogNormSum (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def FullTupleInfinitudeEquivalence : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  (∀ v ∉ S, v.valuation F 2 = 1) → ({a : Fin 4 → F | a 0 = 1 ∧ NondegenerateZeroSum a ∧ ValuationAdmissibility S a}.Infinite ↔ (hScale11 F).Infinite)

def EighthPowerSumFiniteness : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = WithZero.exp (-1 : ℤ)) →
    {P : Projectivization F (Fin 4 → F) | P.rep 0 ^ 8 + P.rep 1 ^ 8 = P.rep 2 ^ 8 + P.rep 3 ^ 8 ∧
      P.rep 0 ^ 8 + P.rep 1 ^ 8 ≠ 0 ∧ P.rep 0 ^ 8 ≠ P.rep 2 ^ 8 ∧ P.rep 0 ^ 8 ≠ P.rep 3 ^ 8}.Finite

def sourceHeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def sourceOffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → sourceHeightLe 29 N c x

section Curves2
variable (k : Type) [Field k]

def HasTranscendentalRatio {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Prop := ∃ i j, Transcendental k (a i / a j)

def homogeneousVanishingLocus {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Set (Fin 4 → k) :=
  {x | ∀ (n : ℕ) (G : MvPolynomial (Fin 4) k), G.IsHomogeneous n → MvPolynomial.aeval a G = 0 →
    MvPolynomial.eval x G = 0}

def lowGenusFermatCones (N : ℕ) : Set (Set (Fin 4 → k)) := {C | ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L),
  IsCurveFunctionField k L ∧ genus2 k L ≤ 1 ∧ HasTranscendentalRatio k a ∧ ∑ i, a i ^ N = 0 ∧ C = homogeneousVanishingLocus k a}

variable {k} in
def HasPairedRatios {L : Type} [Field L] [Algebra k L] (ζ η : k) (y : Fin 4 → L) : Prop := y 0 = ζ • y 1 ∧ y 2 = η • y 3

variable {k} in
def SatisfiesOcticQuadrics {L : Type} [Field L] [Algebra k L] (δ β γ : k) (y : Fin 4 → L) : Prop :=
  δ • y 0 ^ 2 - γ ^ 2 • y 1 ^ 2 = (δ * β) • (y 2 * y 3) ∧ δ • y 2 ^ 2 + β ^ 2 • y 3 ^ 2 = (δ * γ) • (y 0 * y 1)

def pairedPowerCones (N : ℕ) : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (ζ η : k), ζ ^ N = -1 ∧ η ^ N = -1 ∧ C = {x | HasPairedRatios ζ η (x ∘ swapOneSucc j)}}

def octicQuadricCones : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ C = {x | SatisfiesOcticQuadrics δ β γ (x ∘ swapOneSucc j)}}

end Curves2

def LowGenusFermatClassification : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ), 7 ≤ N →
  lowGenusFermatCones k N = if N = 8 then pairedPowerCones k N ∪ octicQuadricCones k else pairedPowerCones k N

def CountingAndHeightBounds : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  (∀ N, 0 < N → (pairedPowerCones k N).ncard = 3 * N ^ 2) ∧ (octicQuadricCones k).ncard = 384 ∧ Disjoint (pairedPowerCones k 8) (octicQuadricCones k)

end ArithmeticCore.PlaneOctic2
