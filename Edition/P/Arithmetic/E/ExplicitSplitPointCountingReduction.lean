/- Reading edition
Defines explicit counting parameters and a reduction combining regular polynomial systems,
finite grid avoidance, reciprocal height inequalities and bounded-height counts for split
superelliptic models.
-/

module
public import P.Arithmetic.R.ReciprocalHeightToPointHeight
public import P.Arithmetic.E.ExplicitArithmeticHeightInequalities
public import P.Vojta.T.ThreeExceptionalHeightInequalities

@[expose] public section

namespace ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2

open MvPolynomial

def cumulativeBound2 (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => cumulativeBound2 Q j + Q (cumulativeBound2 Q j) * (Q (cumulativeBound2 Q j) + 1)

def boundedPolynomialCount (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def boundedPolynomialDegreeSumBound (m r : ℕ) : ℕ := boundedPolynomialCount m r * r

def heightEstimateInputSize (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e

def heightEstimateError (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (heightEstimateInputSize k n s e J) + e

def explicitUpperPointBound (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := auxiliaryPointCount N k K + 1
  let J := reciprocalHeightPrecision N k
  let Q := fun s => G (heightEstimateInputSize k m s e J)
  B e (firstPointHeightBound N k e K (∑ j ∈ Finset.range (k + 1), heightEstimateError G k m (cumulativeBound2 Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), boundedPolynomialDegreeSumBound (k + 1 + m) (Q (cumulativeBound2 Q j))

noncomputable section

open NumberField Height IsDedekindDomain Real Module ArithmeticCore.ReciprocalDifferenceHeights ArithmeticCore.V.Vojta

def RegularSystemExtraction : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, Bounded2 (cumulativeBound2 Q j) (E b)) ∧ IsRegularSystemAt T E ρ ∧
        ∀ H : MvPolynomial T ℤ, Bounded2 (Q (cumulativeBound2 Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0

def BoundedPolynomialGridAvoidance : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, Bounded2 r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, boundedPolynomialDegreeSumBound (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, Bounded2 r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

def ExceptionalReciprocalHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    IsNormalizedRootConfiguration ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded2 s (E b)) → IsRegularSystemAt T E ρ → ∀ x : Fin n → L, (∀ i, rootDifferenceProduct4 ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ Bounded2 (G (heightEstimateInputSize k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, reciprocalDifferenceHeight ρ (x i) ≤ placeLogNormSum (badRootPlaces ρ ∪ ⋃ i, pointDifferencePlaces ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + rootHeightSum2 ρ) + log |(discr L : ℝ)| +
          heightEstimateError G k n s e J

def ReciprocalHeightFromDegreeBound : Prop := ∀ G : ℕ → ℕ, ArithmeticCore.V.Main7.DegreeBoundStatement G G → ExceptionalReciprocalHeightBound G

def UpperPointBoundFromHeightEstimates : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), ExceptionalReciprocalHeightBound G → RegularSystemExtraction → BoundedPolynomialGridAvoidance → FirstPointHeightFromReciprocalBound →
    ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2.BoundedHeightCountBy B → UpperPointCountBound (explicitUpperPointBound G B)

end

end ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2
