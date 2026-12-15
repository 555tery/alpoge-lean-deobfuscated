/- Reading edition
Defines the integer polynomial system encoding sphere points with shifted coordinates,
parameter and threshold functions, and the propositions assembled into a cap count bound
from a growth-function lift.
-/

module
public import P.Arithmetic.E.ExplicitLatticeCapCountingBound
public import P.Arithmetic.C.CurveIntegralPointCellDecomposition
public import P.Arithmetic.K.KrullDimensionOfPolynomialQuotients

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticCore.IntegralPointCounting2.Frames2 ArithmeticCore.IntegralPointCounting2.CellDecomposition

def complementaryIndices : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

def chartCoordinateIndex : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 10 :=
  ![![.inr 0, .inl 0, .inl 1], ![.inl 0, .inr 0, .inl 1], ![.inl 0, .inl 1, .inr 0]]

def sphereSystem (c : Fin 3) : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ :=
  let y : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun i => X (.inr (chartCoordinateIndex c i))
  let w : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun k => X (.inr (.inr k))
  let z : Fin 4 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun j => X (.inl j)
  ![y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - z 0,
    w 1 - y 0 + z 1, w 2 - y 1 + z 2, w 3 - y 2 + z 3,
    w 4 - y 0 - 1, w 5 - y 1 - 1, w 6 - y 2 - 1,
    w 7 - y 0 + z 1 - 1, w 8 - y 1 + z 2 - 1, w 9 - y 2 + z 3 - 1]

def paramPoint (m : ℕ) (x₀ : Fin 3 → ℤ) : Fin 4 → ℚ := ![(m : ℚ), x₀ 0, x₀ 1, x₀ 2]

def liftedCoords4 (c : Fin 3) (x x₀ : Fin 3 → ℤ) : Fin 2 ⊕ Fin 10 → ℤ :=
  Sum.elim (fun a => x (complementaryIndices c a))
    ![x c, x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, x 0 + 1, x 1 + 1, x 2 + 1,
      x 0 - x₀ 0 + 1, x 1 - x₀ 1 + 1, x 2 - x₀ 2 + 1]

def TangentVectorsExist : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ), normSq4 x = m → x c ≠ 0 →
  ∃ v, IsRegularPointWithTangentBasis (sphereSystem c) (paramPoint m x₀) (fun l => (liftedCoords4 c x x₀ l : ℚ)) v

def HeightScoreLowerBound : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ) (ρ : ℝ), 0 < m → 1 ≤ ρ → normSq4 x = m →
  content2 x = 1 → (∀ i, |x i| ≤ |x c|) → (∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) →
    ∀ v, IsRegularPointWithTangentBasis (sphereSystem c) (paramPoint m x₀) (fun l => (liftedCoords4 c x x₀ l : ℚ)) v →
      ∃ (I : Fin 2 → Fin 2 ⊕ Fin 10) (b : Nat.Primes → Fin 2 → Fin 2 ⊕ Fin 10),
        tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v I ≠ 0 ∧
        (∀ q, tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v (b q) ≠ 0) ∧
        Real.log m / 2 - 2 * Real.log ρ - 1 ≤ determinantHeightFunctional (paramPoint m x₀) (fun l => (liftedCoords4 c x x₀ l : ℚ)) v I b

def NoPolynomialCurveOnFibre : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ)
  (y : Fin (2 + 10) → ℤ), ¬ LiesOnPolynomialCurve (restrictedCellEquations (sphereSystem c) (paramPoint m x₀) H) y

def FibreDimLeOne : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ), H ≠ 0 →
  ringKrullDim (MvPolynomial (Fin (2 + 10)) ℚ ⧸ Ideal.span (restrictedCellEquations (sphereSystem c) (paramPoint m x₀) H)) ≤ 1

def genusParam (δ : ℝ) : ℕ := ⌈40 / min δ (1 / 4)⌉₊ + 40

def capThreshold (G : ℕ → ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.exp ((4 + 4 * G (genusParam δ + 1)) / min δ (1 / 4))⌉₊ +
    ⌈((6 * G (G (genusParam δ) + genusParam δ) + 6 : ℕ) : ℝ) ^ (2 / δ)⌉₊

def PrimitiveCapAssembly : Prop := ∀ G : ℕ → ℕ, Good G → UnrestrictedDenseHeightBound G → IntegralPointBound G → CellRestrictionPointBound → TangentVectorsExist →
  HeightScoreLowerBound → NoPolynomialCurveOnFibre → FibreDimLeOne → PrimitiveCapThresholdBound (capThreshold G)

def CapConstantDominated : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ, ⌈capCountConstant (capThreshold G) (1 / (n + 1))⌉₊ ≤ G' n

def CapCountMono : Prop := ∀ K K' : ℕ → ℕ, (∀ n, K n ≤ K' n) → IntegerCapCountBound K → IntegerCapCountBound K'

def CapCountFromLift : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → UnrestrictedDenseHeightBound G → IntegralPointBound G → IntegerCapCountBound G'

theorem cap_count_from_lift_of_inputs (divisors : Pair.DivisorCountBound3) (hPair6 : CapColoringExists) (height_inequalities_hold_above : ExplicitCapBoundFromPrimitive)
    (heightBound_of : IntegerCapBoundFromReal) (count : CellRestrictionPointBound) (vertical : TangentVectorsExist) (score : HeightScoreLowerBound)
    (assembled_and_closing_hold : NoPolynomialCurveOnFibre) (pow_mem_sup_span_of_approx : FibreDimLeOne) (unmatched_card_bound_of_mixing : PrimitiveCapAssembly) (le : CapConstantDominated)
    (mono : CapCountMono) : CapCountFromLift := fun G G' lift fibre saturated_of_lift_base =>
  mono _ G' (le G G' lift) (integer_cap_bound_of_primitive divisors hPair6 (capThreshold G)
    (unmatched_card_bound_of_mixing G lift.1 fibre saturated_of_lift_base count vertical score assembled_and_closing_hold pow_mem_sup_span_of_approx) height_inequalities_hold_above heightBound_of)

end ArithmeticCore.IntegralPointCounting2.SphereCaps
