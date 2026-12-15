/- Reading edition
Defines divisorial valuation conditions, dual derivations, bounded algebraic
presentations, and quantitative hypotheses for specialization, coordinate changes, and
derivation stable refinements.
-/

import P.Vojta.A.AlgebraicSizeEstimateAssembly
import P.Vojta.L.LogJacobianSpecializationFramework

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open MvPolynomial ArithmeticCore.V.Vojta

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def IsDivisorial2 (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : ℚ, algebraMap ℚ K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def base_scale_input (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) : K := (Matrix.of fun i j => δ j (u i)).det

def ContainsRationalsAndCoordinates {ι : Type} (O : ValuationSubring K) (t : ι → K) : Prop := (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def LogDerivativeBound (O : ValuationSubring K) (strict : Prop) (D : Derivation ℚ K K) (g : K) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def IsDualToCoordinates (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def IsBoundedCoordinateValuation (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  ContainsRationalsAndCoordinates O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, Bounded2 h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def IsCoordinateValuation (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, IsBoundedCoordinateValuation h O z i

def evalRelation2 (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def IsMonicSimpleGeneratingRelation (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ evalRelation2 z y W = 0 ∧ evalRelation2 z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def HasBoundedFieldGenerators (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, AlgOfSize2 g z (w l)) ∧ gen w = ⊤

def IsDerivationStableDivisorialApproximation (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  IsDivisorial2 n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, AlgOfSize2 g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def DerivativeUnitDrop : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), ContainsRationalsAndCoordinates O z → c ≠ 0 → Bounded2 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded2 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def CoordinateValuationProps : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → IsCoordinateValuation O z i → IsDivisorial2 n O

def DivisorialDerivationGrowth : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → IsDualToCoordinates D z → IsCoordinateValuation O z i → ∀ x,
    LogDerivativeBound O True (z i • D i) x ∧ ∀ j, j ≠ i → LogDerivativeBound O False (D j) x

def DerivativeClearsIntegralElements : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → IsMonicSimpleGeneratingRelation z y W → ∀ b,
    IsIntegral (ring z) b → evalRelation2 z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def DerivationDetCriterion : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (IsDualToCoordinates d u → ∀ i x, base_scale_input d (Function.update u i x) = d i x) ∧ (base_scale_input d u ≠ 0 →
      AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, IsDualToCoordinates D u ∧ ∀ u', base_scale_input d u' = base_scale_input D u' * base_scale_input d u)

def charZeroPolynomialStatement : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), IsRegularSystemAt T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises2 w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def JacobianStatement : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises2 w x → (∀ i ∉ T, aeval w (ρ i) = 0) → IsRegularSystemAt T ρ x → IsRegularSystemAt T ρ w

variable (G : ℕ → ℕ)

def BoundedAlgebraicElementCount : Prop := ∀ (E : IndependentParameterField) (g : ℕ), Fintype.card E.τ ≤ g →
  {f | AlgOfSize2 g E.y f}.Finite ∧ {f | AlgOfSize2 g E.y f}.ncard ≤ G g

def ScalarExtensionEquiv : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), HasBoundedFieldGenerators g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize2 g z (z' l)) → HasBoundedFieldGenerators (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize2 h z x → AlgOfSize2 (G h) z' x) ∧ (AlgOfSize2 h z' x → AlgOfSize2 (G h) z x)

def BoundedGeneratorExistence : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n →
    K), HasBoundedFieldGenerators g z →
  ∃ y W, IsMonicSimpleGeneratingRelation z y W ∧ UnivariateCoefficientBound (G g) W ∧ AlgOfSize2 (G g) z y

def BoundedTensorSublattice : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), HasBoundedFieldGenerators g z → IsDualToCoordinates D z →
      ContainsRationalsAndCoordinates O z → c ≠ 0 → AlgOfSize2 g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize2 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsDerivationStableDivisorialApproximation g z D O O'

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
