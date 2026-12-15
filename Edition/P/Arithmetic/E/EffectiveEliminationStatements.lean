/- Reading edition
Defines nested evaluation, bounded algebraicity, nondegenerate Witt points and descent
data, and states the elimination, Hensel lifting, remainder, counting, witness and
projection propositions linked by growth functions.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

def evalNested {τ R : Type} [CommRing R] (w : τ → R) (x : R) (ν : Polynomial (MvPolynomial τ ℤ)) : R :=
  ν.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom x

def isAlgebraicBounded (g : ℕ) {τ R : Type} [CommRing R] (w : τ → R) (x : R) : Prop :=
  ∃ ν : Polynomial (MvPolynomial τ ℤ), UnivariateCoefficientBound g ν ∧ (∃ k, aeval w (ν.coeff k) ≠ 0) ∧ evalNested w x ν = 0

def allBounded (g : ℕ) {ι : Type} (S : Set (MvPolynomial ι ℤ)) : Prop := ∀ q ∈ S, Bounded2 g q

def IsCommonZero2 {ι R : Type} [CommRing R] (S : Set (MvPolynomial ι ℤ)) (x : ι → R) : Prop := ∀ q ∈ S, aeval x q = 0

def isNondegenerateWittPoint {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (x : ι → WittVector p K) : Prop := IsCommonZero2 S x ∧ (aeval x D).coeff 0 ≠ 0

structure AlgebraicPresentation (ι : Type) where
  T : Finset ι
  ν : {l // l ∉ T} → Polynomial (MvPolynomial T ℤ)
  E : MvPolynomial ι ℤ

namespace AlgebraicPresentation
variable {ι : Type} (𝒟 : AlgebraicPresentation ι)

def rel (l : {l // l ∉ 𝒟.T}) : MvPolynomial ι ℤ := evalNested (fun i : 𝒟.T => X i.1) (X l.1) (𝒟.ν l)

variable [Fintype ι] [DecidableEq ι]

def derivativeProduct : MvPolynomial ι ℤ := ∏ l, evalNested (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l))

def lead : MvPolynomial ι ℤ := ∏ l, rename Subtype.val (𝒟.ν l).leadingCoeff

structure Bounds19 (g : ℕ) : Prop where
  card_le : card ι ≤ g
  bounded : ∀ l, UnivariateCoefficientBound g (𝒟.ν l)
  pos : ∀ l, 0 < (𝒟.ν l).natDegree
  normalization2 : Bounded2 g 𝒟.E
  normalizedBound : 𝒟.derivativeProduct ∣ 𝒟.E
  normalizedSpec : 𝒟.lead ∣ 𝒟.E

omit [Fintype ι] [DecidableEq ι] in
structure IsLocalPresentation {F : Type} [CommRing F] (t : ι → F) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) : Prop where
  zero : IsCommonZero2 (Set.range 𝒟.rel) t
  ne_zero : aeval t 𝒟.E ≠ 0
  dvd : D ∣ 𝒟.E
  inside : ∀ (R : Type) [CommRing R] [IsDomain R] (x : ι → R), IsCommonZero2 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 →
    IsCommonZero2 S x
end AlgebraicPresentation

def pseudoDivisionBound : Prop := ∀ (τ : Type) (g e j : ℕ) (ν : Polynomial (MvPolynomial τ ℤ)), UnivariateCoefficientBound g ν →
  0 < ν.natDegree → j ≤ e → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ e * Polynomial.X ^ j = q * ν + r ∧ r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      (∀ k, Bounded2 (e * (g + 1)) (q.coeff k) ∧ Bounded2 (e * (g + 1)) (r.coeff k)) ∧ (j < ν.natDegree → q = 0)

def algebraicOfExceptional : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (t : ι → F),
  Exceptional2 g (fun l : T => t l) → ∃ i ∈ T, isAlgebraicBounded g (fun l : T.erase i => t l) (t i)

def henselLiftStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (ν : Polynomial (WittVector p K)) (a : K), ν.leadingCoeff.coeff 0 ≠ 0 → ν.eval₂ WittVector.constantCoeff a = 0 →
    (Polynomial.derivative ν).eval₂ WittVector.constantCoeff a ≠ 0 → ∃ y, ν.eval y = 0 ∧ y.coeff 0 = a

variable (G : ℕ → ℕ)

def remainderBound : Prop := ∀ (τ : Type) (g : ℕ) (ν h : Polynomial (MvPolynomial τ ℤ)), UnivariateCoefficientBound g ν →
  UnivariateCoefficientBound g h → 0 < ν.natDegree → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ g * h = q * ν + r ∧ r.natDegree < ν.natDegree ∧ UnivariateCoefficientBound (G g) r

def BoundedMonicElimination : Prop := ∀ (τ β : Type) [Fintype β] (g : ℕ) (ν : β → Polynomial (MvPolynomial τ ℤ))
  (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)), card β ≤ g → (∀ b, UnivariateCoefficientBound g (ν b) ∧ 0 < (ν b).natDegree) →
  UnivariateCoefficientBound g h → h.Monic → ∃ (χ : Polynomial (MvPolynomial τ ℤ)) (e : ℕ), UnivariateCoefficientBound (G g) χ ∧
    χ.leadingCoeff = (∏ b, (ν b).leadingCoeff) ^ e ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (w : τ → R) (x : β → R)
      (z : R), (∀ b, evalNested w (x b) (ν b) = 0) → evalNested (Sum.elim x w) z h = 0 → evalNested w z χ = 0

def BoundedSimpleRootWitness : Prop := ∀ (τ F : Type) [Field F] [CharZero F] (g : ℕ) (w : τ → F) (x : F), isAlgebraicBounded g w x →
  ∃ ν : Polynomial (MvPolynomial τ ℤ), UnivariateCoefficientBound (G g) ν ∧ 0 < ν.natDegree ∧ aeval w ν.leadingCoeff ≠ 0 ∧
    evalNested w x ν = 0 ∧ evalNested w x (Polynomial.derivative ν) ≠ 0

def BoundedAlgebraicityErase : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (i : ι)
  (t : ι → F) (x : F), i ∈ T → isAlgebraicBounded g (fun l : T.erase i => t l) (t i) → isAlgebraicBounded g (fun l : T => t l) x →
    isAlgebraicBounded (G g) (fun l : T.erase i => t l) x

def boundedPolynomialsFinite : Prop := ∀ (ι : Type) [Fintype ι] (g : ℕ), card ι ≤ g →
  ∃ s : Finset (MvPolynomial ι ℤ), s.card ≤ G g ∧ ∀ q, Bounded2 g q → q ∈ s

def BoundedPresentationOrExceptional : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F) (T : Finset ι), card ι ≤ g → allBounded g S →
  Bounded2 g D → IsCommonZero2 S t → aeval t D ≠ 0 → (∀ l ∉ T, isAlgebraicBounded g (fun i : T => t i) (t l)) →
    (∃ 𝒟 : AlgebraicPresentation ι, 𝒟.Bounds19 (G g) ∧ 𝒟.IsLocalPresentation t S D) ∨ Exceptional2 (G g) fun i : T => t i

def sharpWitnessExists : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F), card ι ≤ g → allBounded g S → Bounded2 g D →
  IsCommonZero2 S t → aeval t D ≠ 0 → ∃ 𝒟 : AlgebraicPresentation ι, 𝒟.Bounds19 (G g) ∧ 𝒟.IsLocalPresentation t S D

def projectionLifts {μ ι : Type} [Fintype μ] [Fintype ι] (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F),
    card μ + card ι ≤ g → allBounded g S → Bounded2 g D → IsCommonZero2 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), allBounded (G g) S' ∧ Bounded2 (G g) D' ∧
      IsCommonZero2 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
        [CharP K p] (y : μ → WittVector p K), isNondegenerateWittPoint S' D' y → ∃ x, isNondegenerateWittPoint S D x ∧ x ∘ e = y

def OptionProjectionLifts : Prop := ∀ (μ : Type) [Fintype μ], projectionLifts G (some : μ → Option μ)

def projectionLiftAll : Prop := ∀ (μ ι : Type) [Fintype μ] [Fintype ι] (e : μ → ι), projectionLifts G e

def remainderBoundFromLift : Prop := pseudoDivisionBound → ∀ G G', Lift G G' → remainderBound G'
def MonicEliminationOfPseudoDivision : Prop := pseudoDivisionBound → ∀ G G', Lift G G' → BoundedMonicElimination G'
def SimpleRootWitnessOfLift : Prop := ∀ G G', Lift G G' → BoundedSimpleRootWitness G'
def AlgebraicityEraseOfElimination : Prop := ∀ G G', Lift G G' → BoundedMonicElimination G → BoundedSimpleRootWitness G →
    BoundedAlgebraicityErase G'
def finiteCountFromLift : Prop := ∀ G G', Lift G G' → boundedPolynomialsFinite G'
def PresentationDichotomyOfElimination : Prop := ∀ G G', Lift G G' → BoundedMonicElimination G →
    BoundedSimpleRootWitness G → boundedPolynomialsFinite G → BoundedPresentationOrExceptional G'
def SharpWitnessOfPresentationDichotomy : Prop := algebraicOfExceptional → ∀ G G', IteratedLift 1 G G' →
    BoundedAlgebraicityErase G → BoundedPresentationOrExceptional G → sharpWitnessExists G'
def OptionProjectionLiftsOfHensel : Prop := henselLiftStatement → ∀ G G', Lift G G' → remainderBound G →
    BoundedMonicElimination G → BoundedSimpleRootWitness G →
  boundedPolynomialsFinite G → OptionProjectionLifts G'
def projectionGeneralization : Prop := ∀ G G', IteratedLift 1 G G' → OptionProjectionLifts G → projectionLiftAll G'

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
