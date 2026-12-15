/- Reading edition
Defines explicit size bounds, integral power coordinates with a common denominator, signed
norm polynomials and Witt evaluation vanishing conditions over integers and number fields.
-/

import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError
import P.Arithmetic.H.HeightBoundEliminationSetup
import P.Arithmetic.N.NumberFieldVanishingTransferBounds
import P.Arithmetic.U.UniformArithmeticVanishingBounds
import P.CoordinateModels.H.HomogeneousFrobeniusLiftInSpan
import P.CoordinateModels.B.BoundedExponentPrimeFactorGroups
import P.AdditionalResults.A.AbcAndUniformHeightStatements
import P.Auxiliary.A.AbcConjectureStatement

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

def coordinateHeightFactor (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def normHeightFactor (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def relationHeightFactor (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def transferBound (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (relationHeightFactor k k + normHeightFactor k + coordinateHeightFactor k)

def weightIncrement (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem sq_le_transfer_bound (k : ℕ) : k ^ 2 ≤ transferBound k := by
  have : 0 < coordinateHeightFactor k := by unfold coordinateHeightFactor; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ transferBound k := by unfold transferBound; nlinarith

structure IntegralCoordinateData (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  bezout : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  deltaHeight : ArithmeticCore.integerLogHeight Δ ≤ coordinateHeightFactor d *
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F
  coeffHeight3 : ∀ i, ArithmeticCore.integerLogHeight (f.coeff i) ≤ coordinateHeightFactor d *
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F
  hLogHouseLe3 : Real.log (max 1 (house (θ : F))) ≤ coordinateHeightFactor d *
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F
  mul_eq_sum_proj_mul : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  power_basis_coordinate_height_le :
    ∀ x a, ArithmeticCore.integerLogHeight (co x a) ≤ Real.log (max 1 (house (x : F))) + coordinateHeightFactor d *
        ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F

def homogenizeAt {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def signedNormPolynomial {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) :
    MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def IntegerNullVanishing (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ ArithmeticCore.null (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
      (fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ' i)) τ' γ'
      (fun j _ => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z') G = 0

def NumberFieldNullVanishing (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ ArithmeticCore.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (u j, i))) ^ g j) s,
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end ArithBounds.IntegralCoordinateTransfer
