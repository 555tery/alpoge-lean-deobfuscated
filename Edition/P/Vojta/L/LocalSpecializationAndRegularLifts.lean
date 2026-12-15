/- Reading edition
Defines local specialization points, derivation frames with rational specialization data,
logarithmic derivative rows, and a lifting condition preserving algebraic independence of
free coordinates.
-/

import P.Vojta.S.SizedDerivationFrame
import P.Vojta.R.RationalPlaceNormAndMatrix

section

noncomputable section
namespace ArithmeticCore.V.HeightBounds3
open StatementData NumberField MvPolynomial Module Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria
open ArithmeticCore.V.AbcCriteria.RationalPlaces (stageFactor)
open Fintype (card)

def InvMemOfValNeZero {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

structure GaussianRayAgreement : Type 1 extends DerivationFrame where
  γ : Type
  ι : Type
  [fintypeGamma : Fintype γ]
  [fintypeIota : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : RationalPoint2 K ℚ
  isLocal : InvMemOfValNeZero z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] GaussianRayAgreement.fintypeGamma GaussianRayAgreement.fintypeIota

namespace GaussianRayAgreement
variable (X : GaussianRayAgreement)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def Size2 (g : ℕ) : Prop := BoundedFieldSetup g X.toDerivationFrame X.y X.c X.w

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

end GaussianRayAgreement

variable (G G' : ℕ → ℕ)

end ArithmeticCore.V.HeightBounds3

end

end

section

noncomputable section
namespace ArithmeticCore.V.HeightBounds3.SubstMap
open StatementData NumberField MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def RegularSystemExtension : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : RationalPoint2 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → IsRegularSystemAt T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : RationalPoint2 K' F), InvMemOfValNeZero z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
          (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

end ArithmeticCore.V.HeightBounds3.SubstMap

end

end
