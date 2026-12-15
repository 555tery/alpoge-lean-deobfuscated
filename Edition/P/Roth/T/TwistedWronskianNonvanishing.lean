/- Reading edition
Uses that the p-th iterate acts as a scaled derivative to prove linear independence of
iterates and hence nonvanishing of the twisted Wronskian determinant for low degree Q.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
public import P.CoordinateModels.S.SaturationAndDerivationIterates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting

section importedLogarithmicGeneralBound
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}

theorem iterate_mul_eq_scaled_derivative_iterate {p : ℕ} {c : A}
    (hTPow5 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hTPow5, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem iterates_linearIndependent (h : IsSplitGadget T) {c : A} (hc : c ≠ 0)
    (hTPow5 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hCoordinateDependence
  obtain ⟨m, hm, hWitness⟩ := exists_mem_saturation_of_not_linearIndependent (fun i => T^[i] f) hCoordinateDependence
  refine absurd (card_le_of_mem_saturation (v := fun i : Fin m => T^[i] f) (linearIndependent_derivatives hf hp) fun i => ?_)
    (not_le.2 hm)
  refine mem_saturation_of_smul (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← iterate_mul_eq_scaled_derivative_iterate hTPow5]
  exact iterate_mem_saturation T h.smul hWitness _

theorem iterate_coeff_matrix_det_ne_zero (h : IsSplitGadget T) {c : A} (hc : c ≠ 0)
    (hTPow5 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hgVecMulZero⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (iterates_linearIndependent h hc hTPow5 hf hp) g ?_))
  rw [sum_smul_eq_sum_monomial fun i => h.natDegree_iterate_le f i, hgVecMulZero]
  simp

end importedLogarithmicGeneralBound

section delta5
variable (p : ℕ) [Fact p.Prime]

theorem twisted_derivative_C2 (b : ℕ) (q : BivariatePolynomial p) : twistedDerivative p b (Polynomial.C q) =
    Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [twistedDerivative, Polynomial.sum_C_index]

theorem twisted_derivative_X2 (b : ℕ) :
    twistedDerivative p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : ResidueFieldClosure p) *
        MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [twistedDerivative, Polynomial.sum_X_index]

def twistedDerivativeAddHom (hReduction29 : TwistedDerivativeLaws) (b : ℕ) : AuxiliaryPolynomial2 p →+ AuxiliaryPolynomial2 p :=
  AddMonoidHom.mk' (twistedDerivative p b) fun f g => (hReduction29 p 0 b 0 f g).2.2.2

theorem twisted_derivative_isSplitGadget (hReduction29 : TwistedDerivativeLaws) (b : ℕ) :
    IsSplitGadget (twistedDerivativeAddHom p hReduction29 b) where
  mul f g := by
    change twistedDerivative p b (f * g) = f * twistedDerivative p b g + g * twistedDerivative p b f
    rw [(hReduction29 p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, twisted_derivative_C2 p b q⟩
  var := ⟨_, twisted_derivative_X2 p b⟩

end delta5

theorem twisted_wronskian_det_ne_zero (hPremise2 : TwistedDerivativePrimeIterate) (hReduction29 :
    TwistedDerivativeLaws) : TwistedDeterminantNonvanishing := by
  intro p _ b T Q hNonneg6 hDistSwap hQ hT hTPow5
  subst hT
  haveI : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  haveI : CharP (BivariatePolynomial p) p := charP_of_injective_algebraMap (algebraMap (ResidueFieldClosure p)
      (BivariatePolynomial p)).injective p
  have hb : (b : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueFieldClosure p) p]
    exact fun h => absurd (Nat.le_of_dvd hNonneg6 h) (not_le.2 hDistSwap)
  have hc : (MvPolynomial.C (b : ResidueFieldClosure p) * MvPolynomial.X 1 ^ p : BivariatePolynomial p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact iterate_coeff_matrix_det_ne_zero (twisted_derivative_isSplitGadget p hReduction29 b) hc (hPremise2 p b) hQ hTPow5

end ArithmeticCore.Roth2.MonicPolynomialData
