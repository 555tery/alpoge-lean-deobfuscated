/- Reading edition
Proves that multiplying coordinates by Teichmüller powers of c scales each monomial by c
to its weight, so exact-weight polynomials scale by c^N.
-/

import P.NumberFields.H.HomogenizedWittEvaluationLaws

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 extendedWeightNat scaledCoordWeight scaledWeightExact)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem teichmuller_weight_mul_coeff (k : ℕ) (τ : ι → ℝ) (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p)
    (c : PrimeCoordinates.PrimeFieldClosure p) (l : ExtendedIndex2 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ extendedWeightNat n k τ l) * x l).coeff j = c ^ (extendedWeightNat n k τ l *
        p ^ j) * (x l).coeff j := by
  rw [WittAuxiliary.teichmuller_mul_coeff2, ← pow_mul]

private theorem ev_monomial_teichmuller_scale (k : ℕ) (τ : ι → ℝ) (x : ExtendedIndex2 ι Unit s →
    ResidueClosureWittVectors p) (c : PrimeCoordinates.PrimeFieldClosure p)
    (a : WittMultiIndex (fun _ : ExtendedIndex2 ι Unit s => n)) (r : PrimeCoordinates.PrimeFieldClosure p) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ extendedWeightNat n k τ l) * x l) (monomial a r) =
      c ^ scaledCoordWeight p n k τ a * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s =>
          n) x (monomial a r) := by
  simp only [ev, aeval_monomial, teichmuller_weight_mul_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (extendedWeightNat n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ scaledCoordWeight p n k τ a := by
    simp only [ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem ev_scale_of_exact_weight : ExactWeightScalingLaw := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, scaledCoordWeight p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ev_monomial_teichmuller_scale, hsupp a ha]

end ArithmeticCore.NumberFields.PositivelyHomogeneous
