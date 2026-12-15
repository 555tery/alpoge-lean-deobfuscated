/- Reading edition
Proves that evaluating a height-normalized polynomial agrees with evaluating the original
when the homogenizing coordinate has zeroth coefficient one, since extra homogenizing
monomial factors evaluate to one.
-/

import P.NumberFields.H.HomogenizedWittEvaluationLaws

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist special_sets_and_minimal_closure)

private theorem prod_add_single_of_coeff_zero_eq_one {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p) (hx : (x pairGradingTwist).coeff 0 = 1) (b :
        WittMultiIndex (fun _ : ExtendedIndex2 ι Unit s => n)) (e : ℕ) :
    ((b + Finsupp.single (special_sets_and_minimal_closure n hn) e).prod fun (i : CoordIndex (fun _ :
        ExtendedIndex2 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := special_sets_and_minimal_closure n hn) (b := e) (pow_zero ((x pairGradingTwist).coeff 0))
    (h := fun (i : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (special_sets_and_minimal_closure (ι := ι) (φ := Unit) (s :=
      s) n hn).1.1).coeff (special_sets_and_minimal_closure (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem ev_homogenized_at_one : HomogenizedEvaluationAtOne := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (special_sets_and_minimal_closure n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact prod_add_single_of_coeff_zero_eq_one hn x hx a _

end ArithmeticCore.NumberFields.PositivelyHomogeneous
