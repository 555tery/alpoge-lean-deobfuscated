/- Reading edition
Develops arithmetic rules for polynomial and exponential bounds and uses them to certify
an explicit upper bound of 2 raised to (a + N + d + 2)¹⁶⁰⁰⁰.
-/

import P.Arithmetic.D.DoubleExponentialPrimeDefectBound
import P.Arithmetic.E.ExplicitComputableMainBounds

namespace ArithmeticCore.D.ExplicitConstantsForm2

def Poly (y e a : ℕ) : Prop := a ≤ (y + 2) ^ e
def ExpPoly (y e a : ℕ) : Prop := a ≤ 2 ^ (y + 2) ^ e

variable {y e e' a b : ℕ}

theorem Poly.mono (h : Poly y e a) (he : e ≤ e') : Poly y e' a := h.trans (Nat.pow_le_pow_right (by omega) he)
theorem Poly.const (e : ℕ) (h : a ≤ 2 ^ e) : Poly y e a := h.trans (Nat.pow_le_pow_left (by omega) e)
theorem Poly.mul (h : Poly y e a) (h' : Poly y e' b) : Poly y (e + e') (a * b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm
theorem Poly.add (h : Poly y e a) (h' : Poly y e' b) : Poly y (max e e' + 1) (a + b) := by
  have h₁ : a ≤ _ := h.mono (le_max_left e e')
  have h₂ : b ≤ _ := h'.mono (le_max_right e e')
  rw [Poly, pow_succ, mul_add]
  omega
theorem Poly.sub2 (h : Poly y e a) : Poly y e (a - b) := (Nat.sub_le _ _).trans h
theorem Poly.pow (h : Poly y e a) : Poly y (e * b) (a ^ b) := (Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm
theorem Poly.two_pow (h : Poly y e a) : ExpPoly y e (2 ^ a) := Nat.pow_le_pow_right two_pos h
theorem Poly.to_exp_poly (h : Poly y e a) : ExpPoly y e a := Nat.lt_two_pow_self.le.trans h.two_pow
theorem ExpPoly.mono (h : ExpPoly y e a) (he : e ≤ e') : ExpPoly y e' a := h.trans (Poly.two_pow (Poly.mono le_rfl he))
theorem ExpPoly.mul (h : ExpPoly y e a) (h' : ExpPoly y e' b) : ExpPoly y (max e e' + 1) (a * b) :=
  ((Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm).trans (Poly.add (y := y) le_rfl le_rfl).two_pow
theorem ExpPoly.add (h : ExpPoly y e a) (h' : ExpPoly y e' b) : ExpPoly y (max e e' + 1) (a + b) :=
  have two : ∀ e, 2 ≤ 2 ^ (y + 2) ^ e := fun e => Nat.le_self_pow (by positivity) 2
  ((Nat.add_le_add h h').trans (Nat.add_le_mul (two e) (two e'))).trans (ExpPoly.mul (y := y) le_rfl le_rfl)
theorem ExpPoly.sub2 (h : ExpPoly y e a) : ExpPoly y e (a - b) := (Nat.sub_le _ _).trans h
theorem ExpPoly.pow (h : ExpPoly y e a) (h' : Poly y e' b) : ExpPoly y (e + e') (a ^ b) :=
  ((Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm).trans (Poly.mul (y := y) le_rfl h').two_pow
theorem ExpPoly.factorial2 (h : Poly y e a) : ExpPoly y (e + e) a.factorial := (Nat.factorial_le_pow a).trans (h.to_exp_poly.pow h)

theorem default_constant_le_exp_poly (a N d : ℕ) :
    HasBoundedAlgebraicRelation4 PrimeDefectBounds.exponentialBound importedBlockSize (combinedHeightThreshold2 cubicBound) a N d ≤ 2 ^ (a + N + d + 2) ^ 16000 := by
  have var : ∀ {x}, x ≤ a + N + d → Poly (a + N + d) 1 x := fun h => by rw [Poly, pow_one]; omega
  have ha := var (x := a) (by omega)
  have hN := var (x := N) (by omega)
  have hd := var (x := d) (by omega)
  have hFactorEq2 := ha.to_exp_poly
  have hCancel3 := hN.to_exp_poly
  have productNorm := hd.to_exp_poly
  generalize a + N + d = y at ha hN hd hFactorEq2 hCancel3 productNorm ⊢
  have h : Poly y 190 (importedBlockSize (scaledPrimeThreshold a N d)) ∧ ExpPoly y 100 (combinedHeightThreshold2 cubicBound a N d) := by
    delta importedBlockSize importedCRel importedNormFormConstant importedPrimitiveElementConstant scaledPrimeThreshold hCompat8 combinedHeightThreshold2 combinedFactorBound combinedConst combinedBound2 combinedHeightConstant resultantHeightConstant quarticBound eliminationHeightConstant
      quadBound cubicBound combinedDegreeBound degreeBoundFn resultantDegreeSum differentialColumnCount sexticBound syzygyColumnCount
      degreeBound17 baseMultiplicity
    refine ⟨?_, ?_⟩
    all_goals
      first | with_reducible apply Poly.mono | with_reducible apply ExpPoly.mono
      case h =>
        repeat' with_reducible first
          | assumption | apply Poly.add | apply Poly.mul | apply Poly.sub2 | apply Poly.pow | apply ExpPoly.add
          | apply ExpPoly.mul | apply ExpPoly.sub2 | apply ExpPoly.pow | apply ExpPoly.factorial2 | apply Poly.to_exp_poly
          | exact Poly.const 1 (by decide) | exact Poly.const 3 (by decide) | exact Poly.const 7 (by decide)
      decide
  have hB : ExpPoly y _ (PrimeDefectBounds.exponentialBound (importedBlockSize (scaledPrimeThreshold a N d))) := (h.1.add (Poly.const 1 le_rfl)).pow.two_pow
  have one : ExpPoly y 1 1 := (Poly.const 1 one_le_two).to_exp_poly
  exact (h.2.mul ((hB.add ((hB.add one).mul h.1.to_exp_poly)).add one)).mono (by norm_num)

end ArithmeticCore.D.ExplicitConstantsForm2

namespace ArithmeticCore.D

theorem explicit_constants_bound : WeightedCurveHeightBoundFamily fun a N d => 2 ^ (a + N + d + 2) ^ 16000 :=
  fun a N d F _ _ hF G α β lam hD s t hst =>
    (bounds_of_block_size PrimeDefectBounds.uniform_integer_vanishing_default number_field_vanishing_reduction (combinedHeightThreshold_holds explicit_lift_bound_holds) single_witt_witness embedding_product_nonvanishing_holds a N d F hF G α β lam hD s t
      hst).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ExplicitConstantsForm2.default_constant_le_exp_poly a N d)) (by
        have h₀ : ∀ x : F, 0 ≤ StatementData.ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
        have h₁ : 0 ≤ nestedCoeffHeightSum G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h₀ _
        have h₂ : 0 ≤ multivariateCoeffHeightSum lam := Finset.sum_nonneg fun _ _ => h₀ _
        have h₃ : 1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := HeightElimination.one_le_lD2 F
        linarith [h₀ α, h₀ β]))

end ArithmeticCore.D
