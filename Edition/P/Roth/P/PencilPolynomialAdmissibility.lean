/- Reading edition
Proves that for coprime positive weights with ab < p and a point with p not dividing x0x1,
the reduction of the associated degree ab polynomial gives an admissible linear
polynomial.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem C_mul_isWeightedHomogeneous2 {w : Fin 2 → ℕ} {φ : BivariatePolynomial p} {δ : ℕ} (c : ResidueFieldClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem prime_X_zero : Prime (X 0 : BivariatePolynomial p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (ResidueFieldClosure p))
  rw [← finSuccEquiv_X_zero (R := ResidueFieldClosure p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (ResidueFieldClosure p) 1).toMulEquiv).mp h

theorem pencil_polynomial_admissible (hSource5 : AuxiliaryLinearDerivativeIdentities) : PointBinomialLinearAdmissibility := by
  intro p _ a b x ha hb _ habLtP hx
  haveI : DecompositionMonoid (BivariatePolynomial p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BivariatePolynomial p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BivariatePolynomial p); exact inferInstance)
  have hKAux : (b : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueFieldClosure p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have hx0Ne3 : ((x 0 : ℤ) : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (ResidueFieldClosure p) p]
    exact fun h => hx (h.mul_right (x 1))
  have hx1Ne : ((x 1 : ℤ) : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (ResidueFieldClosure p) p]
    exact fun h => hx (h.mul_left (x 0))
  have hReduceLogDeriv : reducePolynomial p (weightedBinomial a b x) =
      C (((x 1 : ℤ) : ResidueFieldClosure p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : ResidueFieldClosure p) ^ b) * X 1 ^ a := by
    simp [reducePolynomial, weightedBinomial]
  have hpd : pderiv 0 (reducePolynomial p (weightedBinomial a b x)) = C ((b : ResidueFieldClosure p) * ((x 1 :
      ℤ) : ResidueFieldClosure p) ^ a) * X 0 ^ (b - 1) := by
    rw [hReduceLogDeriv, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : ResidueFieldClosure p) * ((x 1 : ℤ) : ResidueFieldClosure p) ^ a ≠ 0 := mul_ne_zero hKAux (pow_ne_zero _ hx1Ne)
  have hX : ¬ (X 0 : BivariatePolynomial p) ∣ reducePolynomial p (weightedBinomial a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → ResidueFieldClosure p)) he
    rw [hReduceLogDeriv] at h
    simp [zero_pow hb.ne', hx0Ne3] at h
  have hRelPrimeX : IsRelPrime (X 0 : BivariatePolynomial p) (reducePolynomial p (weightedBinomial a b x)) := by
    intro d hFieldAux hDerivAux
    obtain ⟨e, he⟩ := hFieldAux
    rcases prime_X_zero.irreducible.isUnit_or_isUnit he with hd | hu
    · exact hd
    · exact absurd (dvd_trans ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ hDerivAux) hX
  have hRelPrimeConst : IsRelPrime (C ((b : ResidueFieldClosure p) * ((x 1 : ℤ) : ResidueFieldClosure p) ^ a) :
      BivariatePolynomial p) (reducePolynomial p (weightedBinomial a b x)) :=
    fun d hd _ => isUnit_of_dvd_unit hd ((Ne.isUnit hc).map C)
  refine ⟨(C ((b : ResidueFieldClosure p) * ((x 1 : ℤ) : ResidueFieldClosure p) ^ a) * X 0 ^ (b - 1)) ^ p,
    C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p (weightedBinomial a b x),
    -(C (b : ResidueFieldClosure p) * X 1 ^ p * pderiv 0 (reducePolynomial p (weightedBinomial a b x))),
        p • ((b - 1) • ArithmeticCore.Roth2.wt a b 0), ?_,
    (C_mul_isWeightedHomogeneous2 _ ((isWeightedHomogeneous_X (ResidueFieldClosure p)
        (ArithmeticCore.Roth2.wt a b) 0).pow (b - 1))).pow p,
    (hRelPrimeConst.mul_left hRelPrimeX.pow_left).pow_left, ?_⟩
  · rw [firstAuxiliaryLinear, hpd]
  · rw [(hSource5 p a b 0 (weightedBinomial a b x)).1, ← map_neg]
    congr 1
    ring

end ArithmeticCore.Roth2.MonicPolynomialData
