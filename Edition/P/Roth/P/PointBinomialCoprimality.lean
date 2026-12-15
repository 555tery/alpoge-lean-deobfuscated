/- Reading edition
Uses homogeneity of factors and evaluation at an integer point to show that the reduced
point binomial and reduced form are relatively prime under the stated nonvanishing
conditions.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
public import Q.AdditionalResults.W.WeightedDegreeAndOrderCalculus

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial WittAuxiliary.WeightedBounds

private theorem weight_fin_two3 (a b : ℕ) (u : Fin 2 →₀ ℕ) :
    Finsupp.weight (ArithmeticCore.Roth2.wt a b) u = u 0 * a + u 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_two, ArithmeticCore.Roth2.wt]

private theorem homogeneous_left_of_nonzero_product {σ K : Type*} [Field K] {w : σ → ℕ}
    {P Q : MvPolynomial σ K} {n : ℕ} (h : (P * Q).IsWeightedHomogeneous w n) (h0 : P * Q ≠ 0) :
    ∃ k, P.IsWeightedHomogeneous w k := by
  classical
  have hP : P ≠ 0 := left_ne_zero_of_mul h0
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h0
  have hPGradNe : gradingPoly w P ≠ 0 := fun e => hP (eq_zero_of_gradingPoly_eq_zero e)
  have hQGradNe : gradingPoly w Q ≠ 0 := fun e => hQ (eq_zero_of_gradingPoly_eq_zero e)
  have hGradMul : gradingPoly w P * gradingPoly w Q = Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    refine Polynomial.ext fun j => ?_
    rw [gradingPoly_coeff, Polynomial.coeff_monomial]
    split_ifs with hj
    · subst hj
      exact h.weightedHomogeneousComponent_same
    · exact h.weightedHomogeneousComponent_ne j (fun e => hj e.symm)
  have hDegSum : (gradingPoly w P).natDegree + (gradingPoly w Q).natDegree = n := by
    rw [← Polynomial.natDegree_mul hPGradNe hQGradNe, hGradMul, Polynomial.natDegree_monomial, if_neg h0]
  have hTrailSum : (gradingPoly w P).natTrailingDegree + (gradingPoly w Q).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul hPGradNe hQGradNe, hGradMul, Polynomial.natTrailingDegree_monomial h0]
  have h1 := Polynomial.natTrailingDegree_le_natDegree (p := gradingPoly w P)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (p := gradingPoly w Q)
  refine ⟨(gradingPoly w P).natDegree, fun d hd => ?_⟩
  have hc : (gradingPoly w P).coeff (Finsupp.weight w d) ≠ 0 := by
    rw [gradingPoly_coeff]
    intro e
    have e' := WittAuxiliary.coeff_congr d e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, WittAuxiliary.coeff_zero_poly] at e'
    exact hd e'
  have h3 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have h4 := Polynomial.le_natDegree_of_ne_zero hc
  omega

private theorem eq_constant_of_weight_zero {K : Type*} [CommRing K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {P : MvPolynomial (Fin 2) K} (hP : P.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) 0) :
    P = C (P.coeff 0) := by
  classical
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu]
  · by_contra hNonzero
    have hw := hP hNonzero
    rw [weight_fin_two3] at hw
    have h0 : u 0 = 0 := by
      rcases Nat.eq_zero_or_pos (u 0) with h | h
      · exact h
      · have := Nat.mul_pos h ha
        omega
    have h1 : u 1 = 0 := by
      rcases Nat.eq_zero_or_pos (u 1) with h | h
      · exact h
      · have := Nat.mul_pos h hb
        omega
    exact hu (Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩))

private theorem eval_map_int_cast {K : Type*} [CommRing K] (x : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    eval (fun i => (x i : K)) (map (Int.castRingHom K) P) = ((eval x P : ℤ) : K) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem point_binomial_rel_prime : PointBinomialCoprimality := by
  intro p _ a b δ Φ x hD _ _ hx
  classical
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hxK : ((x 0 : ResidueFieldClosure p) * (x 1 : ResidueFieldClosure p)) * ((eval x Φ : ℤ) : ResidueFieldClosure p) ≠ 0 := by
    intro h0
    apply hx
    rw [← CharP.intCast_eq_zero_iff (ResidueFieldClosure p) p]
    push_cast
    exact h0
  have hLeftNe := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hxK).1
  have hRightNe := (mul_ne_zero_iff.1 hxK).2
  have c1 : ((x 1 : ResidueFieldClosure p)) ^ a ≠ 0 := pow_ne_zero _ hLeftNe.2
  have c2 : ((x 0 : ResidueFieldClosure p)) ^ b ≠ 0 := pow_ne_zero _ hLeftNe.1
  obtain ⟨L, hLDef⟩ : ∃ L, L = reducePolynomial p (weightedBinomial a b x) := ⟨_, rfl⟩
  rw [← hLDef]
  have hL : L = C ((x 1 : ResidueFieldClosure p) ^ a) * X 0 ^ b - C ((x 0 : ResidueFieldClosure p) ^ b) * X 1 ^ a := by
    rw [hLDef]
    first
      | (simp only [reducePolynomial, weightedBinomial, map_sub, map_mul, map_pow, map_C, map_X, eq_intCast]; done)
      | simp [reducePolynomial, weightedBinomial]
  have hNonzero : (Finsupp.single (1 : Fin 2) a) ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  have hcoeff : ∀ u, L.coeff u =
      (x 1 : ResidueFieldClosure p) ^ a * (if Finsupp.single 0 b = u then 1 else 0) -
        (x 0 : ResidueFieldClosure p) ^ b * (if Finsupp.single 1 a = u then 1 else 0) := by
    intro u
    rw [hL, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  have hcb : L.coeff (Finsupp.single 0 b) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg hNonzero]
    simpa using c1
  have hca : L.coeff (Finsupp.single 1 a) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg (Ne.symm hNonzero)]
    simpa using c2
  have hLHomogeneous : L.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (a * b) := by
    intro u hu
    rw [hcoeff] at hu
    by_cases h1 : Finsupp.single 0 b = u
    · subst h1
      rw [weight_fin_two3]
      simp
      ring
    · by_cases h2 : Finsupp.single 1 a = u
      · subst h2
        rw [weight_fin_two3]
        simp
      · rw [if_neg h1, if_neg h2] at hu
        simp at hu
  have hEvalLZero : eval (fun i => (x i : ResidueFieldClosure p)) L = 0 := by
    rw [hL]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_X]
    ring
  have hLNeZero : L ≠ 0 := by
    intro h
    rw [h, WittAuxiliary.coeff_zero_poly] at hcb
    exact hcb rfl
  intro d hDFactor hDProp
  obtain ⟨e, he⟩ := hDFactor
  have hDENe : d * e ≠ 0 := he ▸ hLNeZero
  have hiso : (d * e).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (a * b) := he ▸ hLHomogeneous
  obtain ⟨k, hk⟩ := homogeneous_left_of_nonzero_product hiso hDENe
  obtain ⟨k', hk'⟩ := homogeneous_left_of_nonzero_product (P := e) (Q := d)
    (by rw [mul_comm]; exact hiso) (by rw [mul_comm]; exact hDENe)
  have hsum : k + k' = a * b := by
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 hDENe
    rw [← (hk.mul hk') hu, hiso hu]
  have hCoeffB : (d * e).coeff (Finsupp.single 0 b) ≠ 0 := he ▸ hcb
  rw [coeff_mul] at hCoeffB
  obtain ⟨q, hq, hQCoeffNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCoeffB
  have hQOne : q.1 1 = 0 ∧ q.2 1 = 0 := by
    have hq' : q.1 + q.2 = Finsupp.single 0 b := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | exact Finset.mem_antidiagonal.1 hq | simpa using hq
    have := congrArg (fun f => f 1) hq'
    simp at this
    omega
  have hak : a ∣ k := ⟨q.1 0, by
    have hw := hk (left_ne_zero_of_mul hQCoeffNe)
    rw [weight_fin_two3, hQOne.1] at hw
    rw [← hw]
    ring⟩
  have hADvd : a ∣ k' := ⟨q.2 0, by
    have hw := hk' (right_ne_zero_of_mul hQCoeffNe)
    rw [weight_fin_two3, hQOne.2] at hw
    rw [← hw]
    ring⟩
  have hCoeffA : (d * e).coeff (Finsupp.single 1 a) ≠ 0 := he ▸ hca
  rw [coeff_mul] at hCoeffA
  obtain ⟨r, hr, hRCoeffNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCoeffA
  have hr0 : r.1 0 = 0 ∧ r.2 0 = 0 := by
    have hr' : r.1 + r.2 = Finsupp.single 1 a := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hr | exact Finset.mem_antidiagonal.1 hr | simpa using hr
    have := congrArg (fun f => f 0) hr'
    simp at this
    omega
  have hBDvd : b ∣ k := ⟨r.1 1, by
    have hw := hk (left_ne_zero_of_mul hRCoeffNe)
    rw [weight_fin_two3, hr0.1] at hw
    rw [← hw]
    ring⟩
  have hbDvd : b ∣ k' := ⟨r.2 1, by
    have hw := hk' (right_ne_zero_of_mul hRCoeffNe)
    rw [weight_fin_two3, hr0.2] at hw
    rw [← hw]
    ring⟩
  obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.wittAdditionPullback hak hBDvd
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.wittAdditionPullback hADvd hbDvd
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hij : i + j = 1 := by
    have h' : a * b * (i + j) = a * b * 1 := by rw [mul_add, ← hi, ← hj, hsum, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hpos h'
  have hDNe : d ≠ 0 := left_ne_zero_of_mul hDENe
  have he0 : e ≠ 0 := right_ne_zero_of_mul hDENe
  rcases Nat.eq_zero_or_pos i with hI | hI
  ·
    have hkReal : k = 0 := by rw [hi, hI, mul_zero]
    rw [hkReal] at hk
    have hCoeffCases := eq_constant_of_weight_zero ha hb hk
    have hc : d.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at hCoeffCases
      exact hDNe hCoeffCases
    rw [hCoeffCases]
    exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 hc)
  ·
    exfalso
    have hkReal : k' = 0 := by
      have : j = 0 := by omega
      rw [hj, this, mul_zero]
    rw [hkReal] at hk'
    have heC := eq_constant_of_weight_zero ha hb hk'
    have hc : e.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at heC
      exact he0 heC
    have hEvalZero : eval (fun i => (x i : ResidueFieldClosure p)) d = 0 := by
      have h' := hEvalLZero
      rw [he, map_mul, heC, eval_C] at h'
      exact (mul_eq_zero.1 h').resolve_right hc
    obtain ⟨g, hg⟩ := hDProp
    have h' := congrArg (eval (fun i => (x i : ResidueFieldClosure p))) hg
    rw [map_mul, hEvalZero, zero_mul, reducePolynomial, eval_map_int_cast] at h'
    exact hRightNe h'

end ArithmeticCore.Roth2.MonicPolynomialData
