/- Reading edition
Defines a four-polynomial integer system attached to a short Weierstrass point, bounds
degrees and coefficient sizes of its pieces, and verifies the system condition at the
given point and derivation values.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
public import P.Consequences.W.WeierstrassLocalRatioEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

def curveAuxPolynomials : Fin 4 → MvPolynomial (Fin 5 ⊕ Unit ⊕ Fin 4) ℤ :=
  ![MvPolynomial.X (.inr (.inr 0)) ^ 2 - MvPolynomial.X (.inr (.inl ())) ^ 3 -
      MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) - MvPolynomial.X (.inl 1),
    2 * MvPolynomial.X (.inr (.inr 1)) - 3 * MvPolynomial.X (.inr (.inl ())) ^ 2 - MvPolynomial.X (.inl 0),
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 3)) ^ 2 - 2 * MvPolynomial.X (.inr (.inr 3)) + 1 -
      MvPolynomial.X (.inr (.inl ())) ^ 3 - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) -
      MvPolynomial.X (.inl 1)]

variable {F : Type} [Field F]

def curveParamValues (a b c : F) : Fin 5 → F := ![a, b, c, 6, 4 * a ^ 3 + 27 * b ^ 2]

def curvePointValues (a x y : F) : Unit ⊕ Fin 4 → F :=
  Sum.elim (fun _ => x) ![y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def curveDerivationValues (a x y : F) : Unit → Unit ⊕ Fin 4 → F :=
  fun _ => Sum.elim (fun _ => 1) ![(3 * x ^ 2 + a) / (2 * y), 3 * x, 1, (3 * x ^ 2 + a) / (2 * y)]

def coordinateIndex2 : Fin 5 → Unit ⊕ Fin 4 := ![.inl (), .inr 0, .inr 1, .inr 2, .inr 3]

theorem pointValues_comp_index_eq (a x y : F) (i : Fin 5) :
    curvePointValues a x y (coordinateIndex2 i) = auxCoordinates a x y i := by
  fin_cases i <;> simp [curvePointValues, coordinateIndex2, auxCoordinates]

theorem determinant_eq_reciprocal_values (a x y : F) (i : Fin 5) :
    tangentLogMinor (curvePointValues a x y) (curveDerivationValues a x y) (fun _ => coordinateIndex2 i) = auxRatios a x y i := by
  rw [tangentLogMinor, Matrix.det_unique]
  fin_cases i <;> simp [curvePointValues, coordinateIndex2, curveDerivationValues, auxRatios]
  · rw [div_div]; ring
  · rw [div_div_eq_mul_div]; ring
  · rw [div_div]

private def DegreeAndCoeffSumBound {σ : Type} (d s : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ d ∧ ∑ m ∈ P.support, (P.coeff m).natAbs ≤ s

private lemma sum_nat_abs_coeff_add_le3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  have hP : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hQ : ∑ m ∈ Q.support, (Q.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hPQ : ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs =
      ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma DegreeAndCoeffSumBound.add {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : DegreeAndCoeffSumBound d s P)
    (hQ : DegreeAndCoeffSumBound d t Q) : DegreeAndCoeffSumBound d (s + t) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le hP.1 hQ.1),
    (sum_nat_abs_coeff_add_le3 P Q).trans (Nat.add_le_add hP.2 hQ.2)⟩

private lemma DegreeAndCoeffSumBound.neg2 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : DegreeAndCoeffSumBound d s P) :
    DegreeAndCoeffSumBound d s (-P) := by
  refine ⟨(MvPolynomial.totalDegree_neg P).le.trans hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

private lemma DegreeAndCoeffSumBound.sub2 {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : DegreeAndCoeffSumBound d s P)
    (hQ : DegreeAndCoeffSumBound d t Q) : DegreeAndCoeffSumBound d (s + t) (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg2

private lemma sum_nat_abs_coeff_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    ∑ n ∈ (MvPolynomial.monomial m c).support, ((MvPolynomial.monomial m c).coeff n).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [MvPolynomial.support_monomial, hc]

private lemma bounded_X_pow2 {σ : Type} {d n : ℕ} (hn : n ≤ d) (i : σ) :
    DegreeAndCoeffSumBound d 1 (MvPolynomial.X i ^ n : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_X_pow i n).le.trans hn, ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, sum_nat_abs_coeff_monomial]; rfl

private lemma bounded_X6 {σ : Type} {d : ℕ} (hd : 1 ≤ d) (i : σ) :
    DegreeAndCoeffSumBound d 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simpa using bounded_X_pow2 hd i

private lemma bounded_X_mul_X {σ : Type} {d : ℕ} (hd : 2 ≤ d) (i j : σ) :
    DegreeAndCoeffSumBound d 1 (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hd
  · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, sum_nat_abs_coeff_monomial]; rfl

private lemma bounded_one5 {σ : Type} (d : ℕ) : DegreeAndCoeffSumBound d 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨MvPolynomial.totalDegree_one.le.trans (Nat.zero_le d), ?_⟩
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, sum_nat_abs_coeff_monomial]; rfl

private lemma DegreeAndCoeffSumBound.two_mul2 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : DegreeAndCoeffSumBound d s P) :
    DegreeAndCoeffSumBound d (s + s) (2 * P) := by
  rw [_root_.two_mul]; exact hP.add hP

private lemma DegreeAndCoeffSumBound.three_mul {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : DegreeAndCoeffSumBound d s P) :
    DegreeAndCoeffSumBound d (s + s + s) (3 * P) := by
  rw [show (3 : MvPolynomial σ ℤ) * P = P + P + P by ring]; exact (hP.add hP).add hP

theorem curveAuxPolynomials_bounded {g : ℕ} (hg : 3 ≤ g) (i : Fin 4) : Bounded2 g (curveAuxPolynomials i) := by
  have hEightLe : 8 ≤ 2 ^ g := (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right two_pos hg)
  suffices h : ∃ s ≤ 8, DegreeAndCoeffSumBound 3 s (curveAuxPolynomials i) from
    let ⟨s, hs, h⟩ := h; ⟨h.1.trans hg, h.2.trans (hs.trans hEightLe)⟩
  fin_cases i <;> simp only [curveAuxPolynomials]
  · exact ⟨_, by norm_num, (((bounded_X_pow2 (by norm_num) _).sub2 (bounded_X_pow2 (by norm_num) _)).sub2
      (bounded_X_mul_X (by norm_num) _ _)).sub2 (bounded_X6 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, (((bounded_X6 (by norm_num) _).two_mul2).sub2
      ((bounded_X_pow2 (by norm_num) _).three_mul)).sub2 (bounded_X6 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, ((bounded_X6 (by norm_num) _).sub2 (bounded_X6 (by norm_num) _)).sub2 (bounded_one5 _)⟩
  · exact ⟨_, by norm_num, (((((bounded_X_pow2 (by norm_num) _).sub2 (bounded_X6 (by norm_num) _).two_mul2).add
      (bounded_one5 _)).sub2 (bounded_X_pow2 (by norm_num) _)).sub2 (bounded_X_mul_X (by norm_num) _ _)).sub2
      (bounded_X6 (by norm_num) _)⟩

private lemma pderiv_ofNat_eq_zero {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ ℤ) = 0 := by
  rw [← map_ofNat MvPolynomial.C n, MvPolynomial.pderiv_C]

theorem curve_aux_system_holds [CharZero F] {a b x y : F} (c : F) (hReduction : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) : IsRegularPointWithTangentBasis curveAuxPolynomials (curveParamValues a b c) (curvePointValues a x y) (curveDerivationValues a x y) := by
  unfold IsRegularPointWithTangentBasis
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · fin_cases i <;> simp [curveAuxPolynomials, curveParamValues, curvePointValues]
    all_goals first | linear_combination hReduction | ring
  · have hM : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim (curveParamValues a b c) (curvePointValues a x y))
        (MvPolynomial.pderiv (.inr (.inr j)) (curveAuxPolynomials i))) = Matrix.diagonal ![2 * y, 2, 1, 2 * y] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [curveAuxPolynomials, curveParamValues, curvePointValues, MvPolynomial.pderiv_X, pderiv_ofNat_eq_zero]
      ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hy]
  · simp [curveDerivationValues]
  · fin_cases i <;>
      simp [curveAuxPolynomials, curveParamValues, curvePointValues, curveDerivationValues, Fintype.sum_sum_type, Fin.sum_univ_four,
        MvPolynomial.pderiv_X, Pi.single_apply, pderiv_ofNat_eq_zero] <;>
      field_simp <;> ring

end ArithmeticResults.Integral
