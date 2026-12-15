/- Reading edition
Proves total-degree bounds for bivariate constructions, differential operators, and monic
remainders, and establishes base change, linearity, and scaling formulas for homogeneous
evaluation.
-/

module
public import P.Arithmetic.C.ClosedPolynomialConditions
public import P.Arithmetic.B.BivariateDegreeAndHomogenization

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d e n : ℕ} {u v G : R[X][Y]}

theorem total_degree_le_bivariate_of_coeffs (A : BivariateCoeffIndex d → R) : TotalDegreeLE d (bivariateOfCoeffs2 A) := by
  intro i j hij
  by_contra hlt
  exact hij (coeff_eq_zero_of_total_degree_lt A (by omega))

theorem total_degree_le_monic_of_coeffs (A : BivariateCoeffIndex n → R) : TotalDegreeLE n (monicBivariateOfCoeffs A) := by
  intro i j hij
  by_contra hlt
  exact hij (monic_coeff_zero_above_total_degree A (by omega))

theorem total_degree_le_bivariate_monomial (a : Fin (n + 1) × Fin (n - 1)) : TotalDegreeLE (2 * n) (bivariateMonomial R n a) := by
  intro i j hij
  rw [bivariateMonomial, coeff_monomial] at hij
  split_ifs at hij with hj
  · rw [coeff_monomial] at hij
    split_ifs at hij with hi
    · have := a.1.isLt
      have := a.2.isLt
      omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem TotalDegreeLE.smul (h : TotalDegreeLE d u) (c : R) : TotalDegreeLE d (c • u) := by
  intro i j hij
  simp only [coeff_smul, smul_eq_mul] at hij
  exact h i j (right_ne_zero_of_mul hij)

theorem TotalDegreeLE.partialX2 (h : TotalDegreeLE d u) : TotalDegreeLE (d - 1) (partialX2 u) := by
  intro i j hij
  rw [coeff_partialX, coeff_derivative] at hij
  have := h (i + 1) j (left_ne_zero_of_mul hij)
  omega

theorem TotalDegreeLE.curveDerivation2 (hG : TotalDegreeLE n G) (h : TotalDegreeLE d u) : TotalDegreeLE (n +
    d - 1) (curveDerivation2 G u) := by
  exact ((hG.derivative2.mul h.partialX2).sub2 (hG.partialX2.mul h.derivative2)).mono (by omega)

theorem TotalDegreeLE.weightedCurveOperator (hG : TotalDegreeLE n G) (h : TotalDegreeLE d u) (h' : TotalDegreeLE e v) :
    TotalDegreeLE (n + d + e) (weightedCurveOperator G u v) := by
  exact ((h.mul (hG.curveDerivation2 h')).mono (by omega)).sub2 ((h'.mul (hG.curveDerivation2 h)).mono (by omega))

private theorem total_degree_mod_monic_of_degree_lt (hm : G.Monic) (hG : TotalDegreeLE G.natDegree G) :
    ∀ (k : ℕ) (u : R[X][Y]), u.natDegree < k → TotalDegreeLE d u → TotalDegreeLE d (u %ₘ G) := by
  intro k
  induction k with
  | zero => intro u hk; omega
  | succ k ih =>
    intro u hk h
    cases subsingleton_or_nontrivial R with
    | inl hR => exact fun i j hij => absurd (Subsingleton.elim _ _) hij
    | inr hR =>
    rcases eq_or_ne u 0 with rfl | hu0
    · rwa [zero_modByMonic]
    by_cases hlt : u.degree < G.degree
    · rwa [(modByMonic_eq_self_iff hm).2 hlt]
    have hle : G.degree ≤ u.degree := not_lt.1 hlt
    have hN : G.natDegree ≤ u.natDegree := natDegree_le_natDegree hle
    have hud := h.natDegree_le2
    set t : R[X][Y] := C u.leadingCoeff * Y ^ (u.natDegree - G.natDegree) with ht
    have hdeg := div_wf_lemma ⟨hle, hu0⟩ hm
    have key : u %ₘ G = (u - G * t) %ₘ G := by
      rw [sub_modByMonic, self_mul_modByMonic hm, sub_zero]
    have hDegree : TotalDegreeLE d (u - G * t) := by
      refine h.sub2 ((hG.mul ((total_degree_le_C (h.nat_degree_coeff_le_sub u.natDegree)).mul
        (total_degree_le_Y.pow (u.natDegree - G.natDegree)))).mono ?_)
      omega
    rw [key]
    rcases eq_or_ne (u - G * t) 0 with h0 | h0
    · rw [h0, zero_modByMonic]
      exact fun i j hij => by simp at hij
    exact ih _ ((natDegree_lt_natDegree h0 hdeg).trans_le (Nat.lt_succ_iff.1 hk)) hDegree

theorem TotalDegreeLE.modByMonic2 (hm : G.Monic) (hG : TotalDegreeLE G.natDegree G) (h : TotalDegreeLE d u) :
    TotalDegreeLE d (u %ₘ G) := by
  exact total_degree_mod_monic_of_degree_lt hm hG (u.natDegree + 1) u (Nat.lt_succ_self _) h

theorem TotalDegreeLE.homogeneousEval4 {a b c : R[X][Y]} (ha : TotalDegreeLE e a) (hb : TotalDegreeLE e b) (hc :
    TotalDegreeLE e c) (d : ℕ)
    (q : R[X][Y]) : TotalDegreeLE (d * e) (homogeneousEval4 d q a b c) := by
  refine TotalDegreeLE.sum2 _ fun j hj => TotalDegreeLE.sum2 _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  have h0 : TotalDegreeLE 0 (algebraMap R R[X][Y] ((q.coeff j).coeff i)) := by
    rw [Polynomial.algebraMap_apply]
    exact total_degree_le_C (by simp)
  refine (((h0.mul (hb.pow i)).mul (hc.pow j)).mul (ha.pow (d - i - j))).mono (le_of_eq ?_)
  have hd : i + j + (d - i - j) = d := by omega
  calc 0 + i * e + j * e + (d - i - j) * e = (i + j + (d - i - j)) * e := by ring
    _ = d * e := by rw [hd]

theorem map_homogeneous_eval2 [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (d : ℕ) (q : R[X][Y]) (a b c : S) :
    f (homogeneousEval4 d q a b c) = homogeneousEval4 d q (f a) (f b) (f c) := by
  simp only [homogeneousEval4, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem homogeneous_eval_map_coeffs (f : R →+* S) (d : ℕ) (q a b c : R[X][Y]) :
    homogeneousEval4 d (q.map (mapRingHom f)) (a.map (mapRingHom f)) (b.map (mapRingHom f)) (c.map (mapRingHom f)) =
      (homogeneousEval4 d q a b c).map (mapRingHom f) := by
  simp [homogeneousEval4, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

theorem homogeneous_eval_sum_smul [Algebra R S] {α : Type} (s : Finset α) (d : ℕ) (t : α → R) (q : α → R[X][Y])
    (a b c : S) : homogeneousEval4 d (∑ l ∈ s, t l • q l) a b c = ∑ l ∈ s, t l • homogeneousEval4 d (q l) a b c := by
  simp only [homogeneousEval4, finsetSum_coeff, coeff_smul, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def]
  ring

theorem TotalDegreeLE.homogeneous_eval_scaled [Algebra R S] (h : TotalDegreeLE d u) (w a b : S) :
    ArithmeticCore.FrobeniusProjectiveFiltration.homogeneousEval4 d u w (a * w) (b * w) = w ^ d * aevalAeval a b u := by
  rw [h.aeval_aeval_eq_homogeneous_eval_one, ← homogenized_eval_scale, mul_one, mul_comm a, mul_comm b]

theorem IsNaturalBivariatePolynomial.homogeneousEval4 {ι : Type} {E A B C : BivariateExpression ι} (hE :
    IsNaturalBivariatePolynomial E) (hA : IsNaturalBivariatePolynomial A) (hB : IsNaturalBivariatePolynomial B)
    (hC : IsNaturalBivariatePolynomial C) (d : ℕ) : IsNaturalBivariatePolynomial fun R _ x =>
        ArithmeticCore.FrobeniusProjectiveFiltration.homogeneousEval4 d (E R x) (A R x) (B R x) (C R x) := by
  intro R S _ _ f x
  simp only [hE R S f x, hA R S f x, hB R S f x, hC R S f x]
  exact homogeneous_eval_map_coeffs f d _ _ _ _

end ArithmeticCore.FrobeniusProjectiveFiltration
