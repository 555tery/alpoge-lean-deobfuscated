/- Reading edition
Establishes scaling formulas for weighted homogeneous polynomials on an affine chart and
relates their partial derivatives to derivatives of dehomogenized polynomials.
-/

import P.ExplicitBounds.W.WittCurveCoordinatesAndHomogenization
import P.ExplicitBounds.C.CurveNormsDerivativesAndDehomogenization

noncomputable section

namespace ArithBounds.Curves2

open Polynomial AuxiliaryTheory ArithmeticCore ArithmeticCore.D AuxiliaryTheory.CoordinateModels.WittPolynomials

section
variable {K : Type} [Field K]

theorem eq_of_eval_eq_off_hyperplane [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

private theorem eval_scale_weightedHomogeneous {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem eval_weightedHomogenize {a e : ℕ} {u : K[X][X]} (hu : HasWeightedDegreeBound a e u) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (weightedHomogenization2 a e u) =
      ξ (0, 0) ^ e * evalBivariate2 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [evalBivariate2, eval_eq_sum (p := u), sum_def, eval_finsetSum, weightedHomogenization2, sum_def, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

theorem weightedHomogenize_isWeightedHomogeneous {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : HasWeightedDegreeBound a e u) :
    (weightedHomogenization2 a e u).IsWeightedHomogeneous (curveWittWeights a p) e := by
  rw [weightedHomogenization2, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (curveWittWeights a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (curveWittWeights a p) ((u.coeff i).coeff j)).mul
    (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul (hX (1, 0) i) using 1
  simp only [curveWittWeights, curveWeights]
  simp
  have := Nat.mul_comm i a
  omega

theorem X_pow_dvd_homogenize {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeBound a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : CurveWittPolynomial K) ^ m ∣ weightedHomogenization2 a e u := by
  rw [weightedHomogenization2, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

private theorem chart_eval_dehomogenize_ternary (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    evalBivariate2 (dehomogenizeTernaryForm F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeTernaryForm, evalBivariate2]
  | add f g hf hg => simp only [dehomogenizeTernaryForm, map_add, evalBivariate2, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [dehomogenizeTernaryForm, map_mul, evalBivariate2, eval_mul, MvPolynomial.aeval_X,
        MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem eval_dehomogenize4 (c : BinaryPolynomial K) (t0 : K) :
    (dehomogenizeBinaryForm c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeBinaryForm]
  | add f g hf hg => simp only [dehomogenizeBinaryForm, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [dehomogenizeBinaryForm, map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem dehomogenize_pderiv (c : BinaryPolynomial K) : dehomogenizeBinaryForm (MvPolynomial.pderiv 1 c) = derivative
    (dehomogenizeBinaryForm c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeBinaryForm]
  | add f g hf hg => simp only [dehomogenizeBinaryForm, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [dehomogenizeBinaryForm, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul,
      smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

private theorem coeff_coeffDerivative2 (u : K[X][X]) (n : ℕ) : (innerDerivative u).coeff n = derivative (u.coeff n) := by
  rw [innerDerivative, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem coeff_coordinate_derivative (i : Fin 2) (G : (BinaryPolynomial K)[X]) (n : ℕ) :
    (coefficientPartialDerivative i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [ArithmeticCore.D.coefficientPartialDerivative, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem dehomogenize_pderiv_one3 (G : (BinaryPolynomial K)[X]) : Curves2.dehomogenize (coefficientPartialDerivative 1 G) =
    innerDerivative (Curves2.dehomogenize G) := by
  ext1 n
  rw [coeff_coeffDerivative2, Curves2.dehomogenize, Curves2.dehomogenize, coeff_map, coeff_map,
      coeff_coordinate_derivative]
  exact dehomogenize_pderiv _

theorem dehomogenize_derivative2 (G : (BinaryPolynomial K)[X]) : Curves2.dehomogenize (derivative G) = derivative
    (Curves2.dehomogenize G) :=
  (derivative_map G _).symm

private theorem rename_isWeightedHomogeneous {a d : ℕ} {c : BinaryPolynomial K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (curveWeights a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • curveWeights a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [curveWeights]

def IsWeightedGraded (a w : ℕ) (H : (BinaryPolynomial K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

private theorem IsWeightedGraded.mul_le_of_mem_support {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedGraded a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

theorem homogenize_isWeightedHomogeneous {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedGraded a w H) :
    (threeVariableEmbedding H).IsWeightedHomogeneous (curveWeights a) w := by
  rw [threeVariableEmbedding, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.mul_le_of_mem_support hi
  convert (rename_isWeightedHomogeneous (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (curveWeights a) (1 : Fin 3)).pow i) using 1
  simp [curveWeights]
  have := Nat.mul_comm i a
  omega

theorem eval_lift_weighted_embedding {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedGraded a w H)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (renameToZerothCoordinates2 K (threeVariableEmbedding H)) =
      ξ (0, 0) ^ w * evalBivariate2 (Curves2.dehomogenize H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  rw [renameToZerothCoordinates2, MvPolynomial.eval_rename, threeVariableEmbedding, hom_eval₂, eval₂_eq_sum, sum_def,
      evalBivariate2, Curves2.dehomogenize,
    eval_map, eval₂_eq_sum, sum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.mul_le_of_mem_support hi
  have hCoeffBound15 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have hAux := eval_scale_weightedHomogeneous (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [hCoeffBound15] at hAux
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := eval_dehomogenize4 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [dehomogenizeBinaryForm] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, hAux, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

theorem IsWeightedGraded.derivative2 {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedGraded a w H) :
    IsWeightedGraded a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem IsWeightedGraded.coordinate_derivative_one {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedGraded a w H) :
    IsWeightedGraded a (w - 1) (coefficientPartialDerivative 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_coordinate_derivative, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [coeff_coordinate_derivative]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc),
          MvPolynomial.pderiv_C]

private theorem homogenize_add2 (G H : (BinaryPolynomial K)[X]) : threeVariableEmbedding (G + H) = threeVariableEmbedding G +
    threeVariableEmbedding H :=
  eval₂_add _ _

theorem pderiv_one_homogenize (H : (BinaryPolynomial K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (threeVariableEmbedding H) = threeVariableEmbedding (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, homogenize_add2, homogenize_add2, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [threeVariableEmbedding, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

theorem pderiv_two_homogenize (H : (BinaryPolynomial K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (threeVariableEmbedding H) = threeVariableEmbedding (coefficientPartialDerivative 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have hCoordAdd : coefficientPartialDerivative 1 (p + q) = coefficientPartialDerivative 1 p + coefficientPartialDerivative 1 q := by
      ext1 n
      simp only [coeff_coordinate_derivative, coeff_add, map_add]
    rw [hCoordAdd, homogenize_add2, homogenize_add2, map_add, hp, hq]
  | monomial n c =>
    have hCoordMonomial : coefficientPartialDerivative 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [coeff_coordinate_derivative, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [hCoordMonomial]
    simp only [threeVariableEmbedding, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

theorem map_homogenize {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (threeVariableEmbedding G) = threeVariableEmbedding (G.map (MvPolynomial.map f)) := by
  rw [threeVariableEmbedding, threeVariableEmbedding, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem frobenius_euler_identity {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (curveWeights a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, renameToZerothCoordinates2 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates2 K C0) -
      renameToZerothCoordinates2 K (MvPolynomial.pderiv 1 W) ^ p * weightedWittSMinor p a -
          renameToZerothCoordinates2 K (MvPolynomial.pderiv 2
          W) ^ p * wittTMinor p -
      MvPolynomial.X (0, 0) ^ p * renameToZerothCoordinates2 K C0 = (e : CurveWittPolynomial K) * MvPolynomial.X (0, 1) *
          renameToZerothCoordinates2 K W ^ p := by
  have hNatPow (n : ℕ) : (n : CurveWittPolynomial K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (renameToZerothCoordinates2 K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, curveWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add,
    map_mul, map_natCast, renameToZerothCoordinates2, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, hNatPow] at hP
  simp only [map_pow, Fin.sum_univ_three, weightedWittSMinor, wittTMinor, renameToZerothCoordinates2]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem chart_eval_sub (u v : K[X][X]) (t0 s0 : K) :
    evalBivariate2 (u - v) t0 s0 = evalBivariate2 u t0 s0 - evalBivariate2 v t0 s0 := by
  simp [evalBivariate2]

theorem evalTwo_mul (u v : K[X][X]) (t0 s0 : K) :
    evalBivariate2 (u * v) t0 s0 = evalBivariate2 u t0 s0 * evalBivariate2 v t0 s0 := by
  simp [evalBivariate2]

theorem chart_eval_pow (u : K[X][X]) (n : ℕ) (t0 s0 : K) : evalBivariate2 (u ^ n) t0 s0 = evalBivariate2 u t0 s0 ^
    n := by
  simp [evalBivariate2]

theorem evalTwo_C (h : K[X]) (t0 s0 : K) : evalBivariate2 (C h) t0 s0 = h.eval t0 := by
  simp [evalBivariate2]

theorem eval_lift_weighted_homogeneous {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (curveWeights a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (renameToZerothCoordinates2 K F) =
      ξ (0, 0) ^ e * evalBivariate2 (dehomogenizeTernaryForm F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have hCoeffBound15 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ curveWeights a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [curveWeights, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [chart_eval_dehomogenize_ternary, renameToZerothCoordinates2, MvPolynomial.eval_rename, hCoeffBound15,
      eval_scale_weightedHomogeneous hF]

theorem eval_lift_renamed_homogeneous {d : ℕ} {r : BinaryPolynomial K} (hr : r.IsHomogeneous d)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (renameToZerothCoordinates2 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (dehomogenizeBinaryForm r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have hCoeffBound15 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [renameToZerothCoordinates2, MvPolynomial.eval_rename, MvPolynomial.eval_rename, eval_dehomogenize4, hCoeffBound15,
      eval_scale_weightedHomogeneous hr]

end

end ArithBounds.Curves2
