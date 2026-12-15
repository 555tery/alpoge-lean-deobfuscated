/- Reading edition
Proves weighted homogenization and affine evaluation formulas, relates partial derivatives
to polynomial derivatives, and establishes a characteristic p identity for weighted
homogeneous forms.
-/

import P.Arithmetic.F.FrobeniusLiftProjectorAssembly

noncomputable section
namespace ArithmeticCore.D
open Polynomial

section
variable {K : Type} [Field K]

theorem eq_of_eval_eq_on_ne_zero [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') : F = F' := by
  have hX : (MvPolynomial.X i : MvPolynomial σ K) * F = MvPolynomial.X i * F' := by
    apply MvPolynomial.funext
    intro ξ
    by_cases hξ : ξ i = 0
    · simp [hξ]
    · simp [h ξ hξ]
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hX

theorem eval_weighted_homogeneous_scale {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem eval_homogenized_polynomial {a e : ℕ} {u : K[X][X]} (hu : LaurentPoly a e u) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (homogenizeBivariate a e u) =
      ξ (0, 0) ^ e * evalBivariate8 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [evalBivariate8, Polynomial.eval_eq_sum (p := u), Polynomial.sum_def, Polynomial.eval_finset_sum, homogenizeBivariate, Polynomial.sum_def,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := u.coeff i), Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have hj' : ξ (0, 0) ^ j ≠ 0 := pow_ne_zero _ h0
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem lift_is_weighted_homogeneous {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : LaurentPoly a e u) :
    (homogenizeBivariate a e u).IsWeightedHomogeneous (hWidth a p) e := by
  rw [homogenizeBivariate, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X v : hInitialBound3 K) ^ k).IsWeightedHomogeneous (hWidth a p) (k * hWidth a p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K (hWidth a p) v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (hWidth a p) (((u.coeff i).coeff j) : K)).mul
    (hx (0, 0) (e - j - a * i))).mul (hx (2, 0) j)).mul (hx (1, 0) i)
  convert this using 1
  simp [hWidth, hMul7]
  have := Nat.mul_comm i a
  omega

theorem exists_shifted_bound {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : hInitialBound3 K) ^ m ∣ homogenizeBivariate a e u := by
  rw [homogenizeBivariate, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _) _

theorem eval_dehomogenize_ternary (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    evalBivariate8 (specializeCorrection F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [specializeCorrection, evalBivariate8]
  | add f g hf hg => simp only [specializeCorrection, map_add, evalBivariate8, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [specializeCorrection, map_mul, evalBivariate8, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem eval_dehomogenize5 (c : BinaryPolynomial K) (t0 : K) : (dehomogenize2 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [dehomogenize2]
  | add f g hf hg => simp only [dehomogenize2, map_add, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [dehomogenize2, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

theorem dehomogenize_pderiv_one2 (c : BinaryPolynomial K) : dehomogenize2 (MvPolynomial.pderiv 1 c) = derivative (dehomogenize2 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [dehomogenize2]
  | add f g hf hg => simp only [dehomogenize2, map_add, derivative_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [dehomogenize2, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul, smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

private theorem coeff_coeffwise_derivative2 (u : K[X][X]) (n : ℕ) : (coeffwiseDerivative2 u).coeff n = derivative (u.coeff n) := by
  rw [coeffwiseDerivative2, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, derivative_zero]

private theorem coeff_coeffwise_pderiv (i : Fin 2) (G : (BinaryPolynomial K)[X]) (n : ℕ) : (coefficientPartialDerivative i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [coefficientPartialDerivative, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem dehomogenize_derivative (G : (BinaryPolynomial K)[X]) : dehomogenizePermuted (coefficientPartialDerivative 1 G) = coeffwiseDerivative2 (dehomogenizePermuted G) := by
  ext1 n
  rw [coeff_coeffwise_derivative2, dehomogenizePermuted, dehomogenizePermuted, Polynomial.coeff_map, Polynomial.coeff_map, coeff_coeffwise_pderiv]
  exact dehomogenize_pderiv_one2 _

theorem dehomogenize_derivative2 (G : (BinaryPolynomial K)[X]) : dehomogenizePermuted (derivative G) = derivative (dehomogenizePermuted G) :=
  (Polynomial.derivative_map G _).symm

private theorem weighted_homogeneous_rename_zero_two {a d : ℕ} {c : BinaryPolynomial K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (hMul7 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  have hd : Finsupp.weight 1 s = d := hc (MvPolynomial.mem_support_iff.mp hs)
  rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun (i : Fin 3) (k : ℕ) => k • hMul7 a i) (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [hMul7]

def IsWeightedBounded (a w : ℕ) (H : (BinaryPolynomial K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

theorem is_weighted_homogeneous_of_bound {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedBounded a w H) :
    (embedCurveThreeVars H).IsWeightedHomogeneous (hMul7 a) w := by
  rw [embedCurveThreeVars, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have := (weighted_homogeneous_rename_zero_two (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (hMul7 a) (1 : Fin 3)).pow i)
  convert this using 1
  simp [hMul7]
  have := Nat.mul_comm i a
  omega

theorem eval_lifted_ternary_form {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedBounded a w H) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (renameToZerothCoordinates K (embedCurveThreeVars H)) =
      ξ (0, 0) ^ w * evalBivariate8 (dehomogenizePermuted H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [renameToZerothCoordinates, MvPolynomial.eval_rename, embedCurveThreeVars, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    evalBivariate8, dehomogenizePermuted, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have hCoeffBound15 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have hAux := eval_weighted_homogeneous_scale (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [hCoeffBound15] at hAux
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := eval_dehomogenize5 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [dehomogenize2] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_rename, MvPolynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, map_mul, map_pow] at *
  rw [hcomp, hAux, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem IsWeightedBounded.derivative2 {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedBounded a w H) :
    IsWeightedBounded a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [Polynomial.coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem IsWeightedBounded.coefficientPartialDerivative {a w : ℕ} {H : (BinaryPolynomial K)[X]} (hH : IsWeightedBounded a w H) : IsWeightedBounded a (w - 1) (coefficientPartialDerivative 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_coeffwise_pderiv]
    have h1 := (hH.1 i).pderiv (i := (1 : Fin 2))
    rwa [show w - a * i - 1 = w - 1 - a * i by omega] at h1
  · rw [coeff_coeffwise_pderiv]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by
        have h1 := hH.1 i
        rwa [show w - a * i = 0 by omega] at h1
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc), MvPolynomial.pderiv_C]

theorem flatten_add (G H : (BinaryPolynomial K)[X]) : embedCurveThreeVars (G + H) = embedCurveThreeVars G + embedCurveThreeVars H := Polynomial.eval₂_add _ _

theorem pderiv_one_homogeneous_lift (H : (BinaryPolynomial K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (embedCurveThreeVars H) = embedCurveThreeVars (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, flatten_add, flatten_add, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [embedCurveThreeVars, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
    ring

theorem pderiv_two_lift (H : (BinaryPolynomial K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (embedCurveThreeVars H) = embedCurveThreeVars (coefficientPartialDerivative 1 H) := by
  have hCoordWeightAdd : ∀ p q : (BinaryPolynomial K)[X], coefficientPartialDerivative 1 (p + q) = coefficientPartialDerivative 1 p + coefficientPartialDerivative 1 q := fun p q => by
    ext1 n
    simp only [coeff_coeffwise_pderiv, Polynomial.coeff_add, map_add]
  have hCoordWeightMonomial : ∀ (n : ℕ) (c : BinaryPolynomial K), coefficientPartialDerivative 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := fun n c => by
    ext1 m
    rw [coeff_coeffwise_pderiv, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs <;> simp
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [hCoordWeightAdd, flatten_add, flatten_add, map_add, hp, hq]
  | monomial n c =>
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at hr
    rw [hCoordWeightMonomial]
    simp only [embedCurveThreeVars, Polynomial.eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp [Pi.single_apply]
    ring

theorem map_derivative_eq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (embedCurveThreeVars G) = embedCurveThreeVars (G.map (MvPolynomial.map f)) := by
  rw [embedCurveThreeVars, embedCurveThreeVars, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem weighted_homogeneous_frobenius_identity {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (hMul7 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0) -
      renameToZerothCoordinates K (MvPolynomial.pderiv 1 W) ^ p * liftRelationMiddle p a - renameToZerothCoordinates K (MvPolynomial.pderiv 2 W) ^ p * HeightSizeComparisons p -
      MvPolynomial.X (0, 0) ^ p * renameToZerothCoordinates K C0 = (e : hInitialBound3 K) * MvPolynomial.X (0, 1) * renameToZerothCoordinates K W ^ p := by
  have hNatCastFrob : ∀ n : ℕ, ((n : hInitialBound3 K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hSumWeight := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, hMul7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at hSumWeight
  have hE := congrArg (renameToZerothCoordinates K) hSumWeight
  simp only [map_add, map_mul, map_natCast, renameToZerothCoordinates, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, hNatCastFrob] at hP
  simp only [map_pow, Fin.sum_univ_three, liftRelationMiddle, HeightSizeComparisons, renameToZerothCoordinates]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem eval_bivariate_sub (u v : K[X][X]) (t0 s0 : K) : evalBivariate8 (u - v) t0 s0 = evalBivariate8 u t0 s0 - evalBivariate8 v t0 s0 := by simp [evalBivariate8]

theorem eval_bivariate_mul (u v : K[X][X]) (t0 s0 : K) : evalBivariate8 (u * v) t0 s0 = evalBivariate8 u t0 s0 * evalBivariate8 v t0 s0 := by simp [evalBivariate8]

theorem eval_bivariate_pow (u : K[X][X]) (n : ℕ) (t0 s0 : K) : evalBivariate8 (u ^ n) t0 s0 = evalBivariate8 u t0 s0 ^ n := by simp [evalBivariate8]

theorem eval_bivariate_C (h : K[X]) (t0 s0 : K) : evalBivariate8 (C h) t0 s0 = h.eval t0 := by simp [evalBivariate8]

theorem eval_lifted_weighted_form {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (hMul7 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (renameToZerothCoordinates K F) =
      ξ (0, 0) ^ e * evalBivariate8 (specializeCorrection F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have hCoeffBound15 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ hMul7 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [hMul7, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [eval_dehomogenize_ternary, renameToZerothCoordinates, MvPolynomial.eval_rename, hCoeffBound15, eval_weighted_homogeneous_scale hF]

theorem eval_lifted_binary_form {d : ℕ} {r : BinaryPolynomial K} (hr : r.IsHomogeneous d) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (dehomogenize2 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have hCoeffBound15 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [renameToZerothCoordinates, MvPolynomial.eval_rename, MvPolynomial.eval_rename, eval_dehomogenize5, hCoeffBound15, eval_weighted_homogeneous_scale hr]

end

end ArithmeticCore.D
