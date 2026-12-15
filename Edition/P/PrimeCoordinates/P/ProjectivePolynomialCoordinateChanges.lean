/- Reading edition
Proves that invertible source and target coordinate changes preserve coprimality and pair
degree, and derives transformation laws for projective evaluations and local scores.
-/

module

public import P.PrimeCoordinates.H.HomogeneousProjectivePolynomialEvaluation

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def sub2 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  tripleForm D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem nat_degree_sub_le (D : ℕ) (q : k[X]) : (sub2 γ D q).natDegree ≤ D :=
  nat_degree_triple_form_linear_le D q natDegree_linear_le natDegree_linear_le

theorem triple_form_substitution (D : ℕ) (q : k[X]) (x y : A) : tripleForm D (sub2 γ D q) x y =
    tripleForm D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [sub2, triple_form_comp_linear D q natDegree_linear_le natDegree_linear_le, triple_form_linear, triple_form_linear]

theorem sub_sub2 (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : sub2 γ' D (sub2 γ D q) = sub2 (γ * γ') D q := by
  rw [sub2, triple_form_substitution, sub2]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem sub_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub2 1 D q = q := by
  simpa [sub2] using triple_form_X_one hq

theorem sub_inv_sub {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub2 γ⁻¹ D (sub2 γ D q) = q := by
  rw [sub_sub2, mul_inv_cancel, sub_one hq]

theorem sub_zero2 (D : ℕ) : sub2 γ D 0 = 0 := by
  simp [sub2, tripleForm]

theorem sub_eq_zero_iff {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : sub2 γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← sub_inv_sub γ hq, h, sub_zero2], fun h => h ▸ sub_zero2 γ D⟩

theorem sub_mul2 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    sub2 γ (D + E) (p * q) = sub2 γ D p * sub2 γ E q := triple_form_mul hp hq _ _

theorem sub_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : sub2 γ n (L ^ n) = sub2 γ 1 L ^ n := triple_form_linear_pow hL n _ _

theorem target_polynomial_sub (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    targetPolynomial l (sub2 γ D f) (sub2 γ D g) = sub2 γ D (targetPolynomial l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [targetPolynomial, OnePoint.elim_some, sub2, triple_form_sub, triple_form_const_mul, algebraMap_eq]

theorem matrix_mul_coords_ne_zero {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem projective_coords_ne_zero (s : OnePoint k) : projectiveNumerator s ≠ 0 ∨ projectiveDenominator s ≠ 0 := by
  cases s <;> simp [projectiveNumerator, projectiveDenominator]

variable [DecidableEq k]

theorem smul_eq_ratio_coords (s : OnePoint k) :
    γ • s = ratio_const_of_sq_eq (γ 1 0 * projectiveNumerator s + γ 1 1 * projectiveDenominator s) (γ 0 0 *
        projectiveNumerator s + γ 0 1 * projectiveDenominator s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [ratio_const_of_sq_eq, projectiveNumerator, projectiveDenominator]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [ratio_const_of_sq_eq, projectiveNumerator, projectiveDenominator]

theorem smul_ratio {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • ratio_const_of_sq_eq x y = ratio_const_of_sq_eq (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := exists_scale_projective_coordinates h
  rw [smul_eq_ratio_coords, ← ratio_mul_left_cancel hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem exists_scale_val_sub (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (sub2 γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := exists_scale_projective_coordinates (matrix_mul_coords_ne_zero γ (projective_coords_ne_zero s)).symm
  rw [← smul_eq_ratio_coords] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, triple_form_substitution, val, ← triple_form_scale, ← hx, ← hy]
  rfl

theorem sub_point_linear_smul (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ sub2 γ 1 (ratio_scalar_descends (γ • b)) =
    C c * ratio_scalar_descends b := by
  obtain ⟨c, -, hc⟩ := exists_scale_val_sub γ b
  obtain ⟨e, he⟩ := eq_const_mul_point_linear_of_val_zero (nat_degree_sub_le γ 1 (ratio_scalar_descends (γ •
      b))) (by rw [hc, val_point_linear_self, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, sub_eq_zero_iff γ (natDegree_linear_le_one _)] at he
  exact point_polynomial_ne_zero _ he

theorem vanishing_order_le_sub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder (γ • b) D q ≤ projectiveVanishingOrder b D (sub2 γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (le_vanishing_order_iff_factorization hq h₀).mp (le_refl (projectiveVanishingOrder (γ • b) D q))
  obtain ⟨c, -, hc⟩ := sub_point_linear_smul γ b
  generalize projectiveVanishingOrder (γ • b) D q = m at hD hqr
  rw [le_vanishing_order_iff_factorization (nat_degree_sub_le γ D q) ((sub_eq_zero_iff γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * sub2 γ E r, hD, (natDegree_C_mul_le _ _).trans (nat_degree_sub_le γ E r), ?_⟩
  rw [hqr, hD, sub_mul2 γ (nat_degree_linear_pow_le (natDegree_linear_le_one _) m) hr, sub_linear_pow γ (natDegree_linear_le_one _), hc,
    C_pow]
  ring

theorem vanishing_order_sub (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    projectiveVanishingOrder b D (sub2 γ D q) = projectiveVanishingOrder (γ • b) D q := by
  refine le_antisymm ?_ (vanishing_order_le_sub γ b hq h₀)
  have h := vanishing_order_le_sub γ⁻¹ (γ • b) (nat_degree_sub_le γ D q) ((sub_eq_zero_iff γ hq).not.mpr h₀)
  rwa [inv_smul_smul, sub_inv_sub γ hq] at h

theorem val_sub_ne_zero_or_of_coprime {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (pairDegree f g) (sub2 γ (pairDegree f g) f) s ≠ 0 ∨ val (pairDegree f g) (sub2 γ (pairDegree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, hValEq14⟩ := exists_scale_val_sub γ s
  rw [hValEq14, hValEq14]
  exact (val_ne_zero_or_of_coprime h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem pair_degree_sub {f g : k[X]} (h : IsCoprime f g) :
    pairDegree (sub2 γ (pairDegree f g) f) (sub2 γ (pairDegree f g) g) = pairDegree f g :=
  pair_degree_eq_of_val_infty_ne_zero (nat_degree_sub_le _ _ _) (nat_degree_sub_le _ _ _) (val_sub_ne_zero_or_of_coprime γ h _)

theorem coprime_sub {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (sub2 γ (pairDegree f g) f) (sub2 γ (pairDegree f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, hLinearCoeff2⟩ := sub_point_linear_smul γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hLinearCoeff2
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := pairDegree u v + pairDegree f g
  have hSubPairSumEq : sub2 γ (pairDegree u v) u * sub2 γ (pairDegree f g) f + sub2 γ (pairDegree u v) v * sub2 γ (pairDegree f g) g =
      (C c * ratio_scalar_descends s) ^ n := by
    rw [← sub_mul2 γ (nat_degree_left_le_pair_degree u v) (nat_degree_left_le_pair_degree f g),
      ← sub_mul2 γ (nat_degree_right_le_pair_degree u v) (nat_degree_right_le_pair_degree f g), ← hLinearCoeff2,
      ← sub_linear_pow γ (natDegree_linear_le_one _), sub2, sub2, ← linear_form_add, huv]
    simp [sub2, ratio_scalar_descends, n]
  have hSubValNeZeroImp : ∀ q : k[X], val (pairDegree f g) (sub2 γ (pairDegree f g) q) s ≠ 0 →
      IsCoprime ((C c * ratio_scalar_descends s) ^ n) (sub2 γ (pairDegree f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (coprime_point_linear_of_val_ne_zero (nat_degree_sub_le _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * ratio_scalar_descends s) ^ n := hSubPairSumEq ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases val_sub_ne_zero_or_of_coprime γ h s with hs | hs
  · exact (hSubValNeZeroImp f hs).isUnit_of_dvd' hz hf
  · exact (hSubValNeZeroImp g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem nat_degree_target_polynomial_le (l : OnePoint k) (f g : k[X]) : (targetPolynomial l f g).natDegree ≤ pairDegree f g := by
  cases l with
  | infty => exact nat_degree_left_le_pair_degree f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (nat_degree_right_le_pair_degree f g) ((natDegree_C_mul_le _ _).trans (nat_degree_left_le_pair_degree f g)))

theorem local_pair_score_sub (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    localPairScore a b l (sub2 γ (pairDegree f g) f) (sub2 γ (pairDegree f g) g) = localPairScore a (γ • b) l f g := by
  rw [localPairScore, localPairScore, pair_degree_sub γ h, target_polynomial_sub]
  by_cases h₀ : targetPolynomial l f g = 0
  · simp [sub_zero2, h₀]
  · simp [sub_eq_zero_iff γ (nat_degree_target_polynomial_le l f g), h₀, vanishing_order_sub γ b
      (nat_degree_target_polynomial_le l f g) h₀]

theorem projective_pair_eval_sub {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    projectivePairEval (sub2 γ (pairDegree f g) f) (sub2 γ (pairDegree f g) g) s = projectivePairEval f g (γ • s) := by
  obtain ⟨c, hc, hValEq14⟩ := exists_scale_val_sub γ s
  rw [projective_pair_eval_eq_ratio, projective_pair_eval_eq_ratio, pair_degree_sub γ h, hValEq14, hValEq14,
      ratio_mul_left_cancel (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem val_linear_combination (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, linear_form_add, triple_form_const_mul, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem nat_degree_linear_combination_le (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ pairDegree f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (nat_degree_right_le_pair_degree f g))
    ((natDegree_C_mul_le _ _).trans (nat_degree_left_le_pair_degree f g))

omit [DecidableEq k] in
theorem pair_degree_target_change {f g : k[X]} (h : IsCoprime f g) :
    pairDegree (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = pairDegree f g := by
  refine pair_degree_eq_of_val_infty_ne_zero (nat_degree_linear_combination_le _ _ f g) (nat_degree_linear_combination_le _ _ f g) ?_
  rw [val_linear_combination, val_linear_combination]
  exact (matrix_mul_coords_ne_zero γ (val_ne_zero_or_of_coprime h _).symm).symm

omit [DecidableEq k] in
theorem coprime_target_change {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have hDetMulInv : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * hDetMulInv⟩

theorem target_polynomial_change_eq_const_mul (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    targetPolynomial (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * targetPolynomial l f g := by
  obtain ⟨c, hc, hLinearCoeff2⟩ := sub_point_linear_smul γ l
  refine ⟨c, hc, ?_⟩
  have h := triple_form_substitution γ 1 (ratio_scalar_descends (γ • l)) g f
  rw [hLinearCoeff2, triple_form_const_mul, algebraMap_eq] at h
  rw [target_polynomial_eq_triple_form, target_polynomial_eq_triple_form, h]

theorem local_pair_score_target_change (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    localPairScore a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = localPairScore a b l f g := by
  obtain ⟨c, hc, hl⟩ := target_polynomial_change_eq_const_mul γ l f g
  by_cases h₀ : targetPolynomial l f g = 0 <;> simp [localPairScore, pair_degree_target_change γ h, hl,
      vanishing_order_const_mul b _ hc, hc, h₀]

theorem projective_pair_eval_target_change {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    projectivePairEval (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • projectivePairEval f g s := by
  rw [projective_pair_eval_eq_ratio, projective_pair_eval_eq_ratio, pair_degree_target_change γ h,
      val_linear_combination, val_linear_combination, smul_ratio γ (val_ne_zero_or_of_coprime h s)]

end AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs
