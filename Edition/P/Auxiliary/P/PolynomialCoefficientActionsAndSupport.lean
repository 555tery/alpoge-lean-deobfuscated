/- Reading edition
Develops degree bounds and coefficient matrices for polynomial operators, then uses
transformed monomial expansions to establish inclusions between submodule families.
-/

module

public import P.Auxiliary.G.GradedSubspaceFamiliesSaturation

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem degree_lt_of_natDegree_lt {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degree_lt_of_nonzero_natDegree_lt {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact WithBot.bot_lt_coe e
  · exact degree_lt_of_natDegree_lt (h hf)

theorem degree_mul_lt_of_natDegree_le {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := degree_lt_of_nonzero_natDegree_lt fun hMulNeZero => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul hMulNeZero)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem degree_X_pow_lt {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := degree_lt_of_natDegree_lt (by simpa using h)

theorem natDegree_linear_form_le_one (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (linearForm g i).natDegree ≤ 1 := natDegree_linear_le

theorem natDegree_linear_form_pow_le (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (linearForm g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (natDegree_linear_form_le_one g i)

def right_independent_of_basis_change (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := linearForm g 0 ^ j * linearForm g 1 ^ (e - 1 - j)

theorem degree_second_form_pow_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (linearForm g 1 ^ (e -
    1 - j)).degree < (e - j : ℕ) :=
  degree_lt_of_natDegree_lt (by have := natDegree_linear_form_pow_le g 1 (e - 1 - j); omega)

theorem degree_transformed_monomial_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) :
    (right_independent_of_basis_change g e j).degree < e :=
  degree_mul_lt_of_natDegree_le (natDegree_linear_form_pow_le g 0 j) (degree_second_form_pow_lt g h) (by omega)

theorem exists_transformed_monomial_expansion {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • right_independent_of_basis_change g e j := by
  have hu : IsUnit (symPowMatrix g e).det := (det_symPowMatrix_ne_zero hg e).isUnit
  refine ⟨(symPowMatrix g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (symPowMatrix g e).mulVec ((symPowMatrix g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [symPowMatrix, right_independent_of_basis_change, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, (degree_lt_iff_coeff_zero _ e).1 (degree_transformed_monomial_lt g j.2) n hn, smul_zero]).symm

def mul_vec_eq_of_cm_fixed_torsion (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def coeffMatrix (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem coeff_vector_smul (e : ℕ) (c : K) (f : K[X]) (w : M.W) : mul_vec_eq_of_cm_fixed_torsion e (c • f) w =
    c • mul_vec_eq_of_cm_fixed_torsion e f w := by
  funext r; simp [mul_vec_eq_of_cm_fixed_torsion, mul_smul]
theorem coeff_vector_sum {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    mul_vec_eq_of_cm_fixed_torsion e (∑ j ∈ s, f j) w = ∑ j ∈ s, mul_vec_eq_of_cm_fixed_torsion e (f j) w := by
  funext r; simp [mul_vec_eq_of_cm_fixed_torsion, finsetSum_coeff, Finset.sum_smul]

theorem mul_matrix_eq_coeff_matrix (u : K[X]) (e e' : ℕ) : multMatrix u e e' = coeffMatrix (LinearMap.mulLeft K u) e e' := rfl

theorem sum_coeff_mul_eq_coeff_apply (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem coeff_matrix_action_coeff_vector (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    act2 M.W (coeffMatrix T e e') (mul_vec_eq_of_cm_fixed_torsion e f w) = mul_vec_eq_of_cm_fixed_torsion e' (T f) w := by
  funext r
  simp only [arithmeticAction_apply, coeffMatrix, mul_vec_eq_of_cm_fixed_torsion, ← mul_smul, ← Finset.sum_smul,
      sum_coeff_mul_eq_coeff_apply T hf]

theorem coeff_matrix_mul_eq_comp (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    coeffMatrix S e' e'' * coeffMatrix T e e' = coeffMatrix (S ∘ₗ T) e e'' := by
  ext r i
  exact sum_coeff_mul_eq_coeff_apply S (h i i.2) r

theorem map_coeff_matrix_comp (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (coeffMatrix T e e')).map (coeffMatrix S e' e'') = A.map (coeffMatrix (S ∘ₗ T) e e'') := by
  rw [SubmoduleModel.Sub.map_map2, coeff_matrix_mul_eq_comp S T e'' h]

theorem map_mul_matrix_comp (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (multMatrix u e e')).map (multMatrix v e' e'') = A.map (multMatrix (v * u) e e'') := by
  rw [mul_matrix_eq_coeff_matrix, mul_matrix_eq_coeff_matrix, mul_matrix_eq_coeff_matrix,
      map_coeff_matrix_comp _ _ _ fun i hi => degree_mul_lt_of_natDegree_le le_rfl (degree_X_pow_lt hi) h,
    LinearMap.mulLeft_mul]

theorem coeff_matrix_id (e : ℕ) : coeffMatrix (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [coeffMatrix, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem coeff_matrix_sum {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    coeffMatrix (∑ j ∈ s, T j) e e' = ∑ j ∈ s, coeffMatrix (T j) e e' := by
  ext r i
  simp [coeffMatrix, finsetSum_coeff, Matrix.sum_apply]

theorem matrix_action_sum_left {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    act2 M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, act2 M.W (t j) x := by
  funext r
  simp only [arithmeticAction_apply, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem transformed_action_eq_sum (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    act2 M.W (symPowMatrix g e) x = ∑ i : Fin e, mul_vec_eq_of_cm_fixed_torsion e (right_independent_of_basis_change g e i) (x i) := by
  funext r
  simp only [arithmeticAction_apply, Finset.sum_apply]
  rfl

def transformedFamily (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (productSub fun j : Fin e => A j).map (symPowMatrix g e)

theorem transformed_family_one (A : ℕ → M.Sub Unit) (e : ℕ) : transformedFamily 1 A e = productSub fun j : Fin e => A j := by
  rw [transformedFamily, symPowMatrix_one, SubmoduleModel.Sub.map_one2]

theorem transformed_monomial_mem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : mul_vec_eq_of_cm_fixed_torsion e (right_independent_of_basis_change g e j) w ∈
        (transformedFamily g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (mem_sigmaTensor_iff _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [transformed_action_eq_sum, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [mul_vec_eq_of_cm_fixed_torsion, h]

theorem linear_form_pow_mul_mem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    mul_vec_eq_of_cm_fixed_torsion e (linearForm g 0 ^ i * f) w ∈ (transformedFamily g A e).1 := by
  obtain ⟨c, rfl⟩ := exists_transformed_monomial_expansion hg hf
  rw [Finset.mul_sum, coeff_vector_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : linearForm g 0 ^ i * right_independent_of_basis_change g (e - i) j = right_independent_of_basis_change g e (i + j) := by
    rw [right_independent_of_basis_change, right_independent_of_basis_change, pow_add, mul_assoc, show e - i - 1 - j =
        e - 1 - (i + j) by omega]
  rw [mul_smul_comm, coeff_vector_smul, this]
  exact Submodule.smul_mem _ _ (transformed_monomial_mem g A (by omega) (hw _ (by omega)))

theorem map_transformed_family_le (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → mul_vec_eq_of_cm_fixed_torsion e' (T
        (right_independent_of_basis_change g e i)) w ∈ B.1) :
    (transformedFamily g A e).map (coeffMatrix T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [transformed_action_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [coeff_matrix_action_coeff_vector T e' (degree_transformed_monomial_lt g i.2)]
  exact h i i.2 _ ((mem_sigmaTensor_iff _ _).1 hx i)

theorem map_transformed_family_le_of_factor (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (right_independent_of_basis_change g e i) = linearForm g' 0 ^ σ i * f) :
    (transformedFamily g A e).map (coeffMatrix T e e') ≤ transformedFamily g' A' e' := by
  refine map_transformed_family_le g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact linear_form_pow_mul_mem hg' A' (fun r hr => hA i r hr hw) hf

theorem map_mul_one_le {a : StructuralData M} (h : a.IsShiftStable) {e e' : ℕ} (he : e ≤ e') : (a e).map (multMatrix 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [mul_matrix_eq_coeff_matrix, LinearMap.mulLeft_one, coeff_matrix_id, SubmoduleModel.Sub.map_one2]
  | succ n hn ih =>
    have := (SubmoduleModel.Sub.map_mono2 _ ih).trans (h 0 1 n)
    rw [shiftMatrix_eq_multMatrix, map_mul_matrix_comp _ _ _ (by simpa using hn)] at this
    simpa using this

theorem map_mul_X_pow_le {a : StructuralData M} (h : a.IsShiftStable) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (multMatrix (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using map_mul_one_le h he
  | succ i ih =>
    have := (SubmoduleModel.Sub.map_mono2 _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [shiftMatrix_eq_multMatrix, map_mul_matrix_comp _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem map_mul_polynomial_le {a : StructuralData M} (h : a.IsShiftStable) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (multMatrix u e e') ≤ a e' := by
  have : multMatrix u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • multMatrix (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [multMatrix, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, multMatrix, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, matrix_action_sum_left]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [arithmeticAction_smul_apply]
  exact Submodule.smul_mem _ _ (map_mul_X_pow_le h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end PolynomialAction
end LocalModels
end AuxiliaryTheory
