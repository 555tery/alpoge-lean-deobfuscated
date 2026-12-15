/- Reading edition
Decomposes polynomials by exponent residue classes and uses the resulting coefficient
matrices to establish multiplication, saturation, evaluation and transformation properties
of pulled graded families.
-/

module

public import P.Auxiliary.P.PolynomialCoefficientActionsAndSupport

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {q : ℕ}

def extractResidue (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def insertResidue (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem insertResidue_apply (r : ℕ) (f : K[X]) : insertResidue K q r f = X ^ r * expand K q f := rfl

theorem extractResidue_X_pow (r i : ℕ) : extractResidue K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [extractResidue, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem linearMap_ext_X_pow {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem eq_mul_add_iff_mod_div {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem coeff_extractResidue {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (extractResidue K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ extractResidue K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, extractResidue_X_pow,
      coeff_X_pow, eq_comm (a := q * j + r), eq_mul_add_iff_mod_div hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem residueMatrix_eq_coeffMatrix {r : ℕ} (hr : r < q) (e : ℕ) : representativeOrZero K q r e =
    coeffMatrix (extractResidue K q r) e _ := by
  ext j i
  simp [representativeOrZero, coeffMatrix, coeff_extractResidue hr, coeff_X_pow, eq_comm]

theorem lt_residue_count_iff2 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem degree_extractResidue_lt {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (extractResidue K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [coeff_extractResidue hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem extractResidue_expand_mul (hq : 0 < q) (r : ℕ) (a f : K[X]) : extractResidue K q r (expand K q a * f) =
    a * extractResidue K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : extractResidue K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ extractResidue K q r :=
      linearMap_ext_X_pow fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, extractResidue_X_pow, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem sum_insert_extract_eq_id (hq : 0 < q) : ∑ r : Fin q, insertResidue K q r ∘ₗ extractResidue K q r = LinearMap.id :=
  linearMap_ext_X_pow fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [extractResidue_X_pow, insertResidue_apply, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, extractResidue_X_pow, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem mem_pull_iff {a : StructuralData M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, act2 M.W (representativeOrZero K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).comap2 (representativeOrZero K q r e)) r :) h, fun h => ?_⟩
  rw [StructuralData.pull, ← Finset.inf_univ_eq_iInf]
  exact (SubmoduleModel.Sub.val_finset_inf _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem coeffMatrix_eq_sum_residues (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    coeffMatrix T e e' = ∑ r : Fin q, coeffMatrix (T ∘ₗ insertResidue K q r) ((e + q - 1 - r) / q) e' * representativeOrZero K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ insertResidue K q r) ∘ₗ extractResidue K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← sum_insert_extract_eq_id hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, coeff_matrix_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [residueMatrix_eq_coeffMatrix r.2, coeff_matrix_mul_eq_comp _ _ _ fun i hi =>
      degree_extractResidue_lt r.2 (degree_X_pow_lt hi) fun j => (lt_residue_count_iff2 r.2 e j).2]

theorem pull_map_le (hq : 0 < q) {a : StructuralData M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (coeffMatrix (T ∘ₗ insertResidue K q r) _ e') ≤ B) :
    (a.pull q e).map (coeffMatrix T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [coeffMatrix_eq_sum_residues hq, matrix_action_sum_left]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [arithmeticAction_mul_apply]
  exact h r r.2 ⟨_, mem_pull_iff.1 hx r, rfl⟩

theorem le_pull_of_map_extractResidue_le {a : StructuralData M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (coeffMatrix (extractResidue K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [residueMatrix_eq_coeffMatrix r.2]; exact SubmoduleModel.Sub.map_le_iff_le_comap2.1 (h r r.2)

theorem pull_mono_at_degree {a b : StructuralData M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => SubmoduleModel.Sub.comap_mono2 _ (h r r.2)

theorem map_multMatrix_pull_le (hq : 0 < q) {a : StructuralData M} (h : a.IsShiftStable) {u : K[X]} {e e' :
    ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (multMatrix u e e') ≤ a.pull q e' := by
  refine le_pull_of_map_extractResidue_le fun r hr => ?_
  rw [mul_matrix_eq_coeff_matrix, map_coeff_matrix_comp _ _ _ fun i hi => degree_mul_lt_of_natDegree_le le_rfl (degree_X_pow_lt hi) he]
  refine pull_map_le hq _ fun s hs => ?_
  have op : (extractResidue K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ insertResidue K q s =
      LinearMap.mulLeft K (extractResidue K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, insertResidue_apply]
    rw [← mul_assoc, mul_comm, extractResidue_expand_mul hq, mul_comm]
  rw [op, ← mul_matrix_eq_coeff_matrix]
  rcases eq_or_ne (extractResidue K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show multMatrix (0 : K[X]) _ _ = 0 by ext; simp [multMatrix], arithmeticAction_zero_apply]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine map_mul_polynomial_le h ?_
  have h₁ : q * n + s < e := (lt_residue_count_iff2 hs e n).1 (by omega)
  have h₂ : q * (extractResidue K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, coeff_extractResidue hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (lt_residue_count_iff2 hr e' (n + (extractResidue K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def IsFrobeniusExponent (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem is_saturated_pull (hq : IsFrobeniusExponent K q) {a : StructuralData M} (h : a.IsSaturated2) (hm :
    a.IsShiftStable) : (a.pull q).IsSaturated2 := by
  intro α β e hE
  rw [shiftMatrix_eq_multMatrix]
  refine le_antisymm (le_pull_of_map_extractResidue_le fun r hr => ?_)
    (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (map_multMatrix_pull_le hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => hE (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← SubmoduleModel.Sub.map_le_iff_le_comap2, shiftMatrix_eq_multMatrix,
      mul_matrix_eq_coeff_matrix (C (α ^ q) * X + C (β ^ q)), idx,
    map_coeff_matrix_comp _ _ _ fun i hi => degree_extractResidue_lt hr (degree_X_pow_lt hi) fun j => (lt_residue_count_iff2 hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ extractResidue K q r =
      extractResidue K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, extractResidue_expand_mul hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have hLinearPowMulDegree := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← map_coeff_matrix_comp _ _ _ fun i hi => degree_mul_lt_of_natDegree_le le_rfl (degree_X_pow_lt hi)
      (show _ ≤ e + q by omega), ← mul_matrix_eq_coeff_matrix,
    ← map_mul_matrix_comp _ _ (e' := e + 1) _ (by omega), ← residueMatrix_eq_coeffMatrix hr, SubmoduleModel.Sub.map_le_iff_le_comap2]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).comap2 (representativeOrZero K q r (e + q))) ⟨r, hr⟩)
  exact (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.map_le_iff_le_comap2.2 le_rfl)).trans
      (map_multMatrix_pull_le hq.1 hm (by omega))

theorem map_evalRow_pull_le (hq : 0 < q) {a : StructuralData M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (evalRow (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (evalRow p e) ≤ S := by
  have : evalRow p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (evalRow (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * representativeOrZero K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (lt_residue_count_iff2 hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (lt_residue_count_iff2 hr e (i / q + n)).1 (by omega)
      simp only [evalRow, representativeOrZero, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [representativeOrZero, ite_eq_right fun h' => h (Fin.ext ((eq_mul_add_iff_mod_div hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [representativeOrZero, ite_eq_right fun h' => h (Fin.ext ((eq_mul_add_iff_mod_div r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, matrix_action_sum_left]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [arithmeticAction_smul_apply, arithmeticAction_mul_apply]
  exact Submodule.smul_mem _ _ (h _ ⟨_, mem_pull_iff.1 hx r, rfl⟩)

theorem transformedFamily_eq_pull (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : linearForm g' 0 ^ q = expand K q (linearForm g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    transformedFamily g' (fun j => A (j / q)) e = StructuralData.pull q (transformedFamily g A) e := by
  refine le_antisymm (le_pull_of_map_extractResidue_le fun r hr => ?_) ?_
  · refine map_transformed_family_le_of_factor g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨extractResidue K q r (linearForm g' 0 ^ (i % q) * linearForm g' 1 ^ (e - 1 - i)),
      degree_extractResidue_lt hr (degree_mul_lt_of_natDegree_le (natDegree_linear_form_pow_le g' 0 _)
          (degree_second_form_pow_lt g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (lt_residue_count_iff2 hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← extractResidue_expand_mul hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', right_independent_of_basis_change]
  · rw [← SubmoduleModel.Sub.map_one2 (StructuralData.pull q (transformedFamily g A) e), ← coeff_matrix_id]
    refine pull_map_le hq _ fun r hr => ?_
    refine map_transformed_family_le_of_factor g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (linearForm g 1 ^ ((e + q - 1 - r) / q - 1 - i)), degree_lt_of_natDegree_lt ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (lt_residue_count_iff2 hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (natDegree_linear_form_pow_le g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, insertResidue_apply, right_independent_of_basis_change, map_mul, map_pow, ← hl, pow_mul]
      ring

end PolynomialAction
end LocalModels
end AuxiliaryTheory
