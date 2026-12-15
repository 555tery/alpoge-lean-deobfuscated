/- Reading edition
Develops matrix invariance and polynomial degree estimates for projective star data, then
bounds slot dimensions by sums of evaluation dimensions.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveFiltrationData
public import P.Auxiliary.C.CoordinateBlockSubmoduleDimensions
public import P.Auxiliary.P.PolynomialCoefficientActionsAndSupport

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels
namespace ProjectiveStarData
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem arithmeticAction_mem_const_sigmaTensor (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι →
    M.W} (hx : x ∈ (productSub fun _ : ι => S).1) :
    act2 M.W t x ∈ (productSub fun _ : κ => S).1 := by
  refine (mem_sigmaTensor_iff _ _).2 fun k => ?_
  have e : (fun _ : Unit => act2 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [arithmeticAction_apply]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((mem_sigmaTensor_iff _ _).1 hx i)

theorem mem_const_sigmaTensor_of_action_mem [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : act2 M.W t x ∈ (productSub fun _ : ι => S).1) : x ∈ (productSub fun _ : ι => S).1 := by
  have := arithmeticAction_mem_const_sigmaTensor t⁻¹ hx
  rwa [arithmeticAction_comp_apply, Matrix.nonsing_inv_mul t ht.isUnit, arithmeticAction_one_apply] at this

theorem dim_map_le (t : Matrix κ ι K) (A : M.Sub ι) : size2 (M := M) (A.map t) ≤ size2 A := by
  rw [dim_eq_map_add_ker t A]
  exact le_add_of_nonneg_right (dim_nonneg _)

theorem dim_le_of_map_le_sup (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    size2 A ≤ size2 (M := M) (A ⊓ Z.comap2 t) + size2 B := by
  have h₁ := dim_eq_map_add_ker t A
  have h₂ := dim_eq_map_add_ker t (A ⊓ Z.comap2 t)
  have h₃ := dim_sup_add_dim_inf (M := M) (A.map t) Z
  have h₄ := dim_sup_add_dim_inf B Z
  have h₅ := dim_mono (M := M) (sup_le h le_sup_right)
  have h₆ := dim_nonneg (B ⊓ Z)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono2 t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem transformedFamily_le_of_row_smul {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : PolynomialAction.transformedFamily g A e ≤
        PolynomialAction.transformedFamily g' A e := by
  have hl : linearForm g 0 = C c * linearForm g' 0 := by simp [linearForm, h, mul_add, mul_assoc]
  have := PolynomialAction.map_transformed_family_le_of_factor g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * linearForm g 1 ^ (e - 1 - i), PolynomialAction.degree_mul_lt_of_natDegree_le (m :=
        0) (by rw [← C_pow, natDegree_C]) (PolynomialAction.degree_second_form_pow_lt g hi) le_rfl, by
      simp only [PolynomialAction.right_independent_of_basis_change, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [PolynomialAction.coeff_matrix_id, SubmoduleModel.Sub.map_one2] at this

theorem dim_le_sum_eval {a : StructuralData M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).comap2 (shiftMatrix p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    size2 (a e) ≤ ∑ r ∈ Finset.range e, size2 (M := M) ((a (r + 1)).map (evalRow p (r + 1))) := by
  induction e with
  | zero => rw [eq_of_isEmpty (a 0) ⊥, dim_bot, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, dim_eq_map_add_ker (evalRow p (e + 1)), comap_evalRow_bot_eq_map_shiftMatrix hp, inf_comm, ← map_comap_eq2]
    linarith [dim_map_le (shiftMatrix p.2 (-p.1) e) ((a (e + 1)).comap2 (shiftMatrix p.2 (-p.1) e)), dim_mono (h e)]

theorem eval_row_mul_mult_matrix (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    evalRow (s, 1) e' * multMatrix q e e' = q.eval s • evalRow (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, evalRow, multMatrix, this, mul_comm]

variable {k : ℕ} (D : Data2 M k)

def slotPolynomial (i : ℕ) : K[X] := ∏ v, linearForm (D.g v) 0 ^ i

theorem natDegree_prod_linearForm_pow_le (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, linearForm (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => PolynomialAction.natDegree_linear_form_pow_le _ 0 i).trans_eq (smul_eq_mul ..))

theorem natDegree_slotPolynomial_le (i : ℕ) : (slotPolynomial D i).natDegree ≤ k * i := by
  simpa [slotPolynomial] using natDegree_prod_linearForm_pow_le D Finset.univ i

def slotDegree (S : M.Sub Unit) (i : ℕ) : StructuralData M := fun e =>
  (D.product_le_sections (k * i + e) ⊓ productSub fun _ => S).comap2 (multMatrix (slotPolynomial D i) e (k * i + e))

theorem mem_slotDegree_of_mem_transformed {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (productSub fun _ => S).1)
    (hx : ∀ v, x ∈ (PolynomialAction.transformedFamily (D.g v) (fun r => (D.z v).step (D.R v - (i + r :
        ℕ))) e).1) : x ∈ (slotDegree D S i e).1 := by
  refine mem_comap2.2 ⟨PolynomialTruncation.mem_iInf_iff.2 fun v => ?_, arithmeticAction_mem_const_sigmaTensor _ hS⟩
  refine PolynomialAction.map_transformed_family_le_of_factor (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (slotPolynomial D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := natDegree_prod_linearForm_pow_le D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, PolynomialAction.degree_mul_lt_of_natDegree_le hd (PolynomialAction.degree_second_form_pow_lt
        (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, slotPolynomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
        PolynomialAction.right_independent_of_basis_change]
    ring

variable [Infinite K]

theorem exists_eval_ne_zero : ∃ s : K, ∀ v, (linearForm (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, linearForm (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    simp only [linearForm, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem dim_slotDegree_le_sum_eval (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    size2 (slotDegree D S i e) ≤ ∑ r ∈ Finset.range e, size2 (M := M) (S ⊓ (D.supportFiltration.eval2 p).step
        (D.degree2 - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_eval_ne_zero D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.IsAdapted (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [Data2.ratio_scalar_descends] at h
    simp only [linearForm, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := natDegree_slotPolynomial_le D i
  refine (dim_le_sum_eval hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : multMatrix (slotPolynomial D i) (e + 1) (k * i + e + 1) * shiftMatrix 1 (-s) e =
        shiftMatrix 1 (-s) (k * i + e) * multMatrix (slotPolynomial D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [shiftMatrix_eq_multMatrix, PolynomialAction.mul_matrix_eq_coeff_matrix]
      rw [PolynomialAction.coeff_matrix_mul_eq_comp _ _ _ fun j hj => PolynomialAction.degree_mul_lt_of_natDegree_le h₁
          (PolynomialAction.degree_X_pow_lt hj) le_rfl,
        PolynomialAction.coeff_matrix_mul_eq_comp _ _ _ fun j hj => PolynomialAction.degree_mul_lt_of_natDegree_le hd
            (PolynomialAction.degree_X_pow_lt hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (slotPolynomial D i)]
    intro x hx
    have hx' : act2 M.W (shiftMatrix 1 (-s) (k * i + e)) (act2 M.W (multMatrix (slotPolynomial D i) e (k * i + e)) x) ∈
        (D.product_le_sections (k * i + e + 1) ⊓ productSub fun _ => S).1 := by
      rw [arithmeticAction_comp_apply, ← comm, ← arithmeticAction_comp_apply]
      exact hx
    exact ⟨(D.sections_comap_linear (α := 1) (β := -s) hoff _).le hx'.1, (StructuralData.isSaturated_const S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.generatedFamily (k * i + r + 1)).inf2 (SaturatedFamily.const S)
    have h₁ : (slotDegree D S i (r + 1)).map (evalRow (s, 1) (r + 1)) ≤ 𝔟.eval2 (s, 1) := by
      have hc : (slotPolynomial D i).eval s ≠ 0 := by
        rw [slotPolynomial, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← map_smul_of_isUnit hc.isUnit, ← eval_row_mul_mult_matrix s (e' := k * i + (r + 1)) (by omega), ← SubmoduleModel.Sub.map_map2]
      refine le_iSup_of_le (k * i + r + 1) (map_mono2 _ ((map_comap_le2 _ _).trans ?_))
      exact inf_le_inf_right _ (D.sections_le_saturatedFamily le_rfl)
    have h₂ : 𝔟.eval2 p ≤ S ⊓ (D.supportFiltration.eval2 p).step (D.degree2 - (k * i + r : ℕ)) := by
      refine le_inf ((SaturatedFamily.eval_mono (fun _ => inf_le_right) p).trans_eq (SaturatedFamily.eval_const2 S p)) ?_
      have : D.stepIndex (D.degree2 - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [Data2.stepIndex, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [Data2.supportFiltration_eval_step, this]
      exact SaturatedFamily.eval_mono (fun _ => inf_le_left) p
    exact (dim_mono h₁).trans (((𝔟.dim_eval_eq_growthRate hs₀).trans (𝔟.dim_eval_eq_growthRate hp).symm).trans_le (dim_mono h₂))

end ProjectiveStarData
end AuxiliaryTheory.LocalModels
