/- Reading edition
Shows that the backward Witt shear undoes the forward shear, identifies its coordinate
images and bounds the weight growth of both substitutions.
-/

import P.Arithmetic.F.FactoredQuotientMembershipCriteria
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.Arithmetic.R.RelationDegreeAndHouseBounds

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

namespace WittShear

section HasWittDegreeBound
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ}

theorem has_witt_degree_bound_int_cast3 (c : ℤ) : WittAuxiliary.HasWittDegreeBound Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact WittAuxiliary.HasWittDegreeBound.topPath
  | succ i ih => push_cast; exact ih.add WittAuxiliary.HasWittDegreeBound.one2
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WittAuxiliary.HasWittDegreeBound.one2.neg2

theorem has_witt_degree_bound_prod {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WittAuxiliary.HasWittDegreeBound Φ (γ i) m (c i)) : WittAuxiliary.HasWittDegreeBound Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittAuxiliary.HasWittDegreeBound.one2
  | insert i t polynomialCopy ih =>
    rw [Finset.prod_insert polynomialCopy, Finset.sum_insert polynomialCopy]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem has_witt_degree_bound_aeval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, WittAuxiliary.HasWittDegreeBound Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    WittAuxiliary.HasWittDegreeBound Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WittAuxiliary.HasWittDegreeBound Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    has_witt_degree_bound_prod _ fun n _ => (hU n).pow (a n)
  have h2 := (has_witt_degree_bound_int_cast3 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine WittAuxiliary.HasWittDegreeBound.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2

omit [Fact p.Prime] in
theorem map_aeval_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end HasWittDegreeBound

section FieldParams
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def hNormLe9 : CoordinateFamily p (AuxVar2 r) (CoordPolynomial K (auxVarDepth r m)) := fun y => if y = AuxVar2.prodA then wittVariables p (auxVarDepth r m) K AuxVar2.prodA + aeval (wittVariables p (auxVarDepth r m) K) (auxTensorSum r)
    else if y = AuxVar2.base_specialization then wittVariables p (auxVarDepth r m) K AuxVar2.base_specialization + aeval (wittVariables p (auxVarDepth r m) K) (auxTensorDifference r) else wittVariables p (auxVarDepth r m) K y
def shiftedWittVariables : CoordinateFamily p (AuxVar2 r) (CoordPolynomial K (auxVarDepth r m)) := fun y => if y = AuxVar2.prodA then wittVariables p (auxVarDepth r m) K AuxVar2.prodA - aeval (wittVariables p (auxVarDepth r m) K) (auxTensorSum r)
    else if y = AuxVar2.base_specialization then wittVariables p (auxVarDepth r m) K AuxVar2.base_specialization - aeval (wittVariables p (auxVarDepth r m) K) (auxTensorDifference r) else wittVariables p (auxVarDepth r m) K y

theorem shear_forward_eq_ev : additiveCorrection p K r m = ev (p := p) K (auxVarDepth r m) (hNormLe9 p K r m) := rfl
theorem shear_backward_eq_ev : productShiftEnd p K r m = ev (p := p) K (auxVarDepth r m) (shiftedWittVariables p K r m) := rfl
end FieldParams

theorem rel_zero_eq_prod_a_sub (r : ℕ) : rel r 0 = X AuxVar2.prodA - auxTensorSum r := rfl
theorem rel_one_eq_prodB_sub_tensor (r : ℕ) : rel r 1 = X AuxVar2.base_specialization - auxTensorDifference r := rfl

theorem tensor_evals_eq_of_agree_off_products {r : ℕ} {A : Type} [CommRing A] {f f' : AuxVar2 r → A}
    (h : ∀ y, y ≠ AuxVar2.prodA → y ≠ AuxVar2.base_specialization → f y = f' y) : aeval f (auxTensorSum r) = aeval f' (auxTensorSum r) ∧ aeval f (auxTensorDifference r) = aeval f' (auxTensorDifference r) := by
  have hu : ∀ v j, f (AuxVar2.u v j) = f' (AuxVar2.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (AuxVar2.q i) = f' (AuxVar2.q i) := fun i => h _ (by simp) (by simp)
  have hAuxVarEq : f AuxVar2.unitA = f' AuxVar2.unitA := h _ (by simp) (by simp)
  have hbe : f AuxVar2.unitB = f' AuxVar2.unitB := h _ (by simp) (by simp)
  constructor <;> simp [auxTensorSum, auxTensorDifference, scale2, map_prod, hu, hq, hAuxVarEq, hbe]

end WittShear


namespace WittShear
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

def productVariables (r : ℕ) : Finset (AuxVar2 r) := {AuxVar2.prodA, AuxVar2.base_specialization}
def forwardDegreeWeight (r : ℕ) (l : AuxVar2 r) : ℕ := if l ∈ productVariables r then 1 + 6 * r ^ 4 else 1
def productIndicatorDegree (r : ℕ) (l : AuxVar2 r) : ℕ := if l ∈ productVariables r then 1 else 0

theorem prodB_ne_prodA : (AuxVar2.base_specialization : AuxVar2 r) ≠ AuxVar2.prodA := by simp

theorem backward_family_eq_of_other {y : AuxVar2 r} (ha : y ≠ AuxVar2.prodA) (hb : y ≠ AuxVar2.base_specialization) : shiftedWittVariables p K r m y = wittVariables p (auxVarDepth r m) K y := by
  simp [shiftedWittVariables, ha, hb]
theorem forward_family_eq_of_other {y : AuxVar2 r} (ha : y ≠ AuxVar2.prodA) (hb : y ≠ AuxVar2.base_specialization) : hNormLe9 p K r m y = wittVariables p (auxVarDepth r m) K y := by
  simp [hNormLe9, ha, hb]
theorem backward_family_prodA : shiftedWittVariables p K r m AuxVar2.prodA = aeval (wittVariables p (auxVarDepth r m) K) (rel r 0) := by
  simp [shiftedWittVariables, rel_zero_eq_prod_a_sub, map_sub]
theorem backward_family_prodB : shiftedWittVariables p K r m AuxVar2.base_specialization = aeval (wittVariables p (auxVarDepth r m) K) (rel r 1) := by
  simp [shiftedWittVariables, rel_one_eq_prodB_sub_tensor, map_sub, prodB_ne_prodA]
theorem forward_family_prodA : hNormLe9 p K r m AuxVar2.prodA = wittVariables p (auxVarDepth r m) K AuxVar2.prodA + aeval (wittVariables p (auxVarDepth r m) K) (auxTensorSum r) := by
  simp [hNormLe9]
theorem forward_family_prodB : hNormLe9 p K r m AuxVar2.base_specialization = wittVariables p (auxVarDepth r m) K AuxVar2.base_specialization + aeval (wittVariables p (auxVarDepth r m) K) (auxTensorDifference r) := by
  simp [hNormLe9, prodB_ne_prodA]

theorem shear_backward_forward (Q : CoordPolynomial K (auxVarDepth r m)) : productShiftEnd p K r m (additiveCorrection p K r m Q) = Q := by
  set φ : CoordPolynomial K (auxVarDepth r m) →+* CoordPolynomial K (auxVarDepth r m) := (productShiftEnd p K r m : CoordPolynomial K (auxVarDepth r m) →+* CoordPolynomial K (auxVarDepth r m)) with hφ
  set U := wittVariables p (auxVarDepth r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (shiftedWittVariables p K r m l) := fun l => truncate_map_ev_genericWitt (K := K) (dep := auxVarDepth r m) (shiftedWittVariables p K r m) l
  have hR : ∀ R : MvPolynomial (AuxVar2 r) ℤ, aeval (shiftedWittVariables p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R hR2
    rw [map_aeval_int (WittVector.map φ) U R, map_aeval_int (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← map_aeval_int (WittVector.truncate (m + 1)) (shiftedWittVariables p K r m) R, hR2]
  have hBound53 := (tensor_evals_eq_of_agree_off_products (f := shiftedWittVariables p K r m) (f' := U) fun y ha hb => backward_family_eq_of_other ha hb)
  have h : ∀ l, WittVector.truncate (auxVarDepth r m l) (CoordinateFamily.map φ (hNormLe9 p K r m) l) =
      WittVector.truncate (auxVarDepth r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (hNormLe9 p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = AuxVar2.prodA
    · subst ha
      rw [forward_family_prodA, map_add, map_add, hR _ hBound53.1, hT]
      rw [show shiftedWittVariables p K r m AuxVar2.prodA = U AuxVar2.prodA - aeval U (auxTensorSum r) by simp [shiftedWittVariables, U], map_sub, sub_add_cancel]
    by_cases hb : l = AuxVar2.base_specialization
    · subst hb
      rw [forward_family_prodB, map_add, map_add, hR _ hBound53.2, hT]
      rw [show shiftedWittVariables p K r m AuxVar2.base_specialization = U AuxVar2.base_specialization - aeval U (auxTensorDifference r) by simp [shiftedWittVariables, U, prodB_ne_prodA], map_sub, sub_add_cancel]
    rw [forward_family_eq_of_other ha hb, hT, backward_family_eq_of_other ha hb]
  calc productShiftEnd p K r m (additiveCorrection p K r m Q) = ev K (auxVarDepth r m) (CoordinateFamily.map φ (hNormLe9 p K r m)) Q := by
        rw [shear_forward_eq_ev]; exact ev_map_eq _ _ _
    _ = ev K (auxVarDepth r m) U Q := by rw [ev_eq_of_truncate_eq h]
    _ = Q := ev_witt_variables Q

theorem shear_backward_prodA_coord (j : ℕ) (hj : j < m + 1) :
    productShiftEnd p K r m (X ⟨(AuxVar2.prodA, j), hj⟩) = (wittRelationValues2 p K r m 0).coeff j := by
  rw [shear_backward_eq_ev]
  refine (ev_X (p := p) (K := K) (dep := auxVarDepth r m) (shiftedWittVariables p K r m) ⟨(AuxVar2.prodA, j), hj⟩).trans ?_
  show (shiftedWittVariables p K r m AuxVar2.prodA).coeff j = _
  rw [backward_family_prodA]; rfl

theorem shear_backward_prodB_coord (j : ℕ) (hj : j < m + 1) :
    productShiftEnd p K r m (X ⟨(AuxVar2.base_specialization, j), hj⟩) = (wittRelationValues2 p K r m 1).coeff j := by
  rw [shear_backward_eq_ev]
  refine (ev_X (p := p) (K := K) (dep := auxVarDepth r m) (shiftedWittVariables p K r m) ⟨(AuxVar2.base_specialization, j), hj⟩).trans ?_
  show (shiftedWittVariables p K r m AuxVar2.base_specialization).coeff j = _
  rw [backward_family_prodB]; rfl

theorem shear_backward_fixes_other_coord (y : AuxVar2 r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ AuxVar2.prodA) (hb : y ≠ AuxVar2.base_specialization) :
    productShiftEnd p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [shear_backward_eq_ev]
  refine (ev_X (p := p) (K := K) (dep := auxVarDepth r m) (shiftedWittVariables p K r m) ⟨(y, j), hj⟩).trans ?_
  show (shiftedWittVariables p K r m y).coeff j = _
  rw [backward_family_eq_of_other ha hb]
  exact AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback.wittVariables_coeff (p := p) (K := K) (dep := auxVarDepth r m) (l := y) hj

end Main
end WittShear

namespace WittShear
section filtrationScore
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem ev_weight_bound_of_witt_degree {T : Finset (AuxVar2 r)} {g : AuxVar2 r → ℕ} {z : CoordinateFamily p (AuxVar2 r) (CoordPolynomial K (auxVarDepth r m))}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) T) (g l) m (z l))
    {A : CoordPolynomial K (auxVarDepth r m)} {γ : ℝ} (hA : A ∈ weightAtMost p (auxVarDepth r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (auxVarDepth r m) z A ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := ev_mem_filtration_of_slot_bound (Q := A) (weightFiltration p (auxVarDepth r m) K (m + 1) T) SevenSlotEmbedding.filtration_mono SevenSlotEmbedding.algebraMap_mem_weightFiltration_zero (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_weightAtMost_iff.1 hA a ha
      rw [indexWeight_eq_sum] at h2
      have e : ∑ l, (g l : ℝ) * ((slotDegree p a l : ℝ) * p / (p : ℝ) ^ (auxVarDepth r m l)) =
          (∑ l, (g l : ℝ) * (slotDegree p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [auxVarDepth]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := SevenSlotEmbedding.mem_weightAtMost_of_filtration (fun _ => le_rfl) h1
  refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

theorem witt_variable_degree_bound (T : Finset (AuxVar2 r)) (l : AuxVar2 r) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (wittVariables p (auxVarDepth r m) K l) :=
  (genericWitt_degreeBound (p := p) (dep := auxVarDepth r m) (K := K) (n := m + 1) T l m).of_eq2 (by split_ifs <;> simp)

theorem has_witt_degree_bound_witt_variables (l : AuxVar2 r) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) Finset.univ) 1 m (wittVariables p (auxVarDepth r m) K l) :=
  (witt_variable_degree_bound (p := p) (K := K) Finset.univ l).of_eq2 (by simp)

theorem tensor_polynomials_total_degree_le (hr : 2 ≤ r) : (auxTensorSum r).totalDegree ≤ 6 * r ^ 4 ∧ (auxTensorDifference r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have hSubRelZero : auxTensorSum r = X AuxVar2.prodA - rel r 0 := by rw [rel_zero_eq_prod_a_sub]; ring
  have hSubRelOne : auxTensorDifference r = X AuxVar2.base_specialization - rel r 1 := by rw [rel_one_eq_prodB_sub_tensor]; ring
  constructor
  · rw [hSubRelZero]; refine (totalDegree_sub _ _).trans (max_le ?_ (relation_degree_coeff_bound hr 0).1); rw [totalDegree_X]; exact h1
  · rw [hSubRelOne]; refine (totalDegree_sub _ _).trans (max_le ?_ (relation_degree_coeff_bound hr 1).1); rw [totalDegree_X]; exact h1

theorem witt_eval_degree_of_total_degree_le (f : MvPolynomial (AuxVar2 r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (wittVariables p (auxVarDepth r m) K) f) :=
  (has_witt_degree_bound_aeval SevenSlotEmbedding.filtration_mono zero_le_one has_witt_degree_bound_witt_variables f).mono SevenSlotEmbedding.filtration_mono
    (by rw [mul_one]; exact_mod_cast hf)

theorem shear_backward_weight_bound (hr : 2 ≤ r) (x : ℝ) (Q : CoordPolynomial K (auxVarDepth r m)) (hQ : Q ∈ weightAtMost p (auxVarDepth r m) K 1 x) :
    productShiftEnd p K r m Q ∈ weightAtMost p (auxVarDepth r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (shiftedWittVariables p K r m l) := by
    intro l
    by_cases ha : l = AuxVar2.prodA
    · subst ha; rw [backward_family_prodA]; exact witt_eval_degree_of_total_degree_le _ (relation_degree_coeff_bound hr 0).1
    by_cases hb : l = AuxVar2.base_specialization
    · subst hb; rw [backward_family_prodB]; exact witt_eval_degree_of_total_degree_le _ (relation_degree_coeff_bound hr 1).1
    rw [backward_family_eq_of_other ha hb]
    exact (has_witt_degree_bound_witt_variables l).mono SevenSlotEmbedding.filtration_mono h1
  have := SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) hz hQ
  rw [shear_backward_eq_ev]
  convert this using 2
  push_cast; ring

theorem shear_forward_weight_bounds (hr : 2 ≤ r) (x y : ℝ) (Q : CoordPolynomial K (auxVarDepth r m)) (hy : 0 ≤ y) (hx : Q ∈ weightAtMost p (auxVarDepth r m) K 1 x)
    (hab : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) y) :
    additiveCorrection p K r m Q ∈ weightAtMost p (auxVarDepth r m) K 1 (x + 6 * r ^ 4 * y) ∧
      additiveCorrection p K r m Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) y := by
  set U := wittVariables p (auxVarDepth r m) K
  obtain ⟨hBound53, hRb⟩ := tensor_polynomials_total_degree_le hr
  have hSixMulRPowFourNonneg : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) Finset.univ) (forwardDegreeWeight r l) m (hNormLe9 p K r m l) := by
      intro l
      by_cases ha : l = AuxVar2.prodA
      · subst ha
        have hg : ((forwardDegreeWeight r AuxVar2.prodA : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [forwardDegreeWeight, productVariables]
        rw [hg, forward_family_prodA]
        refine ((has_witt_degree_bound_witt_variables _).mono SevenSlotEmbedding.filtration_mono (by linarith)).add
          ((witt_eval_degree_of_total_degree_le (auxTensorSum r) hBound53).mono SevenSlotEmbedding.filtration_mono (by push_cast; linarith))
      by_cases hb : l = AuxVar2.base_specialization
      · subst hb
        have hg : ((forwardDegreeWeight r AuxVar2.base_specialization : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [forwardDegreeWeight, productVariables]
        rw [hg, forward_family_prodB]
        refine ((has_witt_degree_bound_witt_variables _).mono SevenSlotEmbedding.filtration_mono (by linarith)).add
          ((witt_eval_degree_of_total_degree_le (auxTensorDifference r) hRb).mono SevenSlotEmbedding.filtration_mono (by push_cast; linarith))
      have hg : ((forwardDegreeWeight r l : ℕ) : ℤ) = 1 := by simp [forwardDegreeWeight, productVariables, ha, hb]
      rw [hg, forward_family_eq_of_other ha hb]
      exact has_witt_degree_bound_witt_variables l
    have hA : Q ∈ weightAtMost p (auxVarDepth r m) K (fun l => ((forwardDegreeWeight r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine mem_weightAtMost_iff.2 fun a ha => ?_
      have h1 := mem_weightAtMost_iff.1 hx a ha
      have h2 := mem_weightAtMost_iff.1 hab a ha
      have e : indexWeight p (fun l => ((forwardDegreeWeight r l : ℕ) : ℝ)) a = indexWeight p 1 a + 6 * (r : ℝ) ^ 4 * indexWeight p (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) a := by
        rw [indexWeight_eq_sum, indexWeight_eq_sum, indexWeight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({AuxVar2.prodA, AuxVar2.base_specialization} : Finset (AuxVar2 r)) <;> simp [forwardDegreeWeight, productVariables, indicatorWeight2, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := ev_weight_bound_of_witt_degree hz hA
    rw [SevenSlotEmbedding.indicatorWeight_univ] at this
    rw [shear_forward_eq_ev]; exact this
  · set U' : AuxVar2 r → WittVector p (CoordPolynomial K (auxVarDepth r m)) := fun s => if s ∈ productVariables r then 0 else U s
    have hU' : ∀ s, WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) (productVariables r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ productVariables r
      · simp only [U', if_pos hs]; exact WittAuxiliary.HasWittDegreeBound.topPath
      · simp only [U', if_neg hs]; exact (witt_variable_degree_bound (productVariables r) s).of_eq2 (by simp [hs])
    have hcong : ∀ y, y ≠ AuxVar2.prodA → y ≠ AuxVar2.base_specialization → U y = U' y := fun y ha hb => by simp [U', productVariables, ha, hb]
    have h0 : ∀ R : MvPolynomial (AuxVar2 r) ℤ, aeval U R = aeval U' R →
        WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) (productVariables r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (has_witt_degree_bound_aeval SevenSlotEmbedding.filtration_mono le_rfl hU' R).mono SevenSlotEmbedding.filtration_mono (by simp)
    have hc := tensor_evals_eq_of_agree_off_products hcong
    have hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (auxVarDepth r m) K (m + 1) (productVariables r)) (productIndicatorDegree r l) m (hNormLe9 p K r m l) := by
      intro l
      by_cases ha : l = AuxVar2.prodA
      · subst ha
        have hg : ((productIndicatorDegree r AuxVar2.prodA : ℕ) : ℤ) = 1 := by simp [productIndicatorDegree, productVariables]
        rw [hg, forward_family_prodA]
        exact ((witt_variable_degree_bound (productVariables r) _).of_eq2 (by simp [productVariables])).add (h0 _ hc.1)
      by_cases hb : l = AuxVar2.base_specialization
      · subst hb
        have hg : ((productIndicatorDegree r AuxVar2.base_specialization : ℕ) : ℤ) = 1 := by simp [productIndicatorDegree, productVariables]
        rw [hg, forward_family_prodB]
        exact ((witt_variable_degree_bound (productVariables r) _).of_eq2 (by simp [productVariables])).add (h0 _ hc.2)
      rw [forward_family_eq_of_other ha hb]
      exact (witt_variable_degree_bound (productVariables r) l).of_eq2 (by simp [productIndicatorDegree])
    have hw : (fun l => ((productIndicatorDegree r l : ℕ) : ℝ)) = indicatorWeight2 (productVariables r) := by
      funext l; simp only [productIndicatorDegree, indicatorWeight2]; split_ifs <;> simp
    have := ev_weight_bound_of_witt_degree hz (hw ▸ hab)
    rw [shear_forward_eq_ev]; exact this

end filtrationScore
end WittShear

theorem witt_shear_properties : wittShearProperties := by
  intro p _ r m hr
  refine ⟨fun Q => WittShear.shear_backward_forward Q, fun j hj => ⟨WittShear.shear_backward_prodA_coord j hj, WittShear.shear_backward_prodB_coord j hj⟩,
    fun y j hj ha hb => WittShear.shear_backward_fixes_other_coord y j hj ha hb, fun x Q _ hQ => WittShear.shear_backward_weight_bound hr x Q hQ,
    fun x y Q hy hx hab => WittShear.shear_forward_weight_bounds hr x y Q hy hx hab⟩

end ArithmeticCore.A
