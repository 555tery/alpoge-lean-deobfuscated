/- Reading edition
Isolates the changing factor in each interpolated product and combines its bounded
monomial decomposition with degree estimates to establish successive membership.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatements
import P.Arithmetic.H.HeightEliminationNumericalBounds

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

section alg
variable {K : Type} [Field K] {d r : ℕ}

def mixedFactor (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (AuxVar2 r × Fin d) K :=
  if j ≤ (i : ℕ) then polynomialCopy K d r h i else auxiliaryMonomial K d r κ δ i

theorem interpolated_product_eq_prod (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    stageProduct2 K d r h κ δ j = ∏ i, mixedFactor (r := r) h κ δ j i := by
  unfold stageProduct2 mixedFactor
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem interpolated_product_eq_factor_mul (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    stageProduct2 K d r h κ δ j = polynomialCopy K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mixedFactor (r := r) h κ δ j i ∧
    stageProduct2 K d r h κ δ (j + 1) = auxiliaryMonomial K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mixedFactor (r := r) h κ δ j i := by
  constructor
  · rw [interpolated_product_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [mixedFactor]
  · rw [interpolated_product_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [mixedFactor]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hCastINeJ : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [mixedFactor]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

theorem total_degree_prod_copy_X_le (s : Finset (Fin d)) (y : AuxVar2 r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (AuxVar2 r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem polynomial_copy_total_degree_le (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (polynomialCopy K d r h i).totalDegree ≤ δ := by
  have H : (polynomialCopy K d r h i).IsHomogeneous (1 * δ) := by
    unfold polynomialCopy
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

theorem monomial_factor_total_degree_le (κ δ : ℕ) (i : Fin d) :
    (auxiliaryMonomial K d r κ δ i).totalDegree ≤ δ + interpolationExponent d κ i + interpolationExponent d κ i * d := by
  unfold auxiliaryMonomial
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((total_degree_prod_copy_X_le _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)

end alg

theorem frobenius_lift_mem_weight_at_most {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    wittFrobeniusSubstitution p dep K f ∈ weightAtMost p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [mem_exactWeight_iff.1 (homogeneous_lift_exactWeight (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem step_bound_le_half_required_degree {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * degreeStepFactor d κ j) + degreeStepFactor d κ (j + 1) * d + 3 * degreeStepFactor d κ (j + 1) + κ ≤ requiredDegree d r s l m κ / 2 := by
  have hG : degreeStepFactor d κ (j + 1) = 8 * d * degreeStepFactor d κ j := by unfold degreeStepFactor; ring
  have hStep := first_order_le_successor_order hd κ j
  have hmono := geometric_order_mono hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hFiftyBound : 50 * d * degreeStepFactor d κ (d + 1) ≤ requiredDegree d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (degreeStepFactor d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * degreeStepFactor d κ (d + 1) ≤ requiredDegree d r s l m κ := by
      unfold requiredDegree
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * degreeStepFactor d κ (d + 1) * 2 = 100 * d * 1 * degreeStepFactor d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * degreeStepFactor d κ j ≤ degreeStepFactor d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : degreeStepFactor d κ (j + 1) ≤ d * degreeStepFactor d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have hMulMono := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith

theorem interpolated_product_step_membership : interpolatedProductStepMembership := by
  intro hMainInput hWittInput hAuxInput s l m κ d r k hd hr hl hk p _ hkp h δ hFormHeight hh hδ j hj
  have hB := step_bound_le_half_required_degree hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    hAuxInput (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h δ (degreeStepFactor d κ (j + 1)) ⟨j, hj⟩ hFormHeight hh
  obtain ⟨polyFamily, hPolySpec⟩ := interpolated_product_eq_factor_mul (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with hInvNonneg4
  set G := degreeStepFactor d κ (j + 1) with hGEq2
  set R := ∏ i ∈ Finset.univ.erase i0, mixedFactor (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (AuxVar2.c, i') : MvPolynomial (AuxVar2 r × Fin d) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))) ^ G with hC'
  have hmi : auxiliaryMonomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r κ δ i0 = X (AuxVar2.c, i0) ^ δ * X (AuxVar2.m, i0) ^ G * C' := rfl
  have hMonomialEq : (X (AuxVar2.c, i0) : MvPolynomial (AuxVar2 r × Fin d) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) ^ G * C' =
      (∏ i, X (AuxVar2.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (AuxVar2.c, i) : MvPolynomial (AuxVar2 r × Fin d) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))) (Finset.mem_univ i0))
  have key : stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ (j + 1) =
      stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ j * (C' * Q₁) + (∏ i, X (AuxVar2.c, i)) ^ G * (R * Q₂) +
      indexedRelation (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r 4 i0 * (R * C' * Q₃) + indexedRelation (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r 5 i0 * (R * C' * Q₄) := by
    rw [hPolySpec, polyFamily, hmi, hE, ← hMonomialEq]; ring
  have hKPos : 1 ≤ k := by
    have := (required_degree_lower_bounds s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (indexedRelation (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r t i0) ∈
      copiedRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k := by
    intro t
    have a1 := hMainInput p r m k t hKPos
    obtain ⟨hMemSpan, hDegree, -⟩ := hWittInput p d r m k i0
    have a2 := hMemSpan (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, hDegree] at a2
    exact a2
  have hTotalDegLe : ∀ i : Fin d, (mixedFactor (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * degreeStepFactor d κ j := by
    intro i
    unfold mixedFactor
    split_ifs with hji
    · exact (polynomial_copy_total_degree_le h hh i).trans (by omega)
    · refine (monomial_factor_total_degree_le κ δ i).trans ?_
      have : interpolationExponent d κ i ≤ degreeStepFactor d κ j := geometric_order_mono hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold interpolationExponent at *
      nlinarith
  have hRDegLe : R.totalDegree ≤ d * (κ + (d + 1) * degreeStepFactor d κ j) := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hTotalDegLe i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hCDegLe : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((total_degree_prod_copy_X_le _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : AuxVar2 r × Fin d, 1 ≤ copiedAuxVarDepth d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (AuxVar2 r × Fin d) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
      y.totalDegree ≤ requiredDegree d r s l m κ / 2 →
      wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ y ∈ weightAtMost p (copiedAuxVarDepth d r m) _ 1 ((requiredDegree d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => frobenius_lift_mem_weight_at_most h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega

end ArithmeticCore.A
