/- Reading edition
Bounds total degrees of interpolated product factors and Frobenius-lifted relations, then
proves that each successive interpolated product lies in the span of the previous one plus
an ideal, within a weight bound.
-/

module
public import P.Arithmetic.I.InterpolatedProductMembershipStatementsPart2

public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

namespace InterpolatedProductStep

section Approximation3
variable {K : Type} [Field K] {d r : ℕ}

def descend_point_through_preimmersion (baseDegree2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (Constraint r × Fin d) K :=
  if j ≤ (i : ℕ) then scaledPolynomialCopy K d r baseDegree2 h i else numeratorPowerProduct K d r baseDegree2 (E ((i : ℕ) + 1)) δ i

theorem interpolated_product_eq_prod2 (baseDegree2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    stageProduct2 K d r baseDegree2 E h δ j = ∏ i, descend_point_through_preimmersion (r := r) baseDegree2 E h δ j i := by
  unfold stageProduct2 descend_point_through_preimmersion
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem interpolated_product_eq_mul_prod_erase (baseDegree2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) {j : ℕ}
    (hj : j < d) :
    stageProduct2 K d r baseDegree2 E h δ j = scaledPolynomialCopy K d r baseDegree2 h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, descend_point_through_preimmersion (r := r) baseDegree2 E h δ j i ∧
      stageProduct2 K d r baseDegree2 E h δ (j + 1) = numeratorPowerProduct K d r baseDegree2 (E (j + 1)) δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, descend_point_through_preimmersion (r := r) baseDegree2 E h δ j i := by
  refine ⟨?_, ?_⟩ <;> rw [interpolated_product_eq_prod2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  · simp [descend_point_through_preimmersion]
  · congr 1
    · simp [descend_point_through_preimmersion]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hCastINeJ : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [descend_point_through_preimmersion]
      by_cases h1 : j ≤ (i : ℕ)
      · simp [h1, show j + 1 ≤ (i : ℕ) by omega]
      · simp [h1, show ¬j + 1 ≤ (i : ℕ) by omega]

theorem total_degree_mul_le_add2 {σ : Type} {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem totalDegree_C_pow_le_zero {σ : Type} (c : K) (n : ℕ) : (C c ^ n : MvPolynomial σ K).totalDegree ≤ 0 := by
  rw [← map_pow, totalDegree_C]

theorem totalDegree_rootForm_le (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (evalCopyForm K d r h i).totalDegree ≤ δ i := by
  have e : evalCopyForm K d r h i = rename ![(Constraint.denominatorVar, i), (Constraint.numeratorVar, i)] (h i) := by
    unfold evalCopyForm
    congr 1
    exact algHom_ext fun k => by fin_cases k <;> simp
  rw [e]
  refine (totalDegree_rename_le _ _).trans ?_
  by_cases h0 : h i = 0
  · simp [h0]
  · exact (hh.totalDegree h0).le

theorem totalDegree_prod_X_le (s : Finset (Fin d)) :
    (∏ i ∈ s, (X (Constraint.denominatorVar, i) : MvPolynomial (Constraint r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · rw [totalDegree_X]
  · simpa using Finset.card_le_univ s

theorem totalDegree_rootFactor_le (baseDegree2 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (scaledPolynomialCopy K d r baseDegree2 h i).totalDegree ≤ baseDegree2 + δ i :=
  total_degree_mul_le_add2 (totalDegree_X_pow _ _).le (totalDegree_rootForm_le h δ i hh)

theorem totalDegree_monomialFactor_le (baseDegree2 e : ℕ) (δ : Fin d → ℕ) (i : Fin d) :
    (numeratorPowerProduct K d r baseDegree2 e δ i).totalDegree ≤ baseDegree2 + δ i + e * d :=
  total_degree_mul_le_add2 (totalDegree_X_pow _ _).le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_prod_X_le _)))

end Approximation3

theorem frobenius_lift_mem_of_total_degree_le {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    wittFrobeniusSubstitution p dep K f ∈ weightAtMost p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [mem_exactWeight_iff.1 (homogeneous_lift_exactWeight (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem stage_vanishing_order_bounds (q s l m κ d r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j < d) :
    initialNumeratorDegree q s l m ≤ successorOrderBase q s l m κ ∧ κ + 1 ≤ successorOrderBase q s l m κ ∧
      successorOrderBase q s l m κ ≤ stageVanishingOrder d q s l m κ (j + 1) ∧
      (∀ i < j, stageVanishingOrder d q s l m κ (i + 1) ≤ stageVanishingOrder d q s l m κ (j + 1)) ∧
      8 * d * stageVanishingOrder d q s l m κ (j + 1) ≤ stageVanishingOrder d q s l m κ (d + 1) ∧
      50 * d * stageVanishingOrder d q s l m κ (d + 1) ≤ annihilatingPolynomialDegreeBound d q r s l m κ / 2 := by
  have hOneLeEightD : 1 ≤ 8 * d := by omega
  refine ⟨by unfold successorOrderBase; omega, by unfold successorOrderBase; omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [stageVanishingOrder]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hOneLeEightD)
  · simp only [stageVanishingOrder]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hOneLeEightD (by omega))
  · simp only [stageVanishingOrder]
    calc 8 * d * ((8 * d) ^ (j + 1) * successorOrderBase q s l m κ) = (8 * d) ^ (j + 2) * successorOrderBase q s l m κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hOneLeEightD (by omega))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    unfold annihilatingPolynomialDegreeBound
    calc 50 * d * stageVanishingOrder d q s l m κ (d + 1) * 2 = 100 * d * 1 * stageVanishingOrder d q s l m κ (d + 1) := by ring
      _ ≤ 100 * d * (q * r ^ 4) * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) (Nat.le_add_left _ _)
      _ = _ := by ring

theorem frobeniusLift_relation_mem_ideal (hWittInput2 : frobeniusRelationsMembership) (hLiftInput5 : copyEmbeddingProperties) (p : ℕ) [Fact p.Prime] (d q r m k K' : ℕ)
    (hk : 1 ≤ k) (L : WittSplittingData p (PrimeCoordinates.PrimeFieldClosure p) d q) (i : Fin d) :
    wittFrobeniusSubstitution p (constraintDepth d r m) _ (copiedBezoutRelation (PrimeCoordinates.PrimeFieldClosure p) d r (frobeniusRootMatrix p (PrimeCoordinates.PrimeFieldClosure p) m (L.coeffs3 i 2)) i) ∈
      productRelationSpace p (PrimeCoordinates.PrimeFieldClosure p) d r m k (L.differenceChartEquations r K') := by
  obtain ⟨witness, hWitness, -⟩ := hLiftInput5 p (PrimeCoordinates.PrimeFieldClosure p) d r m k (L.differenceChartEquations r K') i
  have e : copiedBezoutRelation (PrimeCoordinates.PrimeFieldClosure p) d r (frobeniusRootMatrix p (PrimeCoordinates.PrimeFieldClosure p) m (L.coeffs3 i 2)) i =
      rename (fun y => (y, i)) (map (frobeniusRootMatrix p (PrimeCoordinates.PrimeFieldClosure p) m) (L.differenceChartEquations r K' i 4)) := by
    simp [copiedBezoutRelation, WittSplittingData.differenceChartEquations, constraintPolynomial]
  rw [e, ← hWitness]
  exact witness (Submodule.mem_map_of_mem (hWittInput2 p (PrimeCoordinates.PrimeFieldClosure p) r m k (L.differenceChartEquations r K' i) 4 hk))

end InterpolatedProductStep

open InterpolatedProductStep in
theorem interpolated_step_proof : InterpolatedProductStep := by
  intro hWittInput2 hLiftInput5 hAuxiliary q s l m κ d r k hd hq hr hk p _ hkp L h δ hh j hj
  obtain ⟨hPreliminary, hPosBounds, hLeG, hEIndep, hGLePow, hN⟩ := stage_vanishing_order_bounds q s l m κ d r hd hq hr hj
  set i0 : Fin d := ⟨j, hj⟩
  set PrimeFieldClosure := PrimeCoordinates.PrimeFieldClosure p
  set baseBound := initialNumeratorDegree q s l m
  set E := stageVanishingOrder d q s l m κ (j + 1)
  set G' := stageVanishingOrder d q s l m κ (d + 1)
  set B := successorOrderBase q s l m κ
  set N := annihilatingPolynomialDegreeBound d q r s l m κ / 2
  set c := frobeniusRootMatrix p PrimeFieldClosure m (L.coeffs3 i0 2)
  have hc : c ≠ 0 := ((L.coeff_isUnit i0 2).map (frobeniusRootMatrix p PrimeFieldClosure m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hAuxiliary PrimeFieldClosure d r h δ E c i0 (hh i0).1 (hh i0).2.1 hc
  obtain ⟨stageWitness, hStageWitness⟩ := interpolated_product_eq_mul_prod_erase (K := PrimeFieldClosure) (r := r) baseBound (stageVanishingOrder d q s l m κ) h δ hj
  set R := ∏ i ∈ Finset.univ.erase i0, descend_point_through_preimmersion (K := PrimeFieldClosure) (r := r) baseBound (stageVanishingOrder d q s l m κ) h δ j i
  set P := ∏ i ∈ Finset.univ.erase i0, (X (Constraint.denominatorVar, i) : MvPolynomial (Constraint r × Fin d) PrimeFieldClosure) with hP
  set a := (X (Constraint.denominatorVar, i0) : MvPolynomial (Constraint r × Fin d) PrimeFieldClosure) with ha
  set u := (C c⁻¹ ^ E : MvPolynomial (Constraint r × Fin d) PrimeFieldClosure) with hu
  have hProdPowEq : (∏ i, (X (Constraint.denominatorVar, i) : MvPolynomial (Constraint r × Fin d) PrimeFieldClosure)) ^ E = a ^ E * P ^ E := by
    rw [← mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hu1 : u * C c ^ E = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : stageProduct2 PrimeFieldClosure d r baseBound (stageVanishingOrder d q s l m κ) h δ (j + 1) =
      stageProduct2 PrimeFieldClosure d r baseBound (stageVanishingOrder d q s l m κ) h δ j * (u * P ^ E * Q₁) +
        (∏ i, (X (Constraint.denominatorVar, i) : MvPolynomial (Constraint r × Fin d) PrimeFieldClosure)) ^ E * (u * a ^ baseBound * R * Q₂) +
        copiedBezoutRelation PrimeFieldClosure d r c i0 * (u * a ^ baseBound * P ^ E * R * Q₃) := by
    rw [hStageWitness, stageWitness, hProdPowEq]
    simp only [numeratorPowerProduct, scaledPolynomialCopy]
    rw [← hP, ← ha]
    linear_combination (u * (a ^ baseBound * P ^ E * R)) * hE - (a ^ δ i0 * (a ^ baseBound * P ^ E * R)) * hu1
  have hδ : δ i0 ≤ κ := (hh i0).2.2
  have hfac : ∀ i : Fin d, (descend_point_through_preimmersion (K := PrimeFieldClosure) (r := r) baseBound (stageVanishingOrder d q s l m κ) h δ j i).totalDegree ≤
      2 * B + E * d := by
    intro i
    have hi := (hh i).2.2
    unfold descend_point_through_preimmersion
    split_ifs with hji
    · have := totalDegree_rootFactor_le (r := r) baseBound h δ i (hh i).2.1
      nlinarith
    · have e1 := totalDegree_monomialFactor_le (K := PrimeFieldClosure) (r := r) baseBound (stageVanishingOrder d q s l m κ ((i : ℕ) + 1)) δ i
      have e2 := Nat.mul_le_mul_right d (hEIndep i (by omega))
      omega
  have hTotalDegreeRLe : R.totalDegree ≤ 2 * (d * B) + d * (E * d) := by
    rw [show 2 * (d * B) + d * (E * d) = d * (2 * B + E * d) by ring]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfac i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hTotalDegreePPowLe : (P ^ E).totalDegree ≤ E * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_prod_X_le _))
  have haK : (a ^ baseBound).totalDegree ≤ baseBound := (totalDegree_X_pow _ _).le
  have hu0 : u.totalDegree ≤ 0 := totalDegree_C_pow_le_zero _ _
  have hELeG : E ≤ G' := (Nat.le_mul_of_pos_left E (by omega)).trans hGLePow
  have hBLeG : B ≤ G' := hLeG.trans hELeG
  have hEDLeG : E * d ≤ G' :=
    ((Nat.mul_le_mul_left E (show d ≤ 8 * d by omega)).trans (le_of_eq (by ring))).trans hGLePow
  have hDEDLeDG : d * (E * d) ≤ d * G' := Nat.mul_le_mul_left d hEDLeG
  have hDBLeDG : d * B ≤ d * G' := Nat.mul_le_mul_left d hBLeG
  have hGLeDG : G' ≤ d * G' := Nat.le_mul_of_pos_left _ hd
  have hN' : 50 * (d * G') ≤ N := (le_of_eq (by ring)).trans hN
  have h0 : ∀ y : Constraint r × Fin d, 1 ≤ constraintDepth d r m y := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (Constraint r × Fin d) PrimeFieldClosure, y.totalDegree ≤ N →
      wittFrobeniusSubstitution p (constraintDepth d r m) _ y ∈ weightAtMost p (constraintDepth d r m) _ 1 (N : ℝ) := fun y hy => frobenius_lift_mem_of_total_degree_le h0 y hy
  have hOneLeK : 1 ≤ k := by
    have : 1 ≤ B := by omega
    have : 1 ≤ G' := by omega
    have : 50 * d * G' ≤ annihilatingPolynomialDegreeBound d q r s l m κ := hN.trans (Nat.div_le_self _ _)
    have : 1 ≤ d * G' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 50 * d * G' = 50 * (d * G') := by ring
    omega
  rw [key, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := total_degree_mul_le_add2 (total_degree_mul_le_add2 hu0 hTotalDegreePPowLe) h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · have := total_degree_mul_le_add2 (total_degree_mul_le_add2 (total_degree_mul_le_add2 hu0 haK) hTotalDegreeRLe) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (frobeniusLift_relation_mem_ideal hWittInput2 hLiftInput5 p d q r m k _ hOneLeK L i0))
  · have := total_degree_mul_le_add2 (total_degree_mul_le_add2 (total_degree_mul_le_add2 (total_degree_mul_le_add2 hu0 haK) hTotalDegreePPowLe) hTotalDegreeRLe) h3
    omega

end ArithmeticCore.Gadget.MonicPolynomialData
