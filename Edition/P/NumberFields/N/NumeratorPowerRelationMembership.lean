/- Reading edition
Combines a bounded monomial decomposition with Frobenius relation membership and degree
estimates to establish the required submodule membership for a lifted numerator power.
-/

import P.NumberFields.F.FirstStageAndNumeratorConditions

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.Gadget (initialNumeratorDegree annihilatingPolynomialDegreeBound stageVanishingOrder successorOrderBase numeratorPower)
open ArithmeticCore.Gadget.MonicPolynomialData (frobeniusRootMatrix)

namespace NumeratorPowerMembership

theorem frobeniusLift_mem_weight_of_totalDegree_le {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] (f : MvPolynomial (Constraint r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : wittFrobeniusSubstitution p (auxVarDepth r m) K f ∈ weightAtMost p (auxVarDepth r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [mem_exactWeight_iff.1 (homogeneous_lift_exactWeight (p := p) (fun _ => Nat.succ_pos m) (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem frobenius_lift_mul_mem_weight_product {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] {S : Submodule K (CoordPolynomial K (auxVarDepth r m))}
    {x f : MvPolynomial (Constraint r) K} {n : ℕ} (hx : wittFrobeniusSubstitution p (auxVarDepth r m) K x ∈ S) (hf : f.totalDegree ≤ n) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (x * f) ∈ S * weightAtMost p (auxVarDepth r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (frobeniusLift_mem_weight_of_totalDegree_le f hf)

theorem total_degree_mul_le_add2 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem stage_parameter_bounds (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    stageOrder q s l m κ 1 = 8 * successorOrderBase q s l m κ ∧ 24 * successorOrderBase q s l m κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 := by
  refine ⟨by simp [stageOrder, stageVanishingOrder], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold annihilatingPolynomialDegreeBound
  simp only [stageVanishingOrder]
  set T := numeratorPower q m + Gadget.depthScaledWeightBound s l m + initialNumeratorDegree q s l m
  set S := successorOrderBase q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end NumeratorPowerMembership

open NumeratorPowerMembership in
theorem numerator_power_membership : NumeratorPowerMembership := by
  intro hFirst hSecond q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := stage_parameter_bounds q s l m κ r hq hr
  set PrimeFieldClosure := PrimeCoordinates.PrimeFieldClosure p
  set paramA := initialNumeratorDegree q s l m with hBDef7
  set B := successorOrderBase q s l m κ with hB
  set G := stageOrder q s l m κ 1
  set N := annihilatingPolynomialDegreeBound 1 q r s l m κ / 2
  set c := frobeniusRootMatrix p PrimeFieldClosure m M
  have hc : c ≠ 0 := (hM.map (frobeniusRootMatrix p PrimeFieldClosure m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hSecond PrimeFieldClosure r h δ G c h0 hh hc
  set a := (X Constraint.denominatorVar : MvPolynomial (Constraint r) PrimeFieldClosure)
  set u := (C c⁻¹ ^ G : MvPolynomial (Constraint r) PrimeFieldClosure) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (paramA + δ) = a ^ paramA * aeval ![a, X Constraint.numeratorVar] h * (u * Q₁) + a ^ G * (u * a ^ paramA * Q₂) +
      (X Constraint.bezoutFirst * a + X Constraint.bezoutSecond * X Constraint.numeratorVar - C c) * (u * a ^ paramA * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ paramA) * hE - (a ^ δ * a ^ paramA) * hu1
  have hB1 : paramA + κ + 1 ≤ B := by rw [hBDef7, hB, successorOrderBase]
  have hkPos : 1 ≤ k := by omega
  have hPolyMem : wittFrobeniusSubstitution p (auxVarDepth r m) PrimeFieldClosure (X Constraint.bezoutFirst * a + X Constraint.bezoutSecond * X Constraint.numeratorVar - C c) ∈
      relationSubmodule2 p PrimeFieldClosure r m k (wittRelationPolys p PrimeFieldClosure r (numeratorPower q m) g₀ θ s₀ n₀ M) := by
    have e : (X Constraint.bezoutFirst * a + X Constraint.bezoutSecond * X Constraint.numeratorVar - C c : MvPolynomial (Constraint r) PrimeFieldClosure) =
        map (frobeniusRootMatrix p PrimeFieldClosure m) (wittRelationPolys p PrimeFieldClosure r (numeratorPower q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, wittRelationPolys, auxiliaryPolynomialSystem]
    rw [e]
    exact hFirst p PrimeFieldClosure r m k _ 4 hkPos
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ paramA).totalDegree ≤ paramA := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (frobenius_lift_mul_mem_weight_product ?_ ?_) (frobenius_lift_mul_mem_weight_product ?_ ?_)) (frobenius_lift_mul_mem_weight_product ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := total_degree_mul_le_add2 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := total_degree_mul_le_add2 (total_degree_mul_le_add2 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hPolyMem)
  · have := total_degree_mul_le_add2 (total_degree_mul_le_add2 hu0 haK) h3
    omega

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
