/- Reading edition
Bounds displacement under finite renaming of a scaled prime image by the scaling factor
times the displacement of the original element.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {q : Nat.Primes}

private theorem dist_nu_smul_le2 (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).nu2 ((m : ℝ≥0) • y)) ((A.pl q).nu2 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).center_properties _ _).1.trans ?_
  rw [Filtration2.truncation_smul, Filtration2.truncation_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_truncation_le (A.pl q).mass_eq_one y y') (Nat.cast_nonneg m)

private theorem dist_smul_nu_smul_le (g : finiteRenamingGroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).nu2 ((m : ℝ≥0) • y)) ((A.pl q).nu2 ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.pl q).nu2 ((m : ℝ≥0) • y) = (A.pl q).nu2 ((m : ℝ≥0) • (g • y)) :=
    (ArithmeticModel.placeData_actOn (A := A) q g ((m : ℝ≥0) • y) y ((A.pl q).nu2 y)).1.symm.trans
      (congrArg (A.pl q).nu2 (A.toEquivariantModel.actOn_smul g (m : ℝ≥0) y))
  rw [h]
  exact dist_nu_smul_le2 m (g • y) y

theorem shearContraction_holds : ShearContractionReduction := by
  intro hScalingLaws initialInput hInitialConsequence firstConsequence auxiliaryInput secondConsequence extraInput initialExtraConsequence
  intro A d n ι _ _ K dep τ hK hS R q m hG
  have initialData := initialInput K dep τ hK hS
  have hInitialResult := hInitialConsequence K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hCoordFamily.1
  have hBudgetLower : ∀ α, K.hXAux ≤ budget K dep α := fun α => (initialData.size α).2
  have hSBound : StructuralData K.S R.Z (10 * K.π) 0 :=
    (auxiliaryInput K hK R.Z R.Z (budget K dep) 1 R.hCoordFamily hBudgetLower initialData.card.1).2.1
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.hundred_mul_q_pow_le_of_lt (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hOneLeInvLogPow : 1 ≤ K.invLogPow 60 := hK.one_le_inv_log_pow_of_le_sixty le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := initialExtraConsequence K dep τ hK hS q R.Z ((A.pl q).nu2 ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59) hloc (div_nonneg hK.piBound2.1.le (hK.prime_pow_real_pos 20).le)
      (mul_nonneg hm (hK.errorBound_pos 59).le) hG.step
    have hB := (extraInput R.Z ((A.pl q).nu2 ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.point2 q m) hL
    have h5 := secondConsequence K hK R.Z (prodA K dep τ) (action2 K dep τ) R.y₀ R.yp (K.invLogPow 60) (K.invLogPow 60) 100 100 1 1
      hSBound R.extension9 R.hYp.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, hInitialResult.top_and_neg_decomposition]
    have hd : dist ((A.pl q).nu2 ((m : ℝ≥0) • R.yp)) (R.point2 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1)) :=
      (dist_nu_smul_le2 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.invLogPow 59) = m * K.invLogPow 44 := by
      rw [mul_left_comm, hK.q_pow_mul_inv_log_pow_of_eq_add (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hHundredLeQSq : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.hundred_mul_q_pow_le_of_lt_real (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.invLogPow 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hInvLogPowLeLam2 : K.invLogPow 44 ≤ K.lam := (hK.errorBound_antitone (i := 0) (j := 44) (by norm_num)).trans_eq ValueContext.Admissible6.inv_log_pow_zero
      have hInvLogPowLeLam : K.invLogPow 60 ≤ K.lam := (hK.errorBound_antitone (i := 0) (j := 60) (by norm_num)).trans_eq ValueContext.Admissible6.inv_log_pow_zero
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hHundredLeQSq hK.eventually_lam_pos.le
      linarith [hK.eventually_one_le_lam]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.q_pow_mul_div_q_pow_of_eq_add K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.hundred_mul_q_pow_le_of_lt_real (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.piBound2.1.le (by norm_num) (by linarith)
    refine (extraInput R.Z (R.point2 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hScaledUnitBound := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hScaledUnitBound]
  ·
    intro g hoff
    have hGeodesicLeft : JointLawApproximation (R.Z ∘ Sum.inl) (budget K dep ∘ Sum.inl) 0 :=
      hScalingLaws.var.1 R.Z (budget K dep) 0 R.hCoordFamily ⟨Sum.inl, Sum.inl_injective⟩
    have hSBoundLeft : StructuralData K.S (R.Z ∘ Sum.inl) (10 * K.π) 0 :=
      (auxiliaryInput K hK (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) (budget K dep ∘ Sum.inl) 1 hGeodesicLeft
        (fun α => hBudgetLower (Sum.inl α)) initialData.card.2.1).2.1
    have h1 := (firstConsequence K hK (DigitLayerIndex K dep)).mv (R.Z ∘ Sum.inl) (activeLayerWeight K dep τ) R.y₀ (K.invLogPow 60) 100 1 g
      (fun α => hloc (Sum.inl α)) R.hBase45
    have h2 := (firstConsequence K hK (DigitLayerIndex K dep)).off _ _ _ _ _ 99 _ hoff h1
    have h3 := secondConsequence K hK (R.Z ∘ Sum.inl) (activeLayerWeight K dep τ) (activeLayerWeight K dep τ) (g • R.y₀) R.y₀ (K.invLogPow 60) (K.invLogPow 60)
      99 100 1 1 hSBoundLeft h2 R.hBase45 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.invLogPow 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_smul_nu_smul_le g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := secondConsequence K hK R.Z (prodA K dep τ) (prodA K dep τ) R.y₀ R.y₀ (K.invLogPow 60) (K.invLogPow 60) 100 100 1 1
      hSBound R.extension9 R.extension9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ norm2 R.y₀.center2 := by
      have h := dist_nonneg (x := (A.pl q).nu2 R.y₀) (y := ImportedChain.o)
      rwa [IndexSet.dist_center_origin] at h
    have hgd : 0 ≤ hRelation3 K.S (prodA K dep τ) 0 := Real.sqrt_nonneg _
    have hLogNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.xs2.1]
    have hJBound : K.invLogPow 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J := by
      refine mul_le_mul_of_nonneg_right ?_ hK.j_pos.le
      have h1 : K.invLogPow 73 ≤ K.lam := (hK.errorBound_antitone (i := 0) (j := 73) (by norm_num)).trans_eq ValueContext.Admissible6.inv_log_pow_zero
      have h2 := hK.hundred_mul_q_pow_le_of_lt_real (i := 0) (j := 8) (by norm_num)
      rw [pow_zero, mul_one] at h2
      nlinarith [hK.eventually_lam_pos]
    unfold LogWeightedDistanceBound boundedProductExpansion.point2
    rw [IndexSet.dist_center_origin, Filtration2.truncation_smul, normOf_smul, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * norm2 R.y₀.center2) = (m * Real.log (q : ℕ)) * norm2 R.y₀.center2 := by ring
      _ ≤ K.L * norm2 R.y₀.center2 := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (hRelation3 K.S (prodA K dep τ) 0 + K.invLogPow 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.l_pos.le
      _ = K.L * hRelation3 K.S (prodA K dep τ) 0 + K.invLogPow 73 * K.J := by rw [mul_add, ValueContext.Admissible6.l_mul_inv_log_pow]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by linarith [hInitialResult.all]

end ArithmeticCore.E.InfiniteDepthScaling
