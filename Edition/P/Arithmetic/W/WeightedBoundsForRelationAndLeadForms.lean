/- Reading edition
Establishes bounds on variable weights and weighted polynomial conditions for the
relation, powers of the leading form and products of the indexed forms.
-/

import P.Arithmetic.W.WeightedFormCoefficientEstimates

open scoped BigOperators
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial ConstraintPolynomialBounds

theorem relation_lead_and_form_weight_bounds : ConstraintPolynomialBounds := by
  intro r T k f hT hk
  obtain ⟨M, hMAux2⟩ : ∃ M, (r + 1) ^ 3 = M := ⟨_, rfl⟩
  have hM : 1 ≤ M := hMAux2 ▸ Nat.one_le_pow _ _ (Nat.succ_pos r)
  have hs2 : degreeBound14 r = 8 * M := by rw [← hMAux2]; rfl
  have hN : 50 * (T * degreeBound14 r) ≤ k := by rw [← mul_assoc]; exact hk
  rw [hs2] at hk
  have hTMLe : 400 * (T * M) ≤ k := by linarith
  have hTLower : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have hkM : 400 * M ≤ k := by linarith
  have wall : ∀ (g : RelationIndex3 r) (i : Fin 5), 0 < g.lossWeight i ∧ g.lossWeight i ≤ 41 * M := fun g i => by
    rw [← hMAux2]; exact auxiliary_weight_pos_and_le g i
  have height_gap_of_embedded_domain_inputs : ∀ s, f.formWeight s ≤ 41 * M := fun s => by rw [← hMAux2]; exact form_weight_le f s
  have hBezout3 : f.e ≤ M := by rw [← hMAux2]; exact (exponent_pos_and_le_cube f).2
  have hkMAux : f.k ≤ M := by rw [← hMAux2]; exact k_le_cube f
  have two_mul_dist_le_of_geodesics := wall f 2
  obtain ⟨u1, hLeMul3, hLeU⟩ := shift_factor_bounds f
  obtain ⟨s1, s2, hSumEstimate3⟩ := second_form_bounds f
  obtain ⟨t1, t2, hEstimate13⟩ := top_form_bounds f
  obtain ⟨one_le_y, y2, hCubeAux⟩ := auxiliary_variable_bounds f 0
  obtain ⟨hKPow, E2, GeometricPointStabilizers⟩ := auxiliary_variable_bounds f 1
  obtain ⟨n1, hFirstBound4, sampleDegrees⟩ := auxiliary_variable_bounds f 2
  have hShiftLe5 : (if f.shift then 8 else 1) ≤ 8 := by split_ifs <;> norm_num
  have hKLe : 400 * (T * M) * (400 * (T * M)) ≤ k * k := Nat.mul_le_mul hTMLe hTMLe
  have hTMMLe : T * M * M ≤ T * M * (T * M) := Nat.mul_le_mul_left (T * M) hTLower
  refine ⟨?_, ?_, ?_, fun s => ⟨(six_form_bounds f s).1, (six_form_bounds f s).2.2⟩, ?_⟩
  · rintro (l | ⟨g, i⟩)
    · exact ⟨Nat.one_pos, show 1 ≤ k by omega⟩
    · exact ⟨(wall g i).1, (wall g i).2.trans (by omega)⟩
  · refine ⟨f.e * (f.lossWeight 2 + if f.shift then 8 else 1), ?_, ?_, ?_, ?_⟩
    · unfold RelationIndex3.constraintPolynomial
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (total_degree_pow_le_of_le2 (total_degree_mul_le_of_le2 n1 t1) f.e).trans (by omega)
      · exact (total_degree_mul_le_of_le2 (total_degree_pow_le_of_le2 one_le_y f.k)
          (total_degree_pow_le_of_le2 (total_degree_mul_le_of_le2 hKPow (total_degree_mul_le_of_le2 u1 s1)) f.e)).trans (by omega)
    · intro a
      refine (abs_coeff_le_coeff_l1_norm _ a).trans ?_
      unfold RelationIndex3.constraintPolynomial
      refine (coeff_l1_norm_sub_le2 _ _).trans ?_
      have h1 := coeff_norm_pow_le_of_le3 (coeff_norm_mul_le_of_le3 hFirstBound4 t2) f.e
      have h2 := coeff_norm_mul_le_of_le3 (coeff_norm_pow_le_of_le3 y2 f.k)
        (coeff_norm_pow_le_of_le3 (coeff_norm_mul_le_of_le3 E2 (coeff_norm_mul_le_of_le3 hLeMul3 s2)) f.e)
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have h3 := three_pow_add_one_le_two_pow (n := f.e) (k := k) (by omega)
      linarith
    · unfold RelationIndex3.constraintPolynomial
      have hL := (sampleDegrees.mul hEstimate13).pow f.e
      have hR := (hCubeAux.pow f.k).mul ((GeometricPointStabilizers.mul (hLeU.mul hSumEstimate3)).pow f.e)
      simp only [smul_eq_mul] at hL hR
      rw [relation_weight_balance] at hR
      exact hL.sub hR
    · have h1 : f.e * (f.lossWeight 2 + if f.shift then 8 else 1) ≤ M * (49 * M) :=
        Nat.mul_le_mul hBezout3 (by omega)
      have h2 : 400 * M * (400 * M) ≤ k * k := Nat.mul_le_mul hkM hkM
      have h0 : 0 ≤ M * M := Nat.zero_le _
      rw [sq]
      linarith
  · have hlead : f.lead = f.scaleParameter ^ 2 * f.constraintVariable 2 ^ f.e * f.top ^ (f.e - 1) := rfl
    have hw := (lead_is_weighted_homogeneous f).pow T
    rw [hlead] at hw ⊢
    have hd := total_degree_mul_le_of_le2 (total_degree_mul_le_of_le2 (total_degree_pow_le_of_le2 u1 2)
      (total_degree_pow_le_of_le2 n1 f.e)) (total_degree_pow_le_of_le2 t1 (f.e - 1))
    have hc := coeff_norm_mul_le_of_le3 (coeff_norm_mul_le_of_le3 (coeff_norm_pow_le_of_le3 hLeMul3 2)
        (coeff_norm_pow_le_of_le3 hFirstBound4 f.e))
      (coeff_norm_pow_le_of_le3 t2 (f.e - 1))
    simp only [one_pow, one_mul] at hc
    have hc' := hc.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.sub_le f.e 1))
    have hfw : f.formWeight 2 ≤ 8 := hShiftLe5
    have hLogAux : f.leadWeight ≤ 63 * (M * M) := by
      have h1 : f.e * f.lossWeight 2 ≤ M * (41 * M) := Nat.mul_le_mul hBezout3 two_mul_dist_le_of_geodesics.2
      have h2 : (f.e - 1) * f.formWeight 2 ≤ M * 8 := Nat.mul_le_mul (by omega) hfw
      have h3 : 14 ≤ 14 * (M * M) := Nat.le_mul_of_pos_right 14 (Nat.mul_pos hM hM)
      have h4 : M * 8 ≤ 8 * (M * M) := by rw [mul_comm M 8]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left M hM)
      have h5 : (if f.shift then 14 else 0) ≤ 14 := by split_ifs <;> norm_num
      have hExpansion : f.leadWeight = (if f.shift then 14 else 0) + f.e * f.lossWeight 2 + (f.e - 1) * f.formWeight 2 := rfl
      rw [hExpansion]
      linarith
    refine ⟨(total_degree_pow_le_of_le2 hd T).trans ?_, fun a => (abs_coeff_le_coeff_l1_norm _ a).trans ?_, ?_, ?_⟩
    · have h1 : 2 * 1 + f.e * 1 + (f.e - 1) * 2 ≤ 5 * M := by omega
      have h2 := Nat.mul_le_mul_left T h1
      linarith
    · refine (coeff_norm_pow_le_of_le3 hc' T).trans ?_
      rw [← pow_mul]
      have h1 := Nat.mul_le_mul_right T hBezout3
      exact three_pow_le_two_pow_of_two_mul_le (n := f.e * T) (k := k) (by linarith)
    · simpa only [smul_eq_mul] using hw
    · have h1 := Nat.mul_le_mul_left T hLogAux
      have h0 : 0 ≤ T * M * (T * M) := Nat.zero_le _
      rw [sq]
      linarith
  · intro ψ
    have hψ : ∀ s, (ψ s : ℕ) ≤ T * degreeBound14 r := fun s => Nat.lt_succ_iff.mp (ψ s).isLt
    have hS : ∑ s, (ψ s : ℕ) ≤ 6 * (T * degreeBound14 r) := by
      calc ∑ s, (ψ s : ℕ) ≤ ∑ _s : Fin 6, T * degreeBound14 r := Finset.sum_le_sum fun s _ => hψ s
        _ = 6 * (T * degreeBound14 r) := by simp
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, fun a => (abs_coeff_le_coeff_l1_norm _ a).trans ?_, ?_, ?_⟩
    · calc ∑ s, (f.tripleForm s ^ (ψ s : ℕ)).totalDegree ≤ ∑ s, (ψ s : ℕ) * 2 :=
            Finset.sum_le_sum fun s _ => total_degree_pow_le_of_le2 (six_form_bounds f s).1 _
        _ = 2 * ∑ s, (ψ s : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ ≤ k := by linarith
    · refine (coeff_l1_norm_prod_le3 _ _).trans ?_
      calc ∏ s, coeffL1Norm4 (f.tripleForm s ^ (ψ s : ℕ)) ≤ ∏ s, (3 : ℤ) ^ (ψ s : ℕ) :=
            Finset.prod_le_prod₀ (fun s _ => coeff_l1_norm_nonneg2 _) fun s _ => coeff_norm_pow_le_of_le3 (six_form_bounds f s).2.1 _
        _ = 3 ^ ∑ s, (ψ s : ℕ) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ k := three_pow_le_two_pow_of_two_mul_le (by linarith)
    · have h := IsWeightedHomogeneous.prod Finset.univ (fun s => f.tripleForm s ^ (ψ s : ℕ))
        (fun s => (ψ s : ℕ) • f.formWeight s) fun s _ => (six_form_bounds f s).2.2.pow _
      simpa only [smul_eq_mul] using h
    · calc ∑ s, (ψ s : ℕ) * f.formWeight s ≤ ∑ s, (ψ s : ℕ) * (41 * M) :=
            Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (height_gap_of_embedded_domain_inputs s)
        _ = (∑ s, (ψ s : ℕ)) * (41 * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ k ^ 2 := by
            have h1 := Nat.mul_le_mul_right (41 * M) hS
            have h2 := Nat.mul_le_mul hN hkM
            have h0 : 0 ≤ T * degreeBound14 r * M := Nat.zero_le _
            rw [sq]
            linarith

end ArithmeticCore.Flat.ExplicitAbc
