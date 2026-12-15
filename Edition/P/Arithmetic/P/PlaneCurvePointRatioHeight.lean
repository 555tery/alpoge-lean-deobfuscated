/- Reading edition
Using elementary height inequalities, bounds the height of a coordinate ratio of a plane
curve point by the chart height, either directly or through a point on the chart.
-/

import P.Arithmetic.P.PlaneCurveShearChart
import P.Arithmetic.N.NormalizedChartEvaluation
import P.Arithmetic.P.PlaneCurveChartHomogeneity
import P.Arithmetic.R.RootHeightBoundOnChart
import P.Arithmetic.R.RootHeightAtInfinityChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

section EffectiveMixedShimuraModelForm
variable [NumberField F]

private theorem ht_nonneg5 (x : F) : 0 ≤ StatementData.ht x := by
  unfold StatementData.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_one4 : StatementData.ht (1 : F) = 0 := by
  unfold StatementData.ht; rw [Height.logHeight₁_one, zero_div]

private theorem ht_zero2 : StatementData.ht (0 : F) = 0 := by
  unfold StatementData.ht; rw [Height.logHeight₁_zero, zero_div]

private theorem ht_add_le3 (x y : F) : StatementData.ht (x + y) ≤ Real.log 2 + StatementData.ht x + StatementData.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold StatementData.ht
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private theorem ht_mul_le3 (x y : F) : StatementData.ht (x * y) ≤ StatementData.ht x + StatementData.ht y := by
  unfold StatementData.ht
  rw [← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

private theorem ht_inv3 (x : F) : StatementData.ht x⁻¹ = StatementData.ht x := by
  unfold StatementData.ht; rw [Height.logHeight₁_inv]

private theorem ht_div_le3 (x y : F) : StatementData.ht (x / y) ≤ StatementData.ht x + StatementData.ht y := by
  rw [div_eq_mul_inv]
  have h := ht_mul_le3 x y⁻¹
  rwa [ht_inv3] at h

private theorem log_two_le_one2 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem ht_nat_cast_le_of_le2 {n N : ℕ} (hn : n ≤ N) : StatementData.ht (n : F) ≤ N := by
  have h : StatementData.ht (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, ht_zero2, le_refl]
    | succ n ih =>
      push_cast
      have h := ht_add_le3 (n : F) 1
      rw [ht_one4] at h
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := log_two_le_one2
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

private theorem nested_coeff_height_sum_nonneg2 (H : (BinaryPolynomial F)[X]) : 0 ≤ nestedCoeffHeightSum H := by
  unfold nestedCoeffHeightSum multivariateCoeffHeightSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg5 _

private theorem ht_ratio_le_of_proportional {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k) (ha : a ≠ 0)
    {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ} (hB : ∀ k, StatementData.ht (c k) ≤ B k) {M : ℝ} (hM : 0 ≤ M)
    (hPairSum : ∀ k l, k ≠ l → B k + B l ≤ M) : StatementData.ht (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, ht_one4]; exact hM
  · exact (ht_div_le3 _ _).trans ((add_le_add (hB j) (hB i)).trans (hPairSum j i hij))

end EffectiveMixedShimuraModelForm

private theorem eval_smul_of_is_homogeneous9 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) : MvPolynomial.eval (fun k => a * c k) G = a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hDegreeSum := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hDegreeSum]
  ring

private theorem lift_self (H : (BinaryPolynomial F)[X]) : lift F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : BinaryPolynomial F →+* BinaryPolynomial F) = RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [lift, e, Polynomial.map_id]
theorem height_ratio_bound_or_affine_chart [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : ℕ}
    (hu : u ≤ N) (hWitness : v ≤ N) (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    StatementData.ht (P j / P i) ≤ 2 * nestedCoeffHeightSum (normalizedSpecialization G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, value2 (normalizedSpecialization G u v) 1 s t = 0 ∧
        StatementData.ht (P j / P i) ≤ 2 * nestedCoeffHeightSum (normalizedSpecialization G u v) + 3 * (N + 1) ^ 3 * (1 + StatementData.ht t) := by
  have hF : WeightedMonicForm 1 N (normalizedSpecialization G (u : F) (v : F)) := coord_dual_masked_pushforward hH hc
  have hMaskedNonneg : 0 ≤ nestedCoeffHeightSum (normalizedSpecialization G (u : F) (v : F)) := nested_coeff_height_sum_nonneg2 _
  have hu' : StatementData.ht (u : F) ≤ N := ht_nat_cast_le_of_le2 hu
  have hv' : StatementData.ht (v : F) ≤ N := ht_nat_cast_le_of_le2 hWitness
  have hAuxBound := log_two_le_one2
  have hNCastNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hMaskedValueEq : ∀ a b d : F, value2 (normalizedSpecialization G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ * MvPolynomial.eval ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := value_lift_masked_pushforward F G (u : F) (v : F) a b d
    simp only [lift_self, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have hPointEq : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  ·
    subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * nestedCoeffHeightSum (normalizedSpecialization G (u : F) (v : F)) + 3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine ht_ratio_le_of_proportional (c         := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [ht_zero2, ht_one4]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have hMaskedValueZero : value2 (normalizedSpecialization G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [hMaskedValueEq, hPointEq, hPG, mul_zero]
      have hzy : StatementData.ht (z / P 1) ≤ nestedCoeffHeightSum (normalizedSpecialization G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, ht_zero2]; positivity
        · rw [← inv_div, ht_inv3]
          exact ht_ratio_at_infinity_le hF hz hMaskedValueZero
      have h2 : StatementData.ht (z / P 1 + v) ≤ 1 + (nestedCoeffHeightSum (normalizedSpecialization G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := ht_add_le3 (z / P 1) (v : F)
        linarith
      refine ht_ratio_le_of_proportional (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (nestedCoeffHeightSum (normalizedSpecialization G (u : F) (v : F)) + (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [ht_one4]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l hkLeLam
        fin_cases k <;> fin_cases l <;> simp at hkLeLam ⊢ <;> nlinarith
  ·
    right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : value2 (normalizedSpecialization G (u : F) (v : F)) 1 s t = 0 := by
      rw [hMaskedValueEq]
      have h := eval_smul_of_is_homogeneous9 hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have hSTAux := ht_affine_root_le hF hst
    have hTAux := ht_nonneg5 t
    have hsn := ht_nonneg5 s
    have h0 : StatementData.ht (1 + u * s) ≤ 1 + N + StatementData.ht s := by
      have h1 := ht_add_le3 (1 : F) (u * s)
      have h2 := ht_mul_le3 (u : F) s
      rw [ht_one4] at h1
      linarith
    have h2 : StatementData.ht (t + v * s) ≤ 1 + N + StatementData.ht t + StatementData.ht s := by
      have h1 := ht_add_le3 t (v * s)
      have h2 := ht_mul_le3 (v : F) s
      linarith
    have hOneLeCube : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have hQuadraticLeCubic : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : StatementData.ht t ≤ (N + 1) ^ 3 * StatementData.ht t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * nestedCoeffHeightSum (normalizedSpecialization G (u : F) (v : F)) + 3 * (N + 1) ^ 3 * (1 + StatementData.ht t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + StatementData.ht t) := mul_nonneg (by positivity) (by linarith)
      linarith
    refine ht_ratio_le_of_proportional hPc hx hi
      (B := ![1 + N + StatementData.ht s, StatementData.ht s, 1 + N + StatementData.ht t + StatementData.ht s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l hkLeLam
      fin_cases k <;> fin_cases l <;> simp at hkLeLam ⊢ <;> nlinarith

end ArithmeticCore.ControlledApproximation.heights
