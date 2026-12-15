/- Reading edition
Relates local absolute values to exponent signs, establishes numerical estimates for a
height iteration and combines them with discriminant and radical bounds.
-/

import P.Arithmetic.P.PairedTorsionStageConstruction
import P.Arithmetic.L.LocalExponentAndKernelBounds
import P.Arithmetic.R.RelativeHeightInequalityAndDescent
import P.Arithmetic.G.GaussianEliminationAndJacobianBounds
import P.Arithmetic.R.RectangleCodesAndGrowthBounds
import P.Arithmetic.N.NonsingularColumnsAndUnindexedBetaSums
import P.Arithmetic.T.TorsionScaleAdmissibilityAndNonvanishing
import P.Arithmetic.H.HeightsOfPairedTorsionCoordinates
import P.Arithmetic.L.LocalChartBoundsAndIndexedBetaSums
import P.Arithmetic.D.DiagonalAndFiniteScaleLogBounds
import P.Arithmetic.S.SectionMassThresholdAndDefectEstimates
import P.Arithmetic.W.WittSubstitutionFiltrationLemmas

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.FixedDegree2.StageChainConstructionAssembly.KernelLocalData
open StatementData (ht)

private theorem infinite_place_bounds_of_sign {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {integerShift : InfinitePlace F → RectangleRepresentation ι}
    {κ₁ : FinitePlace F → RectangleRepresentation ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : RectangleScalingConditions K D W x J u integerShift κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (integerShift v).e l → v (x l) ≤ 1) ∧ ((integerShift v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact abs_bounds_of_exponent_sign v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem finite_place_bounds_of_sign {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {integerShift : InfinitePlace F → RectangleRepresentation ι}
    {κ₁ : FinitePlace F → RectangleRepresentation ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : RectangleScalingConditions K D W x J u integerShift κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact abs_bounds_of_exponent_sign w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact abs_bounds_of_exponent_sign w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem log_height_eq_degree_mul_height {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem local_sign_height_estimate : CoordinatePowerLocalLogLowerBound := by
  intro F ι φ _ _ _ _ K D W x J u integerShift κ₁ S sh a b l₁ e t hx hK ha hb
  have key := negative_log_sum_eq_mul_logHeight (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using infinite_place_bounds_of_sign hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using finite_place_bounds_of_sign hx hK w l₁)
  rw [key, log_height_eq_degree_mul_height]
  exact le_of_eq (by ring)

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

theorem combine_component : StageChainConstructionAssembly :=
  assemble_stage_construction tangent_cramer_bound_holds finite_place_rectangle_condition injective_form_evaluation_holds finite_rectangle_order_encoding field_constant_bound_from_growth
    (assemble_torsion_with_growth small_tangent_of_zero_codimension exists_coordinate_height_lower_bound local_derivative_bounds nonsingular_column_choices_exist
        torsion_cut_parameter_bound torsion_scale_admissibility
      torsion_nonvanishing_condition torsion_coordinate_height_bound torsion_chart_equations_vanish infinite_place_chart_bound_from_growth finite_place_chart_bound2
      (fun _ => indexed_beta_log_sum_lower_bound) (fun _ => diagonal_log_sum_lower_bound) section_mass_inequality_from_growth finite_scale_log_sum_bound unindexed_beta_log_sum_lower_bound
          local_sign_height_estimate)

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm ArithmeticCore.One
open StatementData (ht)

namespace HeightIterationStep

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height2 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤
    parameterHeight c := by
  unfold parameterHeight
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg (c i)]

theorem polynomial_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem size_mono28 {σ : Type} {r : ℕ} {𝓛 : RationalPolynomialData σ r} {g g' : ℕ} (h : g ≤ g') (hL : 𝓛.Size2 g) :
    𝓛.Size2 g' :=
  ⟨hL.1.trans h, fun i => polynomial_bound_mono h (hL.2.1 i), fun i => polynomial_bound_mono h (hL.2.2 i)⟩

theorem relation_of_zero_coordinate2 {F : Type} [Field F] [NumberField F] {s : ℕ} (t : Fin s → F) (i : Fin s)
    (hScalarCondition : t i = 0)
    {g : ℕ} (hg : 1 ≤ g) {h : ℝ} (hh : 0 ≤ h) : HasBoundedRelation g h t := by
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact hg, fun α => ?_, by simpa using hScalarCondition⟩
  classical
  rw [coeff_X]
  split_ifs
  · simpa [ht, Height.logHeight₁_one] using hh
  · simpa [ht, Height.logHeight₁_zero] using hh

theorem tangent_height_le_of_single_row {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F)
    {G X : ℝ} (hX : 0 ≤ X)
    (hG : HasHeightGap x V G) (hfin : ∀ w, HasPadicCorrection w x (V 0))
    (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1 := by
  obtain ⟨S, o, o', -, hsum, hC⟩ := hG
  set N : ℕ := ⌈Real.exp X⌉₊ with hNSpec
  have hOneLeExp : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hLeCeil3 : Real.exp X ≤ N := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N := hOneLeExp.trans hLeCeil3
  have hNormLt : (N : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have hFinite : ∀ w ∈ S, o w ≤ 0 := by
    intro w _
    have := (hC 1 (by simp)).1 w (fun a => by rw [Fin.eq_zero a, Matrix.one_mul]; exact hfin w)
    simpa using this
  have hNF : (N : F) ≠ 0 := by exact_mod_cast
                                 (show N ≠ 0 by exact_mod_cast (show (0 : ℝ) < N by linarith).ne')
  have hArchBound : ∀ w : InfinitePlace F, o' w ≤ Real.log N := by
    intro w
    have hDetAux4 : (Matrix.of fun _ _ => (N : F)⁻¹ : Matrix (Fin 1) (Fin 1) F).det = (N : F)⁻¹ := by
      rw [Matrix.det_unique]; rfl
    have key := (hC (Matrix.of fun _ _ => (N : F)⁻¹) (by rw [hDetAux4]; exact inv_ne_zero hNF)).2 w
        (fun a l => by
      rw [Fin.eq_zero a, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, mul_div_assoc,
          map_mul, map_inv₀,
        InfinitePlace.map_natCast]
      calc (N : ℝ)⁻¹ * w (V 0 l / x l) ≤ (N : ℝ)⁻¹ * Real.exp X := by gcongr; exact hinf w l
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith))
    rwa [hDetAux4, map_inv₀, InfinitePlace.map_natCast, Real.log_inv, neg_neg] at key
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum' : (finrank ℚ F : ℝ) * G ≤ finrank ℚ F * Real.log N := by
    calc (finrank ℚ F : ℝ) * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w := hsum
      _ ≤ 0 + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log N := by
          gcongr with w
          · exact Finset.sum_nonpos hFinite
          · exact hArchBound w
      _ = finrank ℚ F * Real.log N := by
          rw [zero_add, ← Finset.sum_mul]; congr 1; exact_mod_cast InfinitePlace.sum_mult_eq
  have hGN : G ≤ Real.log N := le_of_mul_le_mul_left hsum' hpos
  have hlog : Real.log N ≤ X + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

theorem factorial_bound_lower_estimates (d : ℕ) : 4 * (d ^ 2 + 1) ≤ factorialBound d ∧ d + 1 ≤ factorialBound d := by
  have h1 : (d + 3) ^ 6 ≤ factorialBound d := Nat.pow_le_pow_left (Nat.self_le_factorial _) 6
  constructor
  · calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 2 * (d + 3) ^ 4 := by
          have : 4 ≤ (d + 3) ^ 4 := le_trans (by norm_num)
              (Nat.pow_le_pow_left (show 3 ≤ d + 3 by omega) 4)
          have hd : d ^ 2 + 1 ≤ (d + 3) ^ 2 := by ring_nf; omega
          calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 4 * (d + 3) ^ 2 := Nat.mul_le_mul this hd
            _ = _ := by ring
      _ = (d + 3) ^ 6 := by ring
      _ ≤ _ := h1
  · calc d + 1 ≤ (d + 3) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := h1

theorem factorial_bound_le_double_exp (d L : ℕ) : factorialBound d ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) := by
  have hx : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have h1 : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) := by
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hx.le _
      _ = _ := by rw [← pow_mul]
  have h2 : 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (L + 4 * (d + 3)) := by
    have hAuxBound : 8 ≤ 2 ^ (2 * (d + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hx.le hx.le
    calc 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (2 * (d + 3)) * 2 ^ (2 * (d + 3)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = 2 ^ (4 * (d + 3)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc factorialBound d = (d + 3).factorial ^ 6 := rfl
    _ ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

theorem twice_double_exp_add_one_le (d L : ℕ) : 2 * 2 ^ 2 ^ (L + 4 * (d + 3)) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  set A := 2 ^ (L + 4 * (d + 3)) with hA
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : A + 2 ≤ 2 ^ (L + 8 * (d + 3)) := by
    calc A + 2 ≤ 2 * A := by omega
      _ = 2 ^ (L + 4 * (d + 3) + 1) := by rw [hA, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * 2 ^ A + 1 ≤ 2 ^ (A + 2) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hle

theorem iteration_bound_mono_size (K k L : ℕ) {s s' : ℕ} (h : s ≤ s') : mainScaleExponent K k L s ≤
    mainScaleExponent K k L s' := by
  unfold mainScaleExponent
  gcongr

theorem linear_le_iteration_bound_cube (K k L s : ℕ) : k * (K + 1) ≤ mainScaleExponent (K ^ 3) k L s := by
  unfold mainScaleExponent
  have h1 : K + 1 ≤ (K ^ 3 + 1) ^ 7 := by
    calc K + 1 ≤ K ^ 3 + 1 := by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · exact Nat.add_le_add_right (Nat.le_self_pow (by norm_num) K) 1
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc k * (K + 1) ≤ 1 * k * (K ^ 3 + 1) ^ 7 * 1 * 1 := by rw [one_mul, mul_one, mul_one]; gcongr
    _ ≤ _ := by gcongr <;> omega

theorem twice_le_cube {S : ℕ} (hS : 4 ≤ S) : 2 * S ≤ S ^ 3 := by
  have : 2 ≤ S * S := by nlinarith
  calc 2 * S ≤ S * S * S := Nat.mul_le_mul_right S this
    _ = S ^ 3 := by ring

theorem sum_le_cube_mul_height2 {ι : Type} [Fintype ι] (h : ι → ℝ) {S d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hSFour : 4 * (d ^ 2 + 1) ≤ S)
    (hcard : Fintype.card ι ≤ 2 * S) (hl : ∀ l, h l ≤ S * d ^ 2 * (H + 1) + S) : ∑ l, h l ≤
        ((S ^ 3 : ℕ) : ℝ) * H := by
  have hS : (4 : ℝ) * ((d : ℝ) ^ 2 + 1) ≤ S := by exact_mod_cast hSFour
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have hHNonneg : 0 ≤ H := by linarith
  have h1 : (S : ℝ) * d ^ 2 ≤ S * d ^ 2 * H := le_mul_of_one_le_right (by positivity) hH
  have h2 : (S : ℝ) ≤ S * H := le_mul_of_one_le_right hS0 hH
  have hT : (S : ℝ) * d ^ 2 * (H + 1) + S ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by linarith
  have hT0 : (0 : ℝ) ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by positivity
  calc ∑ l, h l ≤ ∑ _l : ι, ((S : ℝ) * d ^ 2 * (H + 1) + S) := Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card ι : ℝ) * ((S : ℝ) * d ^ 2 * (H + 1) + S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * S) * (2 * S * ((d : ℝ) ^ 2 + 1) * H) :=
        mul_le_mul hc hT (by positivity) (by positivity)
    _ = (S : ℝ) * S * (4 * ((d : ℝ) ^ 2 + 1)) * H := by ring
    _ ≤ (S : ℝ) * S * S * H := by gcongr
    _ = _ := by push_cast; ring

theorem contradiction_of_height_gap {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E)
    (hg : ((1 : ℕ) : ℝ) * E - S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M)
    (hH : (M : ℝ) + 1 ≤ H) : False := by
  have hM' : (2 * ((n : ℝ) + 2)) * ((S : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hg
  have hHalf2 : H / (n + 2) = 2 * (H / (2 * (n + 2))) := by field_simp
  have hle : H / (2 * (n + 2)) ≤ S + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

end HeightIterationStep

open HeightIterationStep in
theorem height_estimate_of_lifting_data : HeightIterationStep := by
  intro hSL hFoundation hTB hA4 hSBasic hCAux4 hTranslate2 hSAux3 k F _ _ _ _ _ d n L x₀ 𝓛 c hd hx0 hx1 hsize hCoeffCondition2 hs hL
      hErrorBound3 M g hEventually17
  have hM : M = mainScaleExponent (factorialBound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d := rfl
  have hg : g = importedProjectiveLevelBound d 3 (2 ^ 2 ^ (L + 8 * (d + 3))) := rfl
  clear_value M g
  obtain ⟨hSFour, hSd⟩ := factorial_bound_lower_estimates d
  have hg1 : 1 ≤ g := hg ▸
    Nat.one_le_two_pow.trans (((hFoundation d).2.2 (baseGrowth d) (hFoundation d).1).1 0 (9 ^ 3) _ _
        (Nat.zero_le _) le_rfl)
  have hLower : 1 ≤ parameterHeight c := one_le_height2 c
  by_cases hz : ∃ i, lmulCharpolyCoeffs k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact relation_of_zero_coordinate2 (lmulCharpolyCoeffs k d x₀ ∘ 𝓛.e) i hi hg1
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  push Not at hz
  have hFourthLe : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hLarge2 : 2 ^ 2 ^ (L + 4 * (d + 3)) ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨v, hWitness⟩ := hTB k d 𝓛 c (lmulCharpolyCoeffs k d x₀) hCoeffCondition2
  obtain ⟨N, ξ, hN, hξ, hAux5⟩ := hTranslate2 d
  have hSumBound2 := factorial_bound_le_double_exp d L
  generalize factorialBound d = S at *
  rcases hA4 d k d (2 ^ 2 ^ (L + 8 * (d + 3))) N 𝓛 c (lmulCharpolyCoeffs k d x₀) v ξ le_rfl
    (size_mono28 (hFourthLe.trans hLarge2) hsize) hCoeffCondition2 hWitness
    (fun i => polynomial_bound_mono (hSumBound2.trans hLarge2) (hξ i)) with hrel | hLocal9
  · rw [hg]; exact hrel
  exfalso
  obtain ⟨r, extendedSystem, c', x, V, A, f, hr, hsr, -, hsize', hc', hApprox, -, hf, hP⟩ :=
    hSBasic k d (2 ^ 2 ^ (L + 4 * (d + 3))) S N 𝓛 c (lmulCharpolyCoeffs k d x₀) v ξ (by omega) hSumBound2
      (size_mono28 hFourthLe hsize) hCoeffCondition2 hWitness hξ hz
  have hs2 : 𝓛.s ≤ d := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hMSq : mainScaleExponent (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ M :=
      hM ▸ iteration_bound_mono_size _ _ _ hs2
  have hGeomLe : ((2 ^ 2 ^ mainScaleExponent (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s : ℕ) : ℝ) *
      (parameterHeight c' + logDegreeDiscScale (2 ^ mainScaleExponent (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s) k) ≤
          ht x₀ := by
    rw [hc']
    refine le_trans ?_ hEventually17
    have h1 := ((hSL k).2 (2 ^ mainScaleExponent (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s)).1
    have hPowBound8 : 2 ^ 2 ^ mainScaleExponent (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ 2 ^ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hMSq)
    have hFourK := ((hSL k).2 _).2.2 _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hMSq)
    exact mul_le_mul (by exact_mod_cast hPowBound8) (by linarith) (by linarith) (Nat.cast_nonneg _)
  have hIndexJ : (M : ℝ) + 1 ≤ ht x₀ := by
    have hPowBound18 := ((hSL k).2 (2 ^ M)).1
    have hMaxLtN : M + 1 ≤ 2 ^ 2 ^ M :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
    have hc1 : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by exact_mod_cast hMaxLtN
    push_cast at hc1
    have : ((2 ^ 2 ^ M : ℕ) : ℝ) * 1 ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) *
        (parameterHeight c + logDegreeDiscScale (2 ^ M) k) := by
      gcongr; linarith
    push_cast at this hEventually17
    linarith
  have hSizeAux10 : 𝓛.s + r ≤ 2 * S := by omega
  have hSizeLeCube : 𝓛.s + r ≤ S ^ 3 := hSizeAux10.trans (twice_le_cube (by omega))
  have hsum : ∑ l, ht (x l) ≤ ((S ^ 3 : ℕ) : ℝ) * ht x₀ := by
    refine sum_le_cube_mul_height2 _ (by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith) hSFour
        (by simpa using hSizeAux10) fun l => ?_
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    exact (hCAux4 k F d x₀ hd).2 _ P hPb
  have hkBound6 : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  obtain ⟨u, hu0, huSystem, huBound3⟩ := hSAux3 k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r extendedSystem c' x V A
    (ht x₀) (by omega) hkBound6 hs hr hSizeLeCube (size_mono28 (twice_double_exp_add_one_le d L) hsize') hApprox hGeomLe hsum
  set v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l with hv₁
  have hli : LinearIndependent k v₁.row := by
    rw [linearIndependent_unique_iff]
    obtain ⟨j₀, hjZero⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    intro h0
    have h1 := congrFun h0 (𝓛.e j₀)
    simp [v₁, Matrix.row, hWitness.1] at h1
    exact hjZero h1
  have hvOne : IsHeightRelation ξ (lmulCharpolyCoeffs k d x₀) v₁ := by
    intro c₀
    obtain ⟨γ, hγ, hGammaProp⟩ := hLocal9 (fun j => c₀ 0 * u j)
    refine ⟨γ, fun l => ⟨(hγ l).1, ?_⟩, hGammaProp⟩
    rw [(hγ l).2, Fin.sum_univ_one]
    simp only [v₁, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have hAction4 : ∀ i, Matrix.vecMul u V (f i) = ∑ l,
      aeval (lmulCharpolyCoeffs k d x₀) (pderiv l (ξ i)) * v₁ 0 l := by
    intro i
    simp only [Matrix.vecMul, dotProduct, (hf i).2, v₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : 0 ≤ ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) := by
    have := (M.cast_nonneg : (0 : ℝ) ≤ M)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hMatrixAux5 := tangent_height_le_of_single_row _ _ hX (hAux5 k F x₀ 1 v₁ hd hx0 hx1 hli hvOne) (fun w => by
    obtain ⟨c₀, hc₀, hl⟩ := huSystem w
    refine ⟨c₀, hc₀, fun i => ?_⟩
    have h := hl (f i)
    rw [(hf i).1, hAction4 i] at h
    exact h) (fun w i => by
    have h := huBound3 w (f i)
    rw [(hf i).1, hAction4 i] at h
    exact h)
  have hkM : 2 * (n + 2) * (S + 1) ≤ M := hM ▸ linear_le_iteration_bound_cube S (2 * (n + 2)) _ d
  exact contradiction_of_height_gap hErrorBound3 hMatrixAux5 hkM hIndexJ

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

theorem iterate_growth_bound : ProjectiveDominationFromGrowth := by
  intro additionLawsExistIff d b
  have h := ((additionLawsExistIff d).2.2 (baseGrowth d) (additionLawsExistIff d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end ArithmeticCore.FixedDegree2

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

theorem iterate_mono : ProjectiveMonotonicityFromGrowth := by
  intro additionLawsExistIff d b b' h
  exact ((additionLawsExistIff d).1.1.iterate (9 ^ 3)) h

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht logarithmicRadical2)

private theorem log_abs_discriminant_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem radical_discriminant_estimate : ExcessOfHeightInequalityFailure := by
  intro F _ _ n x₀ Y hYNonneg hWitness
  have hS : 0 ≤ logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (logarithmic_radical_nonneg x₀) (div_nonneg (log_abs_discriminant_nonneg F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold symmetricTowerExcess logRootDiscriminant
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end ArithmeticCore.FixedDegree2

end
