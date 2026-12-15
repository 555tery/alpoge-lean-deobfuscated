/- Reading edition
Combines height inequalities and finite-place logarithmic sums grouped by assigned indices
to establish a conditional arithmetic estimate with explicit constants.
-/

import P.NumberFields.A.ArchimedeanPlacementAndUnitAdjustment
import P.Arithmetic.L.LogProductFormulaAndPlaceHeights
import P.Vojta.F.FrobeniusRelationsAndHouseBounds
import P.NumberFields.N.NumberFieldHeightRecursion

noncomputable section
namespace ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates
open NumberField Module ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.HeightElimination (logHouse)
open StatementData (ht)

namespace residueToUnitAdjustment

variable {F : Type} [Field F] [NumberField F]

theorem one_le_fieldSizeParameter (F : Type) [Field F] [NumberField F] : 1 ≤ fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := log_root_discriminant_nonneg F
  unfold fieldConstant2
  nlinarith

theorem height_mul_le2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← Constants2.LatticeConvolution.HeightAndFrameNormProperties.finrank_mul_height_eq_logHeight, ← Constants2.LatticeConvolution.HeightAndFrameNormProperties.finrank_mul_height_eq_logHeight,
    ← Constants2.LatticeConvolution.HeightAndFrameNormProperties.finrank_mul_height_eq_logHeight, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd

theorem height_pow3 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← Constants2.LatticeConvolution.HeightAndFrameNormProperties.finrank_mul_height_eq_logHeight, ← Constants2.LatticeConvolution.HeightAndFrameNormProperties.finrank_mul_height_eq_logHeight] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

theorem height_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (height_mul_le2 x y⁻¹).trans_eq (by rw [(Constants2.LatticeConvolution.height_and_frame_norm_properties F).1 y])

theorem logHouse_mul_le (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := ((ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds F).2 x y).1

theorem logHouse_pow_le (x : 𝓞 F) (n : ℕ) : logHouse (x ^ n) ≤ n * logHouse x := by
  induction n with
  | zero =>
    have h := ((ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, ArithmeticCore.integerLogHeight]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [logHouse_mul_le (x ^ n) x]

theorem logHouse_sum_le4 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHouse (g i) ≤ B) :
    logHouse (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, ArithmeticCore.integerLogHeight, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (logHouse (g a)) (logHouse (∑ i ∈ s, g i)) ≤ B + s.card :=
        max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith

theorem finite_support_log_finitePlace {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]

theorem four_factor_le_of_common_bound {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s)
    (he : 0 ≤ e)
    (hOneLeE4 : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 hOneLeE4 he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith

theorem finite_place_pos (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))

omit [NumberField F] in
theorem infinite_place_pos (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))

theorem finite_log_sum_le_of_fiber_bounds {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F}
    (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (hDivEq2 : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S,
        -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (finite_support_log_finitePlace hU).toFinset ∪
      (finite_support_log_finitePlace hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (finite_support_log_finitePlace (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have hSupport13 : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have hBetaSupport : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (finite_support_log_finitePlace (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ hBetaSupport,
    finsum_eq_sum_of_support_subset _ hSupport13]
  have hLogUBound : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := hDivEq2 w
    have hU' := finite_place_pos w hU
    have hn' := finite_place_pos w (hn (b w))
    have hβ' := finite_place_pos w (hβ (b w))
    have hPlaceEq := finite_place_pos w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow,
      Real.log_mul hβ'.ne' hPlaceEq.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by
            rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw =>
          (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => hLogUBound w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr

theorem explicit_coefficient_inequalities {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hE : 1 ≤ E)
    (hELeJ : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J +
        ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have hJNonneg : 0 ≤ J := by linarith
  have hENonneg : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have hOneLeATwo : (1 : ℝ) ≤ A + 2 := by linarith
  have hKLeSum : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have hOneLeCSucc : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := four_factor_le_of_common_bound hA hA' hp hps hk hKLeSum hc hcc
  have hApBound := four_factor_le_of_common_bound hA hA' hp hps zero_le_one h1s zero_le_one hOneLeCSucc
  have hPcBound := four_factor_le_of_common_bound zero_le_one hOneLeATwo hp hps zero_le_one h1s hc hcc
  have hPPBound := four_factor_le_of_common_bound zero_le_one hOneLeATwo hp hps hp hps zero_le_one hOneLeCSucc
  have hPPCBound := four_factor_le_of_common_bound zero_le_one hOneLeATwo hp hps hp hps hc hcc
  have hPBound := four_factor_le_of_common_bound zero_le_one hOneLeATwo hp hps zero_le_one h1s zero_le_one hOneLeCSucc
  have hUnitBound := four_factor_le_of_common_bound zero_le_one hOneLeATwo zero_le_one h1s zero_le_one h1s zero_le_one hOneLeCSucc
  have hKCBound := four_factor_le_of_common_bound zero_le_one hOneLeATwo hk hKLeSum zero_le_one h1s hc hcc
  rw [← hK] at m1 hApBound hPcBound hPPBound hPPCBound hPBound hUnitBound hKCBound
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have hPPLeJ : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have hScaledELeJ : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have hTwoALeE : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have hM1MulJ := mul_le_mul_of_nonneg_right m1 hJNonneg
  have hRhoMulJ := mul_le_mul_of_nonneg_right hApBound hJNonneg
  have hBound2MulJ := mul_le_mul_of_nonneg_right hPcBound hJNonneg
  have hMulMulJ := mul_le_mul_of_nonneg_right hPPBound hJNonneg
  have hStepMulJ := mul_le_mul_of_nonneg_right hPPCBound hJNonneg
  have hKeyMulJ := mul_le_mul_of_nonneg_right hPBound hJNonneg
  have hMemPowMulJ := mul_le_mul_of_nonneg_right hUnitBound hJNonneg
  have hSecondMulJ := mul_le_mul_of_nonneg_right hKCBound hJNonneg
  have f2 := mul_le_mul_of_nonneg_right hApBound hENonneg
  have hKeyMulE := mul_le_mul_of_nonneg_right hPBound hENonneg
  have hMemPowMulE := mul_le_mul_of_nonneg_right hUnitBound hENonneg
  have g2 : A * 1 * 1 * 1 ≤ K := four_factor_le_of_common_bound hA hA' zero_le_one h1s zero_le_one h1s zero_le_one hOneLeCSucc
  have hG2MulE := mul_le_mul_of_nonneg_right g2 hENonneg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end residueToUnitAdjustment

open residueToUnitAdjustment in
theorem residue_to_unit_adjustment : residueToUnitAdjustment := by
  classical
  intro hden hdom hAssump ζ φ _ _ A C F _ _ J z β a b hJBound hz hβ hzb hza
  have hOneLeBound := one_le_fieldSizeParameter F
  have hJ1 : 1 ≤ J := hOneLeBound.trans hJBound
  have hJNonneg : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have hCLeMax : C ≤ max C 0 := le_max_left _ _
  have hDegPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hZHeightBound : ∀ f i, ht (z f i) ≤ max C 0 * J :=
      fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right hCLeMax hJNonneg)
  have hBetaHeightBound : ∀ f, ht (β f) ≤ max C 0 * J :=
      fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right hCLeMax hJNonneg)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have hSumHeightLe : ∀ f, ∑ i, ht (z f i) + 2 * fieldConstant2 F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hZHeightBound f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w hNormEq hLogHouseBound5 hDenUniform using fun f => hden F ζ (z f) ν (hSumHeightLe f)
  have hNNeZero : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (hNormEq f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, hyEq⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have hSumEqTheta : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 :=
      fun f => div_ne_zero (pow_ne_zero _ (hNNeZero f true)) (hβ f).1
  have hThetaNeZero : Θ ≠ 0 := by
    intro h0
    have h := hyEq v₀ (a v₀)
    rw [hSumEqTheta, h0, map_zero] at h
    exact (infinite_place_pos v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, hUNeZero, hMBound, hMProperty, hlist, hScaleEq, hListSpec⟩ :=
    hAssump F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have hUCastNeZero : (U : F) ≠ 0 := fun h => hUNeZero (by exact_mod_cast h)
  obtain ⟨heightBudget, hBudgetEq⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have hInvHeightSum : ∑ f, ht ((β f)⁻¹) + 2 * fieldConstant2 F ≤ heightBudget := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((Constants2.LatticeConvolution.height_and_frame_norm_properties F).1 (β f)).trans_le (hBetaHeightBound f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hBudgetEq]; nlinarith
  obtain ⟨D, q, hDenomSpec, -, -⟩ := hden F φ (fun f => (β f)⁻¹) heightBudget hInvHeightSum
  have hD0 : (D true : F) ≠ 0 := fun h => (hDenomSpec true).1 (by exact_mod_cast h)
  have hNumEq : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((hDenomSpec true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have hBudgetNonneg : 0 ≤ (Fintype.card φ + 2 : ℝ) * fieldConstant2 F + A * ν + heightBudget := by
    have : 0 ≤ heightBudget := by rw [hBudgetEq]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ fieldConstant2 F := by linarith
    positivity
  have hLogHouseLe : logHouse (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * fieldConstant2 F + A * ν + heightBudget) + Fintype.card φ := by
    have h := logHouse_sum_le4 Finset.univ (fun f => y f * n f true ^ A * q true f) hBudgetNonneg fun f _ => by
      have h1 := logHouse_mul_le (y f * n f true ^ A) (q true f)
      have h2 := logHouse_mul_le (y f) (n f true ^ A)
      have h3 := logHouse_pow_le (n f true) A
      have h4 : (A : ℝ) * logHouse (n f true) ≤ A * ν :=
          mul_le_mul_of_nonneg_left (hNormEq f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((hDenomSpec true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have hHtTheta : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * fieldConstant2 F + A * ν + heightBudget + Fintype.card φ) +
      heightBudget := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [hNumEq]; field_simp
    rw [hq]
    have h1 := height_div_le ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := ArithmeticCore.V.QuotientAndDeterminantSizeBounds.height_le_log_house (∑ f, y f * n f true ^ A * q true f)
    have h3 := ArithmeticCore.V.QuotientAndDeterminantSizeBounds.height_le_log_house (D true)
    linarith [(hDenomSpec true).2.1]
  have hQuotHeight : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := height_div_le ((n f false : F) ^ A) (β f * Θ)
    have h2 := height_mul_le2 (β f) Θ
    rw [height_pow3] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((ArithmeticCore.V.QuotientAndDeterminantSizeBounds.height_le_log_house _).trans (hNormEq f false).2.1) (Nat.cast_nonneg A)
    linarith [hBetaHeightBound f]
  have hQuotSumHeight : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * fieldConstant2 F ≤
      Fintype.card φ * (A * ν + max C 0 * J +
          (((Fintype.card φ + 2 : ℝ) * fieldConstant2 F + A * ν + heightBudget +
        Fintype.card φ) + heightBudget)) + (Fintype.card φ + 5) * fieldConstant2 F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤
          A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * fieldConstant2 F +
        A * ν + heightBudget + Fintype.card φ) + heightBudget) by linarith [hQuotHeight f, hHtTheta])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, hThree, hKLower, hTermAux⟩ := explicit_coefficient_inequalities (Nat.cast_nonneg A)
      (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 hOneLeBound hJBound
  have hHundredLe : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (unitAdjustmentConstant ζ φ A C : ℝ) := by
    unfold unitAdjustmentConstant
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have hNMulJ := mul_le_mul_of_nonneg_right hHundredLe hJNonneg
  have hNMulField := mul_le_mul_of_nonneg_right hHundredLe (by linarith : (0 : ℝ) ≤ fieldConstant2 F)
  have hLogHouseList : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), logHouse x ≤ unitAdjustmentConstant ζ φ A C * J :=
      fun x hx => by
    have h := hlist x hx
    rw [hν, hBudgetEq] at hQuotSumHeight
    linarith
  have hLogHouseU := hLogHouseList U List.mem_cons_self
  have hLogHouseMu := hLogHouseList μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hLogHouseG : ∀ f, logHouse (g f) ≤ unitAdjustmentConstant ζ φ A C * J := fun f => hLogHouseList (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) :=
      fun v => by
    have h := hyEq v (a v)
    rw [hSumEqTheta] at h
    have hPosN := infinite_place_pos v (hNNeZero (a v) true)
    have hPosBeta := infinite_place_pos v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) hPosBeta.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (hLogHouseBound5 (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have hMultSum : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hLogSumBound3 : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F,
      v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMultSum] at h
    linarith
  have hEstimate := finite_log_sum_le_of_fiber_bounds A (finrank ℚ F * (2 * fieldConstant2 F)) b hUCastNeZero hThetaNeZero (fun f => hNNeZero f false)
    (fun f => (hβ f).1) (fun w => hListSpec w (b w))
    (fun f S hS => hDenUniform f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have hProdU := Constants2.LatticeConvolution.log_product_formula2 F (U : F) hUCastNeZero
  have hProdTheta := Constants2.LatticeConvolution.log_product_formula2 F Θ hThetaNeZero
  have hNormLogEq : ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((ArithmeticCore.V.QuotientAndDeterminantSizeBounds.period_height_bounds F).2 U U).2.2.2.2.2.2.2.1 hUNeZero
  have hLocalLogLe : ArithmeticCore.V.negLogPlaceSum β a b ≤ ArithmeticCore.integerLogHeight
      (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * fieldConstant2 F := by
    unfold ArithmeticCore.V.negLogPlaceSum
    linarith
  have hLocalLogDivLe : ArithmeticCore.V.negLogPlaceSum β a b / finrank ℚ F ≤
      ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * fieldConstant2 F := by
    rw [div_le_iff₀ hDegPos]
    have e : ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ hDegPos.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * fieldConstant2 F, fun f s => hNormEq f s,
    fun f => ⟨hy f, hLogHouseG f⟩, ?_, ?_, hUNeZero, hLogHouseU, hMBound, ?_, hLogHouseMu, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact hThetaNeZero
  · rw [← hΘ, hScaleEq]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f,
        (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, hThetaNeZero]
    rw [← h]; ring
  · unfold ArithmeticCore.NumberFields.logNorm2
    linarith

end ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates
