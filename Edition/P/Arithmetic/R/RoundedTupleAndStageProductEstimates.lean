/- Reading edition
Combines scale inequalities, weight estimates for copied products and bounds on truncated
weighted sums to establish the stage product estimate and construct balanced parameter
tuples.
-/

import P.Arithmetic.C.CoordinateVanishingEstimateStatements
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable [Size2]

namespace HeightEstimates4

theorem integer_log_height_zero3 : integerLogHeight 0 = 0 := by simp [integerLogHeight]

theorem integer_log_height_nat_cast_le (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    integerLogHeight (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have hLogProductNonneg : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : integerLogHeight (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem size_and_grid_log_bounds2 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : ScaleBounds3 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ Size2.sz k ∧ 2 / (Size2.sz k : ℝ) ≤ hEvalAux7 k / k ∧ hEvalAux7 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((hRename2 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
        hEvalAux7 k / k * Size2.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeKCube : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : hEvalAux7 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold hEvalAux7; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have hCubeLeSize : 24 * (k:ℝ) ^ 3 ≤ Size2.sz k := by
    exact_mod_cast (show 24 * k ^ 3 ≤ Size2.sz k by have := Size2.hundred_le_lam k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem le_sub_inv_mul_of_gap {a τ t e R J : ℝ} (hIndexJ : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hIndexJ
  linarith

theorem le_sub_inv_mul_of_eq_one2 {a t R J : ℝ} (ht : t = 1) (hIndexJ : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hIndexJ
  nlinarith

theorem two_mul_le_sub_inv_mul_of_eq_one {a t R J : ℝ} (ht : t = 1) (hIndexJ : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hIndexJ
  nlinarith

theorem shiftedCentralBlock {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hIndexJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem ad_period_on_grade_two {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q')
    (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hIndexJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hPos2 : 0 < R := by linarith
  have hJNonneg : 0 ≤ J := by nlinarith
  have hQPrimePos : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hQPrimePos hPos2]; nlinarith
  have hQMulDivLe : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJNonneg
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJNonneg (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have hQMulRLeJ : Q * R ≤ J := by nlinarith
  nlinarith

end HeightEstimates4

end ArithmeticCore.ConstantTuple2.CoordinateVanishing

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable [Size2]

section arith

theorem two_le_sz (k : ℕ) : 2 ≤ Size2.sz k := by have := Size2.hundred_le_lam k; omega

theorem thirty_six_mul_cube_le_sz (k : ℕ) : 36 * k ^ 3 ≤ Size2.sz k := by have := Size2.hundred_le_lam k; omega

private theorem sz_cast_pos (k : ℕ) : (0 : ℝ) < Size2.sz k := by
  have := two_le_sz k
  exact_mod_cast (show 0 < Size2.sz k by omega)

theorem three_mul_div_sz_le_inverse_twelve_square {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / Size2.sz k ≤ hEvalAux7 k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ Size2.sz k := by exact_mod_cast thirty_six_mul_cube_le_sz k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hPos2 := sz_cast_pos k
  have hTwelveKSqPos : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [hEvalAux7, div_le_div_iff₀ hPos2 hTwelveKSqPos]
  nlinarith

theorem complex_equality_pos {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < errorThreshold2 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < quadraticFactor k := by unfold quadraticFactor; positivity
  have he : 0 < hEvalAux7 k := by unfold hEvalAux7; positivity
  have hc : 0 < growthScale k s 1 := by
    unfold growthScale
    rw [if_neg one_ne_zero]
    positivity
  unfold errorThreshold2
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem rounded_weight_le_one (x : RuleParameters2 ι φ s k) (l : ι) : (coordinateWeight5 x l : ℝ) ≤ 1 := by
  have h2 := two_le_sz k
  have hx : (x.1 l : ℕ) < Size2.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ Size2.sz k := max_le h2 hx.le
  simp only [coordinateWeight5, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (sz_cast_pos k)]
  exact_mod_cast hle

private theorem base_weight_le_one4 (x : RuleParameters2 ι φ s k) (l : AuxiliaryBounds ι κ φ s) : (baseWeight3 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact rounded_weight_le_one x l
  · simp [baseWeight3]
  · simp [baseWeight3]
  · exact rounded_weight_le_one x l
  · simp [baseWeight3]

theorem stage_weight_inl (x : RuleParameters2 ι φ s k) (i : Fin s) (l : ι) : (stageWeight3 κ x i (.inl l) : ℝ) = coordinateWeight5 x l := by
  have hT : (Sum.inl l : AuxiliaryBounds ι κ φ s) ∈ stageSlots2 κ i := by simp [stageSlots2]
  simp only [stageWeight3, hT, ↓reduceIte]
  rfl

theorem stage_weight_le_indicator_weight3 (x : RuleParameters2 ι φ s k) (i : Fin s) (l : AuxiliaryBounds ι κ φ s) :
    (stageWeight3 κ x i l : ℝ) ≤ indicatorWeight2 (stageSlots2 κ i) l := by
  by_cases h : l ∈ stageSlots2 κ i
  · simp only [stageWeight3, indicatorWeight2, h, ↓reduceIte]
    exact base_weight_le_one4 x l
  · simp [stageWeight3, indicatorWeight2, h]

theorem index_weight_add_const {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : WittMultiIndex dep) :
    indexWeight p (fun l => τ l + c) b = indexWeight p τ b + c * indexWeight p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    rw [multiIndexWeight_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]; ring
  | single v e =>
    simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem include_witt_coord_injective3 : Function.Injective (includeWittCoord (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : CoordIndex (coordinateDepth ι κ φ n s) => u.1) h
  simp only [includeWittCoord, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem index_weight_map_domain_include_witt_coord3 (ω : AuxiliaryBounds ι κ φ s → ℝ) (b : WittMultiIndex (fun _ : ι => n)) :
    indexWeight p ω (Finsupp.mapDomain (includeWittCoord (κ := κ) (φ := φ) (s := s) n) b) =
            indexWeight p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [Finsupp.mapDomain_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [indexWeight, Finsupp.weight_single]
    rfl

theorem copy_index_mem_weight_at_most3 {ω : AuxiliaryBounds ι κ φ s → ℝ} {γ : ℝ} {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)}
    (h : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun l => ω (.inl l)) γ) :
    copyIndex (κ := κ) (φ := φ) (s := s) p n P ∈ weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) ω γ := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  change a ∈ (rename (includeWittCoord (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective include_witt_coord_injective3] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [index_weight_map_domain_include_witt_coord3]
  exact mem_weightAtMost_iff.1 h b hb

theorem prod_mem_weight_at_most12 {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → CoordPolynomial K dep), (∀ a, Q a ∈ weightAtMost p dep K ω γ) → ∏ a, Q a ∈ weightAtMost p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mul_mem_weightAtMost (h 0) (prod_mem_weight_at_most12 m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem weighted_rule_statement_holds : StageProductWeightEstimate := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N hMemAll hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hKRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hTauSpec⟩ := hMemAll
  have hRoundedGammaNonneg : 0 ≤ roundedGamma x i := by unfold roundedGamma; positivity
  have hKBound := three_mul_div_sz_le_inverse_twelve_square hk
  have he : 0 ≤ hEvalAux7 k := by unfold hEvalAux7; positivity
  have hfac : ∀ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (stageWeight3 κ x i l : ℝ)) (roundedGamma x i) := by
    intro a
    apply copy_index_mem_weight_at_most3
    refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h1 : indexWeight p 1 b ≤ k := mem_weightAtMost_iff.1 (hP a).1 b hb
    have h2 : indexWeight p τ b ≤ γ i := mem_weightAtMost_iff.1 (hP a).2 b hb
    have hc : 0 ≤ hEvalAux7 k / k + 3 / Size2.sz k := by unfold hEvalAux7; positivity
    have h3 : (hEvalAux7 k / k + 3 / Size2.sz k) * indexWeight p 1 b ≤ (hEvalAux7 k / k + 3 / Size2.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have hInvSquareDivMul : hEvalAux7 k / k * k = hEvalAux7 k := by field_simp
    have hDivSizeMulEq : 3 / (Size2.sz k : ℝ) * k = 3 * k / Size2.sz k := by ring
    have h4 : (hEvalAux7 k / k + 3 / Size2.sz k) * k = hEvalAux7 k + 3 * k / Size2.sz k := by rw [add_mul, hInvSquareDivMul, hDivSizeMulEq]
    have h5 := hTauSpec i
    have key : indexWeight p (fun l => τ l + (hEvalAux7 k / k + 3 / Size2.sz k)) b ≤ roundedGamma x i := by
      rw [index_weight_add_const]
      linarith
    refine (indexWeight_mono (fun l => ?_) b).trans key
    show (stageWeight3 κ x i (.inl l) : ℝ) ≤ _
    rw [stage_weight_inl]
    linarith [(hfτ l).2]
  have hFactorSpec := prod_mem_weight_at_most12 m (fun a => copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := WeightBounds.relax_weight_bound (stage_weight_le_indicator_weight3 (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_weightAtMost hFactorSpec hR'
  have hθ := complex_equality_pos s hk
  have hNPos : 0 < N := lt_of_lt_of_le (sz_cast_pos k) hN
  have hMulGammaLe := mul_le_mul_of_nonneg_right hm hRoundedGammaNonneg
  have hThetaMulNPos := mul_pos hθ hNPos
  refine mem_weight_lt_iff.2 fun a ha => ?_
  have hd := mem_weightAtMost_iff.1 hmul a ha
  unfold adjustedWeightThreshold
  nlinarith

end ArithmeticCore.ConstantTuple2.CoordinateVanishing

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing

variable [Size2]

theorem hundred_mul_cube_le_sz (k : ℕ) : 100 * k ^ 3 ≤ Size2.sz k := by have := Size2.hundred_le_lam k; omega

theorem auxiliary_offset_step_bounds (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < growthScale k s j ∧ 0 ≤ growthScale k s (j - 1) ∧ growthScale k s (j - 1) ≤ growthScale k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ errorThreshold2 k s ∧ errorThreshold2 k s ≤ growthScale k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * quadraticFactor k) := by
    unfold quadraticFactor; apply one_div_pos.mpr; nlinarith
  have hr : hEvalAux7 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold hEvalAux7; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : growthScale k s j = 1 / (4 * quadraticFactor k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold growthScale; rw [if_neg (by omega), hr]
  have hc1 : growthScale k s 1 = 1 / (4 * quadraticFactor k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold growthScale; rw [if_neg (by omega), hr]
  have hcpos : 0 < growthScale k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hOffsetPos : 0 < growthScale k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hOffsetStep : 0 ≤ growthScale k s (j - 1) ∧ growthScale k s (j - 1) ≤ growthScale k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : growthScale k s (j - 1) = 1 / (4 * quadraticFactor k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold growthScale; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : growthScale k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold growthScale; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have hRateLe3 : errorThreshold2 k s = growthScale k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold errorThreshold2; rw [← hr]; ring
  have hOffsetMono : growthScale k s 1 ≤ growthScale k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hOffsetStep.1, hOffsetStep.2, ?_, ?_⟩
  · rw [hRateLe3]; exact div_nonneg (mul_nonneg hOffsetPos.le hr0.le) (by norm_num)
  · rw [hRateLe3]
    have := mul_le_mul_of_nonneg_right hOffsetMono hr0.le
    linarith

theorem adjusted_threshold_add_margin_le (K R w c e c1 margin2 mu ga gaBound S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hCoeffNonneg5 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hMarginNonneg : 0 ≤ margin2) (hRateLe3 : margin2 ≤ w / 20) (hMuLe7 : mu ≤ (1 + 2 * K) * margin2) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hGaLe : gaBound ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * margin2) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * margin2 ≤ S) :
    c * gaBound + mu + margin2 + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have hOneLeCube : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hSizePos2 : 0 < R := by linarith
  have hInvRNonneg : 0 ≤ 1 / R := one_div_nonneg.mpr hSizePos2.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hInvRNonneg
    have hRMulInv : R * (1 / R) = 1 := mul_one_div_cancel hSizePos2.ne'
    linarith
  have hKwNonneg : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hKCubeMulWNonneg : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hKwMulFLe := mul_le_mul_of_nonneg_left hF hKwNonneg
  have hKCubeWMulFLe := mul_le_mul_of_nonneg_left hF hKCubeMulWNonneg
  have hKFourthWCancel : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have hCoeffMulInvKLe : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hCoeffNonneg5 hu1
  have hRateMulInvKLe : margin2 * (1 / K) ≤ margin2 := mul_le_of_le_one_right hMarginNonneg hu1
  have hCoeffScaleNonneg : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hCoeffNonneg5 (mul_nonneg (by positivity) hInvRNonneg)
  have hRateScaleNonneg : 0 ≤ margin2 * (K ^ 2 * (1 / R)) := mul_nonneg hMarginNonneg (mul_nonneg (by positivity) hInvRNonneg)
  have hCoeffGaBound : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have hRateGaBound : margin2 * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul hRateLe3 hga hGaNonneg (by linarith)
  have hKRateBound : K * margin2 ≤ K * (w / 20) := mul_le_mul_of_nonneg_left hRateLe3 hK0.le
  have hRateLeKRate : margin2 ≤ K * margin2 := le_mul_of_one_le_left hMarginNonneg hK
  have hScaledErrorBound : 12 * K ^ 4 * w * gaBound ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hGaLe (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have hKSqLeCube : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right hKSqLeCube hw
  have hKwLeKCubeW : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans hKSqLeCube) hw
  have hWLeKCubeW : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw hOneLeCube
  linarith

theorem sum_weighted_offset_gaps_le {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have hValLe7 : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hGNonneg : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hGNonneg
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hKMulKcNonneg := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => hValLe7 f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

theorem le_sum_weighted_offset_gaps {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hSizePos2 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hKMulInvRNonneg : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hSizePos2.le)
  have hSumDLeQuarter : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have hValLe7 : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hKMulInvRNonneg
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum hValLe7
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hKMulInvRNonneg)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hKMulInvRNonneg
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hWeightedGLower : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hLow4 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A,
      d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hWeightedSumEq : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hWeightedGLower ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hSumDLeQuarter (by linarith)
  linarith

theorem weight_selection_statement_holds : BalancedTupleSelection := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ hg2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hOneLeCube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (Size2.sz k : ℝ) := by exact_mod_cast hundred_mul_cube_le_sz k
  have hSizePos2 : (0 : ℝ) < Size2.sz k := by linarith
  have hCardPhiLeK : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : hEvalAux7 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ hEvalAux7 k := by rw [heC]; positivity
  have hInvLeTwelfth : hEvalAux7 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hInvDivLe : hEvalAux7 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hInvLeTwelfth
  have hInvDivNonneg : 0 ≤ hEvalAux7 k / k := div_nonneg he0 hK0.le
  have hWeightedGBound : ∀ j, j < s → ∑ f, (g j f : ℝ) * hg2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * hg2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hCardPhiLeK (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hGammaBound : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hWeightedGBound j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hCeilLt : ∀ l, ⌈(τ l + hEvalAux7 k / k) * (Size2.sz k : ℝ)⌉₊ < Size2.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + hEvalAux7 k / k) * (Size2.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hSizePos2.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + hEvalAux7 k / k) * (Size2.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (Size2.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hSizePos2.le
    have h3 : (⌈(τ l + hEvalAux7 k / k) * (Size2.sz k : ℝ)⌉₊ : ℝ) < Size2.sz k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * hEvalAux7 k) * (Size2.sz k : ℝ)⌉₊ ≤ k * k * Size2.sz k := by
    intro i
    have hGammaUpper := hGammaBound i i.isLt
    have hjSpec := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * hEvalAux7 k) * (Size2.sz k : ℝ) := mul_nonneg (by linarith) hSizePos2.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * hEvalAux7 k) * (Size2.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (Size2.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hSizePos2.le
    have h4 : (Size2.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (Size2.sz k : ℝ) := le_mul_of_one_le_left hSizePos2.le hK2
    have h3 : (⌈(γ i + 2 * hEvalAux7 k) * (Size2.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * Size2.sz k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + hEvalAux7 k / k) * (Size2.sz k : ℝ)⌉₊, hCeilLt l⟩,
      fun i => ⟨⌈(γ i + 2 * hEvalAux7 k) * (Size2.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (Size2.sz k : ℝ) ≤ hg2 i f)), ?_, ?_, ?_⟩

  · unfold RoundedParameters
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + hEvalAux7 k / k) * (Size2.sz k : ℝ) :=
          mul_nonneg (by linarith [(hτ l).1]) hSizePos2.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + hEvalAux7 k / k) * (Size2.sz k : ℝ))
      have h3 : (τ l + hEvalAux7 k / k + 3 / (Size2.sz k : ℝ)) * (Size2.sz k : ℝ) =
          (τ l + hEvalAux7 k / k) * (Size2.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hSizePos2.ne']
      unfold coordinateWeight5
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hSizePos2]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hSizePos2, h3]
        apply max_le <;> linarith
    · intro i
      unfold roundedGamma
      dsimp only
      rw [le_div_iff₀ hSizePos2]
      exact Nat.le_ceil _
  · unfold StageWeightedGapBounds
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold adjustedWeightThreshold nonnegativeOffsetGap hShiftEq3 roundedGamma
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hCoeffBound16, hCoeffAux2, hRatioBound9, hParamBound⟩ := auxiliary_offset_step_bounds k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ growthScale k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : growthScale k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ growthScale k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hMuLe7 : stageError k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * errorThreshold2 k s := by
        unfold stageError
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hRatioBound9
      have hGaLe : (⌈(γ ↑i + 2 * hEvalAux7 k) * (Size2.sz k : ℝ)⌉₊ : ℝ) / (Size2.sz k : ℝ) ≤
          γ ↑i + 2 * hEvalAux7 k + 1 / (Size2.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * hEvalAux7 k + 1 / (Size2.sz k : ℝ)) * (Size2.sz k : ℝ) =
            (γ ↑i + 2 * hEvalAux7 k) * (Size2.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hSizePos2.ne'
        rw [div_le_iff₀ hSizePos2, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hSizePos2.le)).le
      refine adjusted_threshold_add_margin_le (k : ℝ) (Size2.sz k : ℝ) (growthScale k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (growthScale k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-growthScale k s (↑i + 1)) * h12) heC hCoeffBound16 hCoeffAux2 hRatioBound9 hParamBound hMuLe7 hi.2.1
        (hGammaBound i i.isLt) hGaLe ?_
      refine le_sum_weighted_offset_gaps _ (k : ℝ) (Size2.sz k : ℝ) _ (errorThreshold2 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => hg2 ↑i f) hK0.le hSizePos2 (by linarith) hRatioBound9 hCardPhiLeK (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold nonnegativeOffsetGap hShiftEq3
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hCoeffBound16, -, hRatioBound9, -⟩ := auxiliary_offset_step_bounds k s (↑i + 1) hk (by omega) (by omega)
      have hb : growthScale k s (↑i + 1) - 2 * growthScale k s (↑i + 1 - 1) - 4 * errorThreshold2 k s ≤ growthScale k s (↑i + 1) := by
        linarith
      exact sum_weighted_offset_gaps_le _ (k : ℝ) (growthScale k s (↑i + 1)) _ (errorThreshold2 k s) (fun f => g ↑i f)
        (fun f => hg2 ↑i f) hK0.le hcpos.le hb hRatioBound9 hCardPhiLeK
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end ArithmeticCore.ConstantTuple2.CoordinateVanishing

end

end
