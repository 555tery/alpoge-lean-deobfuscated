/- Reading edition
Combines coordinate nonvanishing and growth estimates to bound a sum over finite places by
logarithmic numerator support, projective height and a discriminant term.
-/

module
public import P.Consequences.F.FrameLogJacobianAsTangentMinor
public import P.Consequences.H.HeightsOfNormalizedChartCoordinates
public import P.Consequences.F.FinitePlaceNumeratorSupport
public import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma chart_coordinate_ne_zero {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀) :
    z o ≠ 0 := by
  intro h0
  have hParamBound2 : (ChartVariable.coord2 o : ChartVariable r B) ∉ freeCoordinateVariables o := by
    simp [freeCoordinateVariables, ChartVariable.coord2]
  have h := uniformThetaSelfBound.etale.1 _ fun h => hParamBound2 (uniformThetaSelfBound.supportSub h)
  rw [uniformThetaSelfBound.keep _ hParamBound2] at h
  simp [augmentedEquations, ChartVariable.coord2, chartPoint, augmentedCoordinates2, h0] at h

private lemma frame_value_ne_zero_of_log_jacobian {k : Type} [Field k] [NumberField k] {Z : NormalizedFunctionField k r}
    {w : ChartVariable r B → Z.K} {F : Type} [Field F] {φ : ArithmeticCore.V.RationalPoint2 Z.K F}
    {I : Fin Z.n → ChartVariable r B} (h : specializedLogDerivativeDet Z w φ I ≠ 0) (t : Fin Z.n) :
    φ.val (w (I t)) ≠ 0 := by
  intro h0
  apply h
  unfold specializedLogDerivativeDet
  exact Matrix.det_eq_zero_of_column_eq_zero t fun j => by simp [h0]

private lemma degree_growth_terms_le_iterate {G : ℕ → ℕ} (hG : Good G) (m d : ℕ) :
    d * G^[2] m + (G^[2] m + 1) * d * G^[2] m +
        G^[2] m * (d * (G^[2] m + 1) + (G^[2] m + 1) * d * G^[2] m) ≤ G (G^[12] m + d) := by
  set K := G^[2] m
  set b := G^[12] m + d
  have hKBound5 : K ≤ G^[12] m := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hK : 1000 ≤ K := hG.thousand_le_iterate m
  have hd : d ≤ b + 2 := by omega
  have hK1 : K + 1 ≤ b + 2 := by omega
  have hK2 : K ≤ b + 2 := by omega
  have h5 : 5 ≤ b + 2 := by omega
  calc d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K)
        ≤ (b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2) +
          (b + 2) * ((b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2)) := by gcongr
    _ = (b + 2) ^ 2 + 2 * (b + 2) ^ 3 + (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) ^ 4 + 2 * (b + 2) ^ 4 + (b + 2) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num)))) le_rfl
    _ = 4 * (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) * (b + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = (b + 2) ^ 5 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) h5
    _ ≤ G b := hG.2 b

open Classical in
theorem finite_place_sum_le_support_height {G : ℕ → ℕ} (hG : Good G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : CotangentGenerators ρ) (hData4 : DataOfSize2 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    (hq : Bounded2 g qs) {e : ℕ} (hs : (specialise2 θ qs).IsHomogeneous e) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {z : Fin (r + 1) → F} (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0)
    {o : Fin (r + 1)} (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀)
    (hFrames : TangentMinorHeightBound G (growthValue G)) (φ : ArithmeticCore.V.RationalPoint2 uniformThetaSelfBound.Z.K F)
    (hφ : ∀ i, uniformThetaSelfBound.w i ∈ φ.A ∧ φ.val (uniformThetaSelfBound.w i) = chartPoint θ qs e z o i)
    (hD : ∀ j i, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w i) ∈ φ.A) (bv : AbsoluteValue F ℝ → Fin (r + 1))
    (hpos : ∀ v : AbsoluteValue F ℝ,
      0 < chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v (bv v))
    (placeIndex3 : AbsoluteValue F ℝ → Fin uniformThetaSelfBound.Z.n → ChartVariable r B)
    (hI : ∀ v, specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (placeIndex3 v) ≠ 0 ∧
      chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v (bv v) ≤
        (if IsNonarchimedean v then 1 else (G^[2] uniformThetaSelfBound.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] uniformThetaSelfBound.m) * v (specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (placeIndex3 v)) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = bv v ∧
          (placeIndex3 v t = ChartVariable.differenceQuotient l b' ∨ placeIndex3 v t = ChartVariable.shift l b')) ∨
        ∃ b' : B, b'.1 = bv v ∧ placeIndex3 v t = ChartVariable.sectionRatio b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (uniformThetaSelfBound.w (placeIndex3 v t))) = 1 ∨
        ∃ b' : B, placeIndex3 v t = ChartVariable.sectionRatio b' ∧ v (φ.val (uniformThetaSelfBound.w (placeIndex3 v t))) ≤ 1)) :
    ∑ v : InfinitePlace F,
        v.mult * Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v.1 (bv v.1)) +
        ∑ᶠ w : FinitePlace F,
          Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ w.1 (bv w.1)) ≤
      logCoordinateRadical z (aeval z (specialise2 θ qs)) e +
        ((Fintype.card (ChartVariable r B) * (e + 2) : ℕ) : ℝ) / (tenfoldGrowth G uniformThetaSelfBound.m + 1) * logHeight z +
        degreeAdjustedGrowthBound G uniformThetaSelfBound.m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  set d := finrank ℚ F
  set K := G^[2] uniformThetaSelfBound.m
  set t := algebraMap k F θ
  set g' := tenfoldGrowth G uniformThetaSelfBound.m
  have ho : z o ≠ 0 := chart_coordinate_ne_zero uniformThetaSelfBound
  obtain ⟨μ', hMuPrimeNe, hMuSize, hMuPrimeSpec⟩ := hData4.exists_bounded_int_relation2
  have hH : logHeight₁ t ≤ d * g := logHeight_parameter_le_of_bounded hMuPrimeNe hMuSize hMuPrimeSpec F
  have hgm : g ≤ uniformThetaSelfBound.m := ((hG.lowerTail g).le.trans hm₀).trans uniformThetaSelfBound.params_bounds
  have hmAux2 : uniformThetaSelfBound.m ≤ K := hG.le_growth_iterate 2 uniformThetaSelfBound.m
  have hK1 : (1 : ℝ) ≤ K := by have := hG.thousand_le_iterate uniformThetaSelfBound.m; exact_mod_cast (by omega : 1 ≤ K)
  have hGLe13 : uniformThetaSelfBound.m ≤ g' := hG.le_growth_iterate 10 uniformThetaSelfBound.m
  obtain ⟨σ, ν, _, _, _, _, ρ', x', v', eqv, τ, hcard, hbdd, htan, hx', hNotExceptional4, hJac⟩ :=
    exists_frame_log_jacobian_data hG ω hData4 hm₀ uniformThetaSelfBound
  rcases hFrames g' σ ν ρ' (hcard.trans hGLe13) (fun i => Bounded2.mono hGLe13 (hbdd i)) F x' v' htan
    with hex | hfr
  · refine absurd (Exceptional2.mono ?_ hex) hNotExceptional4
    change G (G^[10] uniformThetaSelfBound.m) ≤ G^[16] uniformThetaSelfBound.m
    rw [← Function.iterate_succ_apply' G 10 uniformThetaSelfBound.m]
    exact hG.iterate_growth_le_tower (by norm_num) le_rfl
  set J : AbsoluteValue F ℝ → F := fun v => specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ (placeIndex3 v)
  set Q : AbsoluteValue F ℝ → ℝ :=
    fun v => chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v (bv v)
  have hIndexJ : ∀ v, tangentLogMinor x' v' (fun s => eqv (placeIndex3 v (τ.symm s))) = J v :=
    fun v => (hJac φ hφ hD (placeIndex3 v)).symm
  have hf := hfr (fun v s => eqv (placeIndex3 v.1 (τ.symm s))) (fun w s => eqv (placeIndex3 w.1 (τ.symm s)))
    (fun v => by rw [hIndexJ]; exact (hI v.1).1) (fun w => by rw [hIndexJ]; exact (hI w.1).1)
  unfold ArithmeticCore.V.placeLogSum growthValue at hf
  simp only [hIndexJ] at hf
  set badPlace : FinitePlace F → Prop := fun w => ∃ i : σ, w (x' (eqv (placeIndex3 w.1 (τ.symm i)))) ≠ 1
  set badPlaceWeight : FinitePlace F → ℝ :=
    fun w => if badPlace w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
  have hInfiniteBound3 : ∀ v : InfinitePlace F,
      Real.log (Q v.1) ≤ Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t)) := by
    intro v
    have hJNonneg : 0 < v.1 (J v.1) := v.1.pos (hI v.1).1
    have hK' : (if IsNonarchimedean v.1 then 1 else (K : ℝ)) ≤ K := by
      split_ifs
      · exact hK1
      · exact le_rfl
    have h2 : Q v.1 ≤ K * max 1 (v.1 t) ^ K * v.1 (J v.1) :=
      (hI v.1).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'
        (by positivity)) (v.1.nonneg _))
    have hl := Real.log_le_log (hpos v.1) h2
    rw [Real.log_mul (by positivity) hJNonneg.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← Real.posLog_eq_log_max_one (v.1.nonneg t)] at hl
    linarith
  have hFinitePlaceBound : ∀ w : FinitePlace F,
      Real.log (Q w.1) ≤ Real.log (w.1 (J w.1)) + K * Real.posLog (w.1 t) := by
    intro w
    have hJNonneg : 0 < w.1 (J w.1) := w.1.pos (hI w.1).1
    have h2 : Q w.1 ≤ max 1 (w.1 t) ^ K * w.1 (J w.1) := by
      have := (hI w.1).2.1
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rwa [ite_eq_left hna, one_mul] at this
    have hl := Real.log_le_log (hpos w.1) h2
    rw [Real.log_mul (by positivity) hJNonneg.ne', Real.log_pow,
      ← Real.posLog_eq_log_max_one (w.1.nonneg t)] at hl
    linarith
  have hLogFinSupp : (Function.support fun w : FinitePlace F => Real.log (Q w.1)).Finite := by
    refine finite_support_diagonal (fun w : FinitePlace F => bv w.1) (fun b w => Real.log
      (⨆ f : uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b,
        w (φ.val f))) fun w₀ => ?_
    refine finite_support_log_sup_abs _ _ ?_
    by_contra imported_bound_spec
    simp only [not_exists, not_and, not_not] at imported_bound_spec
    have h0 : Q w₀.1 ≤ 0 := Real.iSup_le (fun f => by simp [imported_bound_spec f f.2]) le_rfl
    exact absurd (hpos w₀.1) (not_lt.mpr h0)
  have hLogJSupportFinite : (Function.support fun w : FinitePlace F => Real.log (w (J w.1))).Finite :=
    finite_support_diagonal (fun w : FinitePlace F => placeIndex3 w.1)
      (fun I w => Real.log (w (specializedLogDerivativeDet uniformThetaSelfBound.Z uniformThetaSelfBound.w φ I)))
      fun w₀ => FinitePlaceExt.finite_support_log_abs _
  have hBadSupportFinite : (Function.support badPlaceWeight).Finite := by
    refine finite_support_diagonal (fun w : FinitePlace F => placeIndex3 w.1) (fun I w => if ∃ i : σ,
      w (x' (eqv (I (τ.symm i)))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      fun w₀ => ?_
    have hNonzero : ∀ i : σ, x' (eqv (placeIndex3 w₀.1 (τ.symm i))) ≠ 0 := fun i => by
      rw [hx', ← (hφ _).2]
      exact frame_value_ne_zero_of_log_jacobian (hI w₀.1).1 _
    refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hNonzero i)).subset
      fun w hw => ?_
    by_contra hout
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
    exact hw (by simp [hout])
  have hSupportBound8 := FinitePlaceExt.finite_support_pos_log_abs (F := F) t
  have hDiffSupportFinite :
      (Function.support fun w : FinitePlace F => Real.log (w (J w.1)) - badPlaceWeight w).Finite :=
    (hLogJSupportFinite.union hBadSupportFinite).subset (Function.support_sub _ _)
  have hPosLogSupportFinite : (Function.support fun w : FinitePlace F => (K : ℝ) * Real.posLog (w t)).Finite :=
    hSupportBound8.subset fun w hw => right_ne_zero_of_mul hw
  have hFinSumEq : ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - badPlaceWeight w) +
        ∑ᶠ w : FinitePlace F, badPlaceWeight w + K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    have hSumSupportFinite2 := (hDiffSupportFinite.union hBadSupportFinite).subset (Function.support_add _ _)
    rw [mul_finsum, ← finsum_add_distrib hDiffSupportFinite hBadSupportFinite, ← finsum_add_distrib hSumSupportFinite2 hPosLogSupportFinite]
    refine finsum_le_finsum hLogFinSupp ((hSumSupportFinite2.union hPosLogSupportFinite).subset (Function.support_add _ _))
      fun w => ?_
    have := hFinitePlaceBound w
    change Real.log (Q w.1) ≤
      Real.log (w.1 (J w.1)) - badPlaceWeight w + badPlaceWeight w + K * Real.posLog (w.1 t)
    linarith
  have hT : ∀ w : FinitePlace F, badPlace w → w t ≤ 1 →
      ∃ b, w (aeval z (specialise2 θ qs)) < w (z b) ^ e := by
    rintro w ⟨i, hi⟩ hwt
    have hVal2 : x' (eqv (placeIndex3 w.1 (τ.symm i))) = φ.val (uniformThetaSelfBound.w (placeIndex3 w.1 (τ.symm i))) := by
      rw [hx', (hφ _).2]
    rw [hVal2] at hi
    rcases (hI w.1).2.2.2 (FinitePlace.add_le w) hwt (τ.symm i) with h1 | ⟨b', hb', hle⟩
    · exact absurd h1 hi
    · have hlt : w.1 (φ.val (uniformThetaSelfBound.w (placeIndex3 w.1 (τ.symm i)))) < 1 := lt_of_le_of_ne hle hi
      have hzb : z b'.1 ≠ 0 := (hB b'.1).mp b'.2
      rw [(hφ _).2, hb', chartPoint_section_eq θ hs ho b' hzb] at hlt
      refine ⟨b'.1, ?_⟩
      have hzProp : 0 < w (z b'.1) ^ e := pow_pos (FinitePlace.pos_iff.mpr hzb) e
      change w (aeval z (specialise2 θ qs) / z b'.1 ^ e) < 1 at hlt
      rwa [map_div₀, map_pow, div_lt_one hzProp] at hlt
  have hUnit : ∑ᶠ w : FinitePlace F, badPlaceWeight w ≤ logCoordinateRadical z (aeval z (specialise2 θ qs)) e +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    convert log_norm_sum_le_support_add_pos_log z hEvalNe50 e t badPlace hT
  have hArchSum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
        (d * Real.log K + K * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t)) := by
    have hOff2 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1)
        ≤ ∑ v : InfinitePlace F, ((v.mult : ℝ) * Real.log (v (J v.1)) +
            ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v t)))) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (hInfiniteBound3 v) (Nat.cast_nonneg (α := ℝ) v.mult)
            change _ ≤ (v.mult : ℝ) *
              (Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t))) at this
            change (v.mult : ℝ) * Real.log (Q v.1) ≤ (v.mult : ℝ) * Real.log (v.1 (J v.1)) +
              ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v.1 t)))
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hOff2,
            ← Finset.mul_sum]
  have hhx : ∑ l, logHeight₁ (x' l) ≤ (Fintype.card (ChartVariable r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) := by
    rw [← Fintype.sum_equiv eqv (fun i => logHeight₁ (x' (eqv i))) _ (fun i => rfl)]
    calc ∑ i, logHeight₁ (x' (eqv i)) ≤ ∑ _i : ChartVariable r B,
          ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) :=
          Finset.sum_le_sum fun i _ => by rw [hx']; exact logHeight_chartPoint_le hq hs ho hB i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - badPlaceWeight w) ≤
        1 / (g' + 1) * ∑ l, logHeight₁ (x' l) +
          (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    convert hf using 4
    simp only [badPlaceWeight, badPlace]
    split_ifs <;> rfl
  have hHeightBound2 : logHeight₁ t = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := NumberField.logHeight₁_eq t
  have hInfiniteAux : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hFiniteSupport3 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w t) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hL := log_abs_discr_nonneg15 F
  have hLogBound7 : Real.log K ≤ K := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K); linarith
  have hN : (Fintype.card (ChartVariable r B) : ℝ) ≤ K := by
    have : Fintype.card (ChartVariable r B) = Fintype.card (σ ⊕ ν) := Fintype.card_congr eqv
    exact_mod_cast (this ▸ hcard).trans hmAux2
  have hKAux6 : (g : ℝ) ≤ K := by exact_mod_cast hgm.trans hmAux2
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hhNonneg2 := logHeight_nonneg z
  have hHNonneg := zero_le_logHeight₁ t
  have hGAux2 : (G (g' + d) : ℝ) ≤ G (G^[12] uniformThetaSelfBound.m + d) := by
    exact_mod_cast hG.1 (Nat.add_le_add_right (hG.iterate_growth_le_tower (by norm_num) le_rfl) d)
  have hconst : (d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K) : ℝ) ≤
      G (G^[12] uniformThetaSelfBound.m + d) := by exact_mod_cast degree_growth_terms_le_iterate hG uniformThetaSelfBound.m d
  have hCoeffBound2 : (0 : ℝ) ≤ G (G^[12] uniformThetaSelfBound.m + d) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (g' + 1) := by positivity
  have hc1 : 1 / ((g' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hX : (0 : ℝ) ≤ d * (g + 1) + (g + 1) * logHeight₁ t := by positivity
  have hsplit : 1 / ((g' : ℝ) + 1) * ((Fintype.card (ChartVariable r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t)) =
      (Fintype.card (ChartVariable r B) * (e + 1)) / (g' + 1) * logHeight z +
        1 / ((g' : ℝ) + 1) *
          ((Fintype.card (ChartVariable r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) := by
    ring
  have hCoeffBound : (Fintype.card (ChartVariable r B) * (e + 1) : ℝ) / (g' + 1) * logHeight z ≤
      ((Fintype.card (ChartVariable r B) * (e + 2) : ℕ) : ℝ) / (g' + 1) * logHeight z := by
    push_cast
    gcongr
    linarith
  have hRest : 1 / ((g' : ℝ) + 1) *
      ((Fintype.card (ChartVariable r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) ≤
      K * (d * (K + 1) + (K + 1) * d * K) := by
    calc _ ≤ 1 * ((Fintype.card (ChartVariable r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ K * (d * (K + 1) + (K + 1) * (d * K)) := by
          rw [one_mul]
          gcongr
          nlinarith
      _ = _ := by ring
  have hCardNonneg3 : (0 : ℝ) ≤ Fintype.card (ChartVariable r B) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhx hc0
  have hKLe14 : (K : ℝ) * logHeight₁ t ≤ (K : ℝ) * (d * K) :=
    mul_le_mul_of_nonneg_left (hH.trans (by gcongr)) (by linarith)
  have hdAux2 : (d : ℝ) * Real.log K ≤ d * K := mul_le_mul_of_nonneg_left hLogBound7 hdNonneg
  have hHK : logHeight₁ t ≤ d * K := hH.trans (by gcongr)
  have hGEstimate : (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (G^[12] uniformThetaSelfBound.m + d) * (1 + Real.log |(discr F : ℝ)|) := by gcongr
  have hGrowthEstimate6 : (G (G^[12] uniformThetaSelfBound.m + d) : ℝ) ≤ G (G^[12] uniformThetaSelfBound.m + d) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right hCoeffBound2 (by linarith)
  have hFAuxiliary : (degreeAdjustedGrowthBound G uniformThetaSelfBound.m d : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
      G (G^[12] uniformThetaSelfBound.m + d) * (1 + Real.log |(discr F : ℝ)|) +
        G (G^[12] uniformThetaSelfBound.m + d) * (1 + Real.log |(discr F : ℝ)|) := by
    unfold degreeAdjustedGrowthBound; push_cast; ring
  have hPairwise : (K : ℝ) * (d * K) + d * K = (K + 1) * d * K := by ring
  have hKP : (K : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) = K * logHeight₁ t := by rw [hHeightBound2]; ring
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) +
    ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤ _
  linarith [hArchSum, hFinSumEq, hUnit, hf', hHeightBound2, hsplit, hmul, hCoeffBound, hRest, hGEstimate, hGrowthEstimate6, hdAux2, hKLe14, hHK,
    hconst, hFAuxiliary, hPairwise, hKP]

end Vojta

end ArithmeticResults.GeneratedCotangent2
