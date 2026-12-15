/- Reading edition
Combines effective lifting and frame estimates with iterated growth bounds and logarithmic
inequalities to obtain a uniform numerator support height bound.
-/

module
public import P.Consequences.C.ConstructionOfBoundedChartLifts
public import P.Consequences.L.LocalHomogeneousEvaluationEstimate
public import P.Consequences.E.EffectiveLogJacobianFrameSelection
public import P.Consequences.N.NumeratorSupportHeightEstimate
public import P.Consequences.L.LocalToGlobalLogHeightBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Consequences.H.HeightBoundsFromIntegerRootRelations
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

private theorem elimination_step_add_le_iterate {G : ℕ → ℕ} (hG : Good G) (y b : ℕ) :
    eliminationStep (chartGrowthBound G) y + b ≤ G^[99] (y + b) := by
  have h1 : 1 ≤ G^[16] (y + b) := le_trans (by omega) (hG.add_le_iterate 16 (y + b))
  have ha : chartGrowthBound G y + 1 ≤ G^[17] (y + b) :=
    hG.val_add_le (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right y b)) h1
  have hp : (chartGrowthBound G y + 1) ^ (chartGrowthBound G y + 1) ≤ G^[18] (y + b) := hG.twice_pow_le ha ha
  have hy : y ≤ G^[18] (y + b) := (Nat.le_add_right y b).trans (hG.le_growth_iterate 18 _)
  have hb : b ≤ G^[18] (y + b) := (Nat.le_add_left b y).trans (hG.le_growth_iterate 18 _)
  exact hG.up (hG.val_add_le (max_le hy hp) hb) (by norm_num)

private theorem iterate_bound_of_iterated_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 4 G G') {g b c m x : ℕ} (hgb : g ≤ b)
    (hc : c ≤ G g) (hm : m ≤ (eliminationStep (chartGrowthBound G))^[c] (G g)) (hx : x ≤ G^[99] (m + b)) :
    x ≤ G' b := by
  have hG := hIndexJ.1
  refine hx.trans ((hG.1.iterate 99 (Nat.add_le_add_right hm b)).trans ?_)
  refine (hG.iterate_growth_bound2 (b := b) (n := c)
    (x := fun j => (eliminationStep (chartGrowthBound G))^[j] (G g) + b) ?_ ?_ ?_).trans ?_
  · exact hc.trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) hgb)
  · have h1 : G g ≤ G^[1] b := hG.1 hgb
    exact hG.up (hG.val_add_le h1 (hG.le_growth_iterate 1 b)) (by norm_num)
  · intro j _
    simp only [Function.iterate_succ_apply']
    exact elimination_step_add_le_iterate hG _ _
  · have h := hG.jump_iterate_mono 1 3 b
    simp only [Function.iterate_one] at h
    exact h.trans (hIndexJ.2 b)

private lemma log_mul_le_add_log_of_le {a a' M U : ℝ} (ha : 0 ≤ a) (haLe : a ≤ a') (ha' : 1 ≤ a') (hM : 1 ≤ M)
    (hMU : M ≤ U) :
    Real.log (a * M) ≤ Real.log a' + Real.log U := by
  rw [← Real.log_mul (by positivity) (by linarith)]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · exact Real.log_le_log (by positivity) (mul_le_mul haLe hMU (by linarith) (by linarith))

end Vojta

open Vojta ArithmeticCore.V.Vojta in
theorem effective_estimates_to_support_bound : EffectiveEstimatesToSupportBound := by
  classical
  intro G G' hIndexJ hGrowthAux3 hlift hgen htan hScale4 hRoot5 hFrames g k _ _ θ r ι _ ρ deg hρ ω hData4 qs e hq
    he hOneLeE4 hs F _ _ _ z hz hEvalNe50
  have hG : Good G := hIndexJ.1
  have hL : Size2.BoxEstimates G := hGrowthAux3 G fun _ => le_rfl
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    apply hEvalNe50
    have h := hs.aeval_const_mul (0 : F) (0 : Fin (r + 1) → F)
    simp only [zero_mul, zero_pow he.ne'] at h
    exact h
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hZNeZero
  set B : Finset (Fin (r + 1)) := Finset.univ.filter fun b => z b ≠ 0 with hBDef
  have hB : ∀ b, b ∈ B ↔ z b ≠ 0 := fun b => by simp [hBDef]
  obtain ⟨_, -, -, ⟨uniformThetaSelfBound⟩⟩ := exists_bounded_chart_lift2 hG hL hlift hgen htan (hScale4 G fun _ => le_rfl)
    hData4.adjoin_theta_eq_top hData4.exists_bounded_int_relation2 hData4.r_succ_le_size ρ deg hρ hData4.exists_bounded_specialisation_eq_rho qs hq hOneLeE4
    z hz o ho B hB
  obtain ⟨N, mappedFamily, S, R, hNBound, hN, hR, hCardS, hFamilyBound12, hOneLeF, hAux5⟩ :=
    local_homogeneous_eval_log_bound hG hL hρ ω hData4 hs hEvalNe50 hB le_rfl uniformThetaSelfBound (hRoot5 G fun _ => le_rfl)
  obtain ⟨secondFamily2, hNormSq, hBoundD, hframes⟩ :=
    exists_effective_local_frame hG hL hρ ω hData4 hq hs hEvalNe50 hB le_rfl uniformThetaSelfBound
  have hFew : Field.IsAdmissible8 (G^[12] uniformThetaSelfBound.m) (fun t : uniformThetaSelfBound.T => uniformThetaSelfBound.w t) (mappedFamily ∪ secondFamily2) := by
    have hIterStep : G^[11] uniformThetaSelfBound.m ≤ G^[12] uniformThetaSelfBound.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
    refine ⟨(Finset.card_union_le _ _).trans (hG.val_add_le hOneLeF.1 hNormSq.1), fun x hx => ?_⟩
    obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := (Finset.mem_union.mp hx).elim (hOneLeF.2 x) (hNormSq.2 x)
    exact ⟨H, hHNonneg, hErrorBound.mono hIterStep, hHx⟩
  obtain ⟨φ, hApprox, hφ⟩ := uniformThetaSelfBound.points _ hFew
  have hLeftCondition : uniformThetaSelfBound.Z.IsSpecialization mappedFamily z φ := NormalizedFunctionField.IsSpecialization.mono uniformThetaSelfBound.Z Finset.subset_union_left hApprox
  have hRightCondition : uniformThetaSelfBound.Z.IsSpecialization secondFamily2 z φ := NormalizedFunctionField.IsSpecialization.mono uniformThetaSelfBound.Z Finset.subset_union_right hApprox
  obtain ⟨hγ, hloc⟩ := hAux5 φ hLeftCondition hφ
  have hD : ∀ j i, uniformThetaSelfBound.Z.D j (uniformThetaSelfBound.w i) ∈ φ.A := fun j i =>
    hApprox.2.1 _ (Finset.mem_union_right _ (hBoundD j i))
  choose bv hbv using fun v : AbsoluteValue F ℝ =>
    Finset.exists_max_image Finset.univ (fun b => v (z b)) Finset.univ_nonempty
  have hBasisProperty2 : ∀ (v : AbsoluteValue F ℝ) b', v (z b') ≤ v (z (bv v)) := fun v b' =>
    (hbv v).2 b' (Finset.mem_univ _)
  choose placeIndex3 hI using fun v => hframes φ hRightCondition hφ v (bv v) (hBasisProperty2 v)
  have hpos : ∀ v : AbsoluteValue F ℝ,
      0 < chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v (bv v) := by
    intro v
    obtain ⟨I, hI0⟩ := Function.ne_iff.mp hγ
    have hmem : uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I ∈
        uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω) (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e (bv v) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
    exact (v.pos hI0).trans_le (le_ciSup (f := fun f : uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω)
      (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e (bv v) => v (φ.val f))
        (Set.finite_range _).bddAbove ⟨_, hmem⟩)
  have hsum := finite_place_sum_le_support_height hG ω hData4 hq hs hEvalNe50 hB le_rfl uniformThetaSelfBound hFrames φ hφ hD bv hpos placeIndex3 hI
  have hxz : (fun l => z l / z o) = (z o)⁻¹ • z := funext fun l => by simp [div_eq_inv_mul]
  have hx0 : (fun l => z l / z o) ≠ 0 := by rw [hxz]; exact smul_ne_zero (inv_ne_zero ho) hZNeZero
  have ht : aeval (fun l => z l / z o) (specialise2 θ qs) ≠ 0 := by
    have h := hs.aeval_const_mul (z o)⁻¹ z
    rw [show (fun l => z l / z o) = fun i => (z o)⁻¹ * z i from hxz, h]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ho)) hEvalNe50
  let y : Option S → F := fun c => c.elim 1 fun c => algebraMap k F c.1
  have hy1 : ∀ v : AbsoluteValue F ℝ, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove none (by simp [y])
  have hnA : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w => FinitePlace.add_le w
  have hLocalMax : ∀ v : AbsoluteValue F ℝ, (e : ℝ) * Real.log (⨆ i, v ((fun l => z l / z o) i)) +
      (N : ℝ) * Real.log (⨆ I, v ((fun I => φ.val (uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I)) I)) +
        (-1) * Real.log (v (aeval (fun l => z l / z o) (specialise2 θ qs))) ≤
      (N : ℝ) * Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v (bv v)) +
        (Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) + Real.log (⨆ i, v (y i))) := by
    intro v
    have h := hloc v (bv v) (hBasisProperty2 v)
    have hM : max 1 (⨆ c : S, v (algebraMap k F c)) ≤ ⨆ i, v (y i) := by
      refine max_le (hy1 v) ?_
      rcases isEmpty_or_nonempty S with hS | hS
      · rw [Real.iSup_of_isEmpty]
        linarith [hy1 v]
      · exact ciSup_le fun c => le_ciSup_of_le (Set.finite_range _).bddAbove (some c) le_rfl
    have hc := log_mul_le_add_log_of_le (a := if IsNonarchimedean v then 1 else (R : ℝ))
      (a' := if IsNonarchimedean v then 1 else max 1 (R : ℝ)) (by split_ifs <;> positivity)
      (by split_ifs <;> simp) (by split_ifs <;> simp) (le_max_left _ _) hM
    simp only at h ⊢
    linarith
  have hFinite11 : (Function.support fun w : FinitePlace F =>
      (N : ℝ) *
        Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ w.1 (bv w.1))).Finite :=
    (Set.finite_iUnion fun b => log_iSup_finitePlace_hasFiniteSupport (fun f : uniformThetaSelfBound.Z.chartMinors (cotangentRows uniformThetaSelfBound.Z ω)
      (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e b => φ.val f.1)).subset fun w hw =>
        Set.mem_iUnion.mpr ⟨bv w.1, right_ne_zero_of_mul hw⟩
  have hSupport24 : (Function.support fun w : FinitePlace F =>
      Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
        Real.log (⨆ i, w.1 (y i))).Finite := by
    refine (log_iSup_finitePlace_hasFiniteSupport y).subset fun w hw => ?_
    simpa [hnA w] using hw
  have key := logHeight_bound_of_local_bounds (fun l => z l / z o)
    (fun I => φ.val (uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I))
    (aeval (fun l => z l / z o) (specialise2 θ qs)) hx0 hγ ht (e : ℝ) (N : ℝ) (-1) _ _ hLocalMax hFinite11
    hSupport24
  have hTotalBound7 : ∀ v : AbsoluteValue F ℝ, Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) ≤
      Real.log (max 1 (R : ℝ)) := fun v => by
    split_ifs
    · rw [Real.log_one]
      exact Real.log_nonneg (le_max_left _ _)
    · exact le_rfl
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((N : ℝ) * Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) ≤
      N * ∑ w : InfinitePlace F, (w.mult : ℝ) *
          Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ w.1 (bv w.1)) +
        finrank ℚ F * Real.log (max 1 (R : ℝ)) +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (y i)) := by
    have hd : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [← hd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h0 : (0 : ℝ) ≤ w.mult := by positivity
    have := mul_le_mul_of_nonneg_left (hTotalBound7 w.1) h0
    linarith
  have hfin : ∑ᶠ w : FinitePlace F,
      ((N : ℝ) * Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) =
      N * ∑ᶠ w : FinitePlace F,
          Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ w.1 (bv w.1)) +
        ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (y i)) := by
    simp only [hnA, ite_true, Real.log_one, zero_add]
    rw [finsum_add_distrib hFinite11 (log_iSup_finitePlace_hasFiniteSupport y), mul_finsum]
  have hy := logHeight_eq_sum_places3 (x := y) fun h => one_ne_zero (congrFun h none)
  have hIterLower : 1 ≤ G^[11] uniformThetaSelfBound.m := le_trans (by omega) (hG.add_le_iterate 11 uniformThetaSelfBound.m)
  have hyh : logHeight y ≤ ((S.card + 1) * G^[11] uniformThetaSelfBound.m : ℕ) * finrank ℚ F := by
    have h := logHeight_le_of_bounded_annihilators (x := y) (g := G^[11] uniformThetaSelfBound.m) fun c => by
      rcases c with _ | c
      · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.X_sub_C_ne_zero 1, by simp [y], ?_⟩
        have h2 : 2 ≤ 2 ^ G^[11] uniformThetaSelfBound.m := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hIterLower)
        have h2' : ∑ k ∈ Finset.range (1 + 1),
            ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ).coeff k).natAbs = 2 := by
          simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
        rw [Polynomial.natDegree_X_sub_C, h2']
        exact h2
      · obtain ⟨p, hp0, hpb, hpc⟩ := hFamilyBound12 c c.2
        refine exists_int_annihilator_coeff_sum_le hp0 hpb ?_
        have h := congrArg (algebraMap k F) hpc
        rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply] at h
        exact h
    simpa [Fintype.card_option] using h
  have hgm : G g ≤ uniformThetaSelfBound.m := uniformThetaSelfBound.params_bounds
  have hHalfBound : g + 2 ≤ uniformThetaSelfBound.m := (hG.add_two_le_growth g).trans hgm
  have hcard : Fintype.card (ChartVariable r B) ≤ G g := card_chart_variable_le_growth hG hData4.r_succ_le_size
  have hExpFactor : Fintype.card (ChartVariable r B) ≤ uniformThetaSelfBound.m := hcard.trans hgm
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hProdAux13 :
      (N : ℝ) * (((Fintype.card (ChartVariable r B) * (e + 2) : ℕ) : ℝ) / (tenfoldGrowth G uniformThetaSelfBound.m + 1)) ≤
        e / 2 := by
    have hEstimate20 : 2 * N * (Fintype.card (ChartVariable r B) * (e + 2)) ≤ tenfoldGrowth G uniformThetaSelfBound.m := by
      have hmm : uniformThetaSelfBound.m * uniformThetaSelfBound.m ≤ G^[1] uniformThetaSelfBound.m := hG.val_prod_le_add (i := 0) le_rfl le_rfl
      have hCubeBound13 : uniformThetaSelfBound.m * (uniformThetaSelfBound.m * uniformThetaSelfBound.m) ≤ G^[2] uniformThetaSelfBound.m := hG.val_prod_le_add (hG.le_growth_iterate 1 _) hmm
      have hQ : 2 * (Fintype.card (ChartVariable r B) * (e + 2)) ≤ G^[8] uniformThetaSelfBound.m :=
        hG.up ((Nat.mul_le_mul (by omega) (Nat.mul_le_mul hExpFactor (by omega))).trans hCubeBound13) (by norm_num)
      calc 2 * N * (Fintype.card (ChartVariable r B) * (e + 2))
          = N * (2 * (Fintype.card (ChartVariable r B) * (e + 2))) := by ring
        _ ≤ G^[9] uniformThetaSelfBound.m := hG.val_prod_le_add hN hQ
        _ ≤ tenfoldGrowth G uniformThetaSelfBound.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
    have hden : (0 : ℝ) < tenfoldGrowth G uniformThetaSelfBound.m + 1 := by positivity
    have hProductLe4 : ((2 * N * (Fintype.card (ChartVariable r B) * (e + 2)) : ℕ) : ℝ) ≤
        tenfoldGrowth G uniformThetaSelfBound.m := by
      exact_mod_cast hEstimate20
    rw [← mul_div_assoc, div_le_iff₀ hden]
    push_cast at hProductLe4 ⊢
    nlinarith
  have hA : 2 * N ≤ G' g := by
    refine iterate_bound_of_iterated_lift hIndexJ le_rfl hcard uniformThetaSelfBound.m_bound (hG.up (hG.val_prod_le_add (i := 8) ?_ ?_) (by norm_num))
    · exact (by omega : 2 ≤ uniformThetaSelfBound.m + g).trans (hG.le_growth_iterate 8 _)
    · exact hN.trans (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _))
  set d := finrank ℚ F with hd
  have hK : 2 * N * degreeAdjustedGrowthBound G uniformThetaSelfBound.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] uniformThetaSelfBound.m * d) ≤
      growthValue G' g d := by
    refine iterate_bound_of_iterated_lift hIndexJ (Nat.le_add_right g d) hcard uniformThetaSelfBound.m_bound ?_
    set T := uniformThetaSelfBound.m + (g + d) with hT
    have hLeIterate : ∀ i x, x ≤ T → x ≤ G^[i] T := fun i x hx => hx.trans (hG.le_growth_iterate i T)
    have hmLeT : ∀ i, G^[i] uniformThetaSelfBound.m ≤ G^[i] T := fun i => hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)
    have hTwoDivT : 2 ≤ T := by omega
    have hfc : degreeAdjustedGrowthBound G uniformThetaSelfBound.m d ≤ G^[15] T :=
      hG.val_prod_le_add (hLeIterate 14 2 hTwoDivT) (hG.growth_le_step (hG.val_add_le (hmLeT 12) (hLeIterate 12 d (by omega))))
    have h₁ : 2 * N * degreeAdjustedGrowthBound G uniformThetaSelfBound.m d ≤ G^[17] T :=
      hG.val_prod_le_add (hG.val_prod_le_add (hLeIterate 15 2 hTwoDivT) (hG.up (hN.trans (hmLeT 8)) (by norm_num)))
        (hG.up hfc (by norm_num))
    have h₂ : 2 * (d * R) ≤ G^[17] T :=
      hG.up (hG.val_prod_le_add (hLeIterate 12 2 hTwoDivT) (hG.val_prod_le_add (hLeIterate 11 d (by omega)) (hR.trans (hmLeT 11))))
        (by norm_num)
    have h₃ : 2 * ((S.card + 1) * G^[11] uniformThetaSelfBound.m * d) ≤ G^[17] T := by
      have hS1 : S.card + 1 ≤ G^[12] T := hG.val_add_le (hCardS.trans (hmLeT 11)) (hLeIterate 11 1 (by omega))
      have hS3 : (S.card + 1) * G^[11] uniformThetaSelfBound.m ≤ G^[13] T :=
        hG.val_prod_le_add hS1 (hG.up (hmLeT 11) (by norm_num))
      exact hG.up (hG.val_prod_le_add (hLeIterate 14 2 hTwoDivT) (hG.val_prod_le_add hS3 (hLeIterate 13 d (by omega)))) (by norm_num)
    exact hG.up (hG.val_add_le (hG.val_add_le h₁ (hG.up h₂ (by norm_num))) (hG.up h₃ (by norm_num)))
      (by norm_num)
  have hHx : logHeight (fun l => z l / z o) = logHeight z := by
    rw [hxz, logHeight_smul_eq_logHeight z (inv_ne_zero ho)]
  have hGamma := logHeight_nonneg (fun I => φ.val (uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I))
  have hHNonneg := logHeight_nonneg z
  have hZC := logNumeratorSupport_nonneg z (aeval z (specialise2 θ qs)) e
  have hLBound := log_abs_discr_nonneg15 F
  have hRBound : (0 : ℝ) ≤ R := by positivity
  have hmax : max 1 (R : ℝ) ≤ 1 + R := max_le (by linarith) (by linarith)
  have hLogBound3 : Real.log (max 1 (R : ℝ)) ≤ R :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < max 1 (R : ℝ))).trans (by linarith)
  have hRatioLe5 := key.trans (add_le_add hinf hfin.le)
  rw [hHx] at hRatioLe5
  have hProdBound := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hMulRight3 := mul_le_mul_of_nonneg_right hProdAux13 hHNonneg
  have hGammaAux2 := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hGamma
  have hdR := mul_le_mul_of_nonneg_left hLogBound3 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hA' : ((2 * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hA
  have hK' : ((2 * N * degreeAdjustedGrowthBound G uniformThetaSelfBound.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] uniformThetaSelfBound.m * d) :
      ℕ) : ℝ) ≤ growthValue G' g d := by
    exact_mod_cast hK
  have hH : logHeight z ≤ e * logHeight z := le_mul_of_one_le_left hHNonneg he1
  push_cast at hyh hA' hK' ⊢
  have h₁ := mul_le_mul_of_nonneg_right hA' hZC
  have h₂ := mul_le_mul_of_nonneg_right hK' (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h₃ := mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * (d * R) + 2 * ((S.card + 1) * G^[11] uniformThetaSelfBound.m * d)) hLBound
  linarith

end ArithmeticResults.GeneratedCotangent2
