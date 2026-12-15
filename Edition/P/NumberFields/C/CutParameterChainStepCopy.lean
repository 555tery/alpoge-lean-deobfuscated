/- Reading edition
Bounds active top indices by total order, shows most good primes give Witt residue points
near the expected reduction, and proves the long chain step from many ingredients.
-/

import P.NumberFields.F.FiltrationApproximationAndLiftIteration
import P.NumberFields.O.OrderedTransvectionMatrixInduction

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace
open ArithmeticCore.NumberFields.SlopeEstimates.AveragedLift NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)

namespace CutParameterBounds
theorem card_active_top_le_sum {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    activeTopCount top o ≤ ∑ α, o α := by
  classical
  rw [activeTopCount, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem most_primes_witt_reduction_close (primeDensityFilter : ForMostGoodPrimesLawsHold) (house : LogNormAndHouseBounds) {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}
    (hN : L.ParameterConditions) {K k : ℕ}
    (un : CutParameters L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.SaturatedFiltration (K + 2) L.ρ (K + 2) N u) {s : A.CoordPolynomial}
    {q m : ℕ} (hq : 0 < q) (hEvalQ2 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : logHouse s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.ForMostGoodPrimes L.μ₁ fun P => ∃ t : ResidueClosureWittVectors P.1, IsUnit ((q ^ m : ℕ) : ResidueClosureWittVectors P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : ResidueClosureWittVectors P.1))) ∧ dist (A.restrictValue P (vectorJet C s (q ^ m)))
        (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.restrictValue P (u v))
                 (wittResiduePoint t)) ≤ 1 := by
  have M := primeDensityFilter L.S
  have hRangeTrans := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.sharp_inequalities_and_all_degrees.1.red C
  have int := (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P =>
      IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.CoordPolynomial) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.CoordPolynomial) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (hEvalQ2.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.bound_of_rel below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.inv_sq_pos)
        (M.and units prime))
    (by rw [Finset.card_fin]; exact un.levelBounds3.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : ResidueClosureWittVectors P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : ResidueClosureWittVectors P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : ResidueClosureWittVectors P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.hPointwiseEstimate4.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end CutParameterBounds
open CutParameterBounds

set_option maxHeartbeats 600000 in
theorem long_chain_step : longChainStep := by
  intro primeDensityFilter house point move box_of_final_interval_bounds metric gram cellsFromWires finish order importedPlaneHeightTheorem full aux hStageBase A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c width_params_exist hLocalNames exists_uniform_gram_eq hs hY off lift Z hCoordFamily
  obtain ⟨y, ⟨fin, hyCond, hD⟩, rep⟩ := lift Z hCoordFamily
  obtain ⟨K, k, un⟩ : ∃ K k, CutParameters L K k := ⟨_, _, parameter_estimates2 hN⟩
  have M := primeDensityFilter L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o width_params_exist.order
  obtain ⟨h0, hHeightAux, hT, below, errs, -, hHeightEstimate, hHeightBound⟩ := un.height
  obtain ⟨-, hSpaceCond, hSpaceAux, space⟩ := un.levelBounds3
  obtain ⟨hRangeCond, hRangeAux, hUPowLeExp, x1, hRangeUpper⟩ := un.range
  have sep : SeparatedByPoints top bot := ⟨fun β β' h =>
      Sum.inl_injective (hLocalNames.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (hLocalNames.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have hCAddTenLeU : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast width_params_exist.left_independent_input_proof
  have hSumLeU : ∑ α, o α ≤ L.U := le_of_add_le_left width_params_exist.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left width_params_exist.card
  have hNCond := hN.piBound2.1
  have hUnitCond := un.hPointwiseEstimate4.1
  have hMuPos2 : 0 ≤ L.μ₁ := by linarith
  have hEpsSumLe : c * L.ε + 10 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hCAddTenLeU (by linarith))
  have hMuAux : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hCAddTenLeU hMuPos2)
  have hBoxForLargeP : ∀ p, L.π ≤ p → L.S.StructuralData Z p :=
      fun p hp P hP => ((box_of_final_interval_bounds Z _ L.x hCoordFamily).1 L.S width_params_exist.hundred_le_lam P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.piBound2).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, IsFrameAtPrime P w → ∀ t, IsFrameAtPrime P (addRowsWithCoefficients top bot (fun _ => t) w) :=
      fun P hP f t =>
    let ⟨E, hE⟩ := hBoxForLargeP _ le_rfl P hP
    ((point L.S P w E hP f hE.1).shearMatrix top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, hyCond, hD.trans (by push_cast; linarith)⟩,
        M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).shearMatrix top bot _ sep).2 _ fun β =>
        .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have hKappaNonneg2 := L.S.kappa_nonneg3
  have hCastSumLeU : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 hSumLeU
  have hMulKappaLeSq : activeTopCount top o * L.S.κ ≤ weightDist L.S (orderIndicator o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_active_top_le_sum sep.1 o)) hKappaNonneg2
  have hSqLeUMulKappa : weightDist L.S (orderIndicator o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right hCastSumLeU hKappaNonneg2
  obtain ⟨small, hNormCond, hNormAux, hNormBound⟩ := un.norm (weightDist L.S (orderIndicator o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left hKappaNonneg2 (by exact_mod_cast pos)) hSqLeUMulKappa
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hNormPos : 0 < weightDist L.S (orderIndicator o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hRewrite7 := un.weight.1
  have hSumEqK : ∑ v : Fin (K + 2), exists_rounded_average v = (k : ℝ≥0) :=
      NNReal.eq (by rw [NNReal.coe_sum, sum_weights_eq_two_add_half, NNReal.coe_natCast, hRewrite7])
  have obj : A.AdmissibleData L.ρ L.top y := ⟨fin, hyCond, hD.trans (below D c width_params_exist.ht (by linarith))⟩
  have ten_pow_eight_le_T := h0.trans hT
  have transpose_killing_mul : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.AdmissibleData (R * L.ρ) X x → R ≤ K + 2 → X ≤
      k * ((L.U : ℝ) ^ 32 * L.top) → L.S.ActiveKeysBounded x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans hRangeCond),
        h.2.2.trans (hX.trans hHeightEstimate)⟩
  have hSelfDiscrepancy : IsAdapted (renameFamily2 1 (map_mem2 id Z)) Z L.π :=
    le_trans (show prob (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeCoordinates.prob]) hNCond.le
  have hIdCompat : IsRowFormPullback id (addRowsWithCoefficients top bot (fun _ => s) w) (addRowsWithCoefficients top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, of_affine_compatible⟩ := exists_uniform_gram_eq Z hCoordFamily
  have label : ∀ P ∈ L.S.W, L.S.IsFrameApproximationAtPrime P Z w (orderIndicator o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients top bot (fun _ => N) w) (orderIndicator o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := of_affine_compatible N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ hCoordFamily.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ logHouse s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have hCastUPowLeExp : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast hUPowLeExp
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ width_params_exist.order hSumLeU hLocalNames obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (hCastUPowLeExp.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨hShiftCond, hShiftAux⟩ := hC₀ s (by linarith) fun v hv => off _ (by exact_mod_cast node hv)
  obtain ⟨y', obj', hStep18⟩ := finish L hN Z Z id _ _ (orderIndicator o) (C₀.eval2 s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
      ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) hShiftCond.1
    (hShiftCond.2.2.trans_eq (by push_cast; ring)) (M.mono hShiftAux le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩)
          (hBoxForLargeP _ le_rfl) hCoordFamily.1 hSelfDiscrepancy
    hIdCompat card (weights.trans hCastSumLeU)
  have hActiveKeysY : L.S.ActiveKeysBounded y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have hActiveKeysYPrime : L.S.ActiveKeysBounded y' := low (R := 1) (by rwa [one_mul]) (by omega) transpose_killing_mul
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (hBoxForLargeP _ (by linarith)) hActiveKeysY hActiveKeysY rep rep
      (by linarith)).2.2.1
  have hMetricBound := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (hBoxForLargeP _ (by linarith)) hActiveKeysYPrime hActiveKeysYPrime hStep18 hStep18
      (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, hqAux18, qx, wittAdditionPullback, twist⟩ := aux L hN Z z w o top bot y y' g
      (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c hCoordFamily
    ⟨width_params_exist.card, width_params_exist.hundred_le_lam, width_params_exist.order, width_params_exist.sum, le_trans (by simp) width_params_exist.ht,
        le_of_add_le_right width_params_exist.left_independent_input_proof⟩
    (le_of_add_le_left width_params_exist.left_independent_input_proof) hLocalNames obj rep of_affine_compatible hY (by simpa using un.weight.2.2.1)
        (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v)
                       (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans hCastUPowLeExp) hUPowLeExp (by positivity)
            (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [hMetricBound.2]) sne (by linarith)
  have hOneLtQ : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := exists_power_between_double_bounds (a := NumberField.house (s : A.F)) hOneLtQ
      ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have hCardMulPowLeExp : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul hRangeAux (mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (logHouse s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_)
        (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have eventually_sizeParams_of_large_radius : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
      Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans hCardMulPowLeExp
  have hMulLogQLe : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans hCardMulPowLeExp).trans
        (Real.exp_le_exp.2 hY)
  have hMulLogQNonneg : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨hOrderAgree, controlled_approx_of_same_point⟩ := twist m m0
  obtain ⟨N, hAbsNLe⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, rfl⟩
  have hNNeZero : ∀ v, N v ≠ 0 := fun v => by rw [hAbsNLe]; simp only; omega
  have hAbsNMulPowLeExp : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, hAbsNLe]
    exact eventually_sizeParams_of_large_radius v
  choose p gradedPiece close using exists_graded_approx_scaled_filtration fin hyCond un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → finiteRenamingGroup, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.additionLawsExistIff.saturated_of_lift_base.exists_of_lt_card (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [hAbsNLe] at h; simp only at h; omega))
        (fun v => by rw [hAbsNLe]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(gradedPiece v).1.modularAction _, FiltrationApproximation.isIntegerStep_modularAction (gradedPiece v).2.1 _⟩
  have hSumDLe : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ =>
        (A.D_modularAction (G v) (gradedPiece v).1).trans_le (gradedPiece v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, sum_weights_eq_two_add_half, hRewrite7]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) :=
      fun v => ne_int_mul_of_house_bound (pow_pos q.2.pos m) (hNNeZero v) (by exact_mod_cast lo)
  have hScaledObjBound := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (most_primes_witt_reduction_close primeDensityFilter house hN un C q.2.pos qx (hSumDLe.trans hScaledObjBound)
      (by linarith) ne fun v =>
    (hAbsNMulPowLeExp v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨hFinCond, hFinAux⟩ := hN.sharp_inequalities_and_all_degrees.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (exists_rounded_average v • G v • y) ≤ 2 := fun v => by
    rw [show (exists_rounded_average v • G v • y : A.M.F) =
        G v • exists_rounded_average v • y from (A.toEquivariantModel.actOn_smul _ _ _).symm, _root_.dist_smul]
    exact close v
  have to_classWord : ∀ P ∈ L.S.W, L.S.IsFrameApproximationAtPrime P Z w (orderIndicator o) y (c * L.ε) (100 * L.π) → ∀ E,
      ModApprox ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.restrictValue P (G v • y))
        (L.S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial) * ((q : ℕ) ^ m : ℕ)) w) (orderIndicator o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.restrictValue P (G v • p v)) (exists_rounded_average v • A.restrictValue P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨hAbsNLe ▸ neg_succ_cast_zmod_injective ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (hAbsNMulPowLeExp v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← LocalExpansionData.reduce_smul]
      exact ((LocalExpansionData.lipschitz_reduce P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have hScaledRepresentation : L.S.IsWittRepresentation Z (addRowsWithCoefficients top bot (fun _ => s) w) ((k : ℝ≥0) • orderIndicator o)
      (vectorJet C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := to_classWord P hP h E hE
      have := dist_le_of_exact_fiber_bound l₁ l₂ hx inj
          (((importedPlaneHeightTheorem L.S P w E top bot o hP h.1 hE.1 hLocalNames width_params_exist.order).fibre K _ N exists_rounded_average s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by
          unfold exists_rounded_average; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hMulKappaLeSq.trans hSqLeUMulKappa) zero_le_two)))
      rw [hSumEqK, ← hRewrite7] at this
      rw [IntervalDimensionModel.point2, (L.S.cont P hP).spanningFamily.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.hPointwiseEstimate4.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.exists_of_lt_card (M.and (M.and good hStep18)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := hBoxForLargeP (90 * L.π) (by linarith) P hP
  have hRelaxedE : ModApprox ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := to_classWord P hP h E hE
  have additionLawsExistIff := importedPlaneHeightTheorem L.S P w E top bot o hP h.1 hE.1 hLocalNames width_params_exist.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (orderIndicator o) (orderIndicator o)).2
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have hNormSmul : ∀ (a : finiteRenamingGroup) (x : A.M.F), norm2 (a • x) = norm2 x := fun a x =>
    (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1
        (by rw [← inner_self, ← inner_self]; exact A.toEquivariantModel.inner_actOn a x x)
  have lower := centered_norm_lower_of_gram_bound (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      cellsFromWires hNormPos small
    (fun v => (LocalExpansionData.norm_reduce P _).trans (hNormSmul _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (additionLawsExistIff.saturated_of_lift_base _ _ N _ s t unit ht inj nodes)
  rw [← reduce_centered, LocalExpansionData.norm_reduce] at lower
  have upper : norm2 (vectorJet C s ((q : ℕ) ^ m)).center2 ≤ k * (weightDist L.S (orderIndicator o) 0 + L.U * L.ε) := by
    have d := dist_le_of_exact_fiber_bound l₁ l₂ hx inj
        ((additionLawsExistIff.fibre K _ N exists_rounded_average s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold exists_rounded_average; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hMulKappaLeSq.trans hSqLeUMulKappa) zero_le_two)))
    have degree_blockSum_ge : norm2 (A.restrictValue P (vectorJet C s ((q : ℕ) ^ m))) ≤ _ + MetricCone.norm2
        ((∑ v : Fin (K + 2), exists_rounded_average v) •
      L.S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E) := dist_triangle _ _ 0
    rw [LocalExpansionData.norm_reduce, normOf_smul, (hr s).1] at degree_blockSum_ge
    rw [hSumEqK, ← hRewrite7] at d
    rw [hSumEqK, NNReal.coe_natCast] at degree_blockSum_ge
    linarith [Filtration2.norm_truncation_le hm (vectorJet C s ((q : ℕ) ^ m)), un.hPointwiseEstimate4.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith)
          (Nat.cast_nonneg (α := ℝ) k)]
  have hSumSizeLe : ∑ v, norm2 (G v • p v).center2 ≤ (2 + K / 2) * norm2 y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (exists_rounded_average v : ℝ) * norm2 y + 2) fun v _ =>
        ?_).trans_eq ?_
    · have degree_blockSum_ge : norm2 (p v) ≤ _ + MetricCone.norm2 (exists_rounded_average v • y) := dist_triangle (p v) (exists_rounded_average v • y) 0
      rw [normOf_smul] at degree_blockSum_ge
      linarith [Filtration2.norm_truncation_le hm (G v • p v), hNormSmul (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights_eq_two_add_half]
      simp
      ring
  have prod := centered_gram_le_of_reduction_dist P (e := L.U * L.ε) ((h.2 E hRelaxedE).trans (by linarith))
      ((h'.2 E hRelaxedE).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (orderIndicator o) (orderIndicator o)).2.2.1
  have hGramShift := additionLawsExistIff.gram s us
  simp only [show addRowsWithCoefficients top bot (fun _ => (0 : A.CoordPolynomial)) w = w by funext α l; simp [addRowsWithCoefficients]] at hGramShift
  rw [hGramShift, (hr s).1] at prod
  obtain ⟨hSmallCond, hSmallAux⟩ := un.small
  have μ₀ : 0 ≤ activeTopCount top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) hKappaNonneg2
  generalize activeTopCount top o * L.S.κ = μ at *
  generalize weightDist L.S (orderIndicator o) 0 = r at hMulKappaLeSq small hNormCond hNormAux hNormBound hNormPos ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have hScaledSizeBound := mul_le_mul_of_nonneg_right (show norm2 y.center2 ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg hNormPos.le e1
  have auxiliary_structure_of_components := mul_sub_le_of_radius_bounds (S := ∑ v, norm2 (G v • p v).center2)
      (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (normOf_nonneg _) (Nat.cast_nonneg k) e1
        (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right hSumSizeLe hNormPos.le, mul_le_mul_of_nonneg_left hSmallAux hNormPos.le])
        (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.sharp_inequalities_and_all_degrees.1.auxiliary_structure_of_components C q m R s x f l
      (by have := un.weight.2.2.1; omega) hNNeZero
    wittAdditionPullback.pow_right lo).trans (show _ ≤ _ +
        (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left auxiliary_structure_of_components hMulLogQNonneg) errs))
  have hOneLeK : (1 : ℝ) ≤ k := by linarith
  have hMulHeightLe := mul_le_mul_of_nonneg_right hOneLeK h0
  have hActiveKeysTwist : L.S.ActiveKeysBounded (vectorJet C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (hyCond.smul 0)
    simp only [LocalExpansionData.localFiltrationValue, Nat.cast_zero, MetricCone.zero_smul2, IndexSet.center_zero, IndexSet.busemann_origin, mul_zero,
        sub_zero] at flat
    refine low ⟨hFinCond, hFinAux, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul hMulLogQLe
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans hNormBound) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left hHeightBound (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have hActiveKeysScaled : L.S.ActiveKeysBounded ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.defect_translate _ 0, A.D_smul_translate, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have pairwise_first_rows_independent := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (hBoxForLargeP _ (by linarith)) hActiveKeysTwist hActiveKeysScaled hScaledRepresentation
      (M.mono hStep18 le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at pairwise_first_rows_independent
  have total := hStageBase q y y' _ _ G exists_rounded_average m _ _ (5 * (L.U * L.ε)) 2 _
      (law ((m : ℝ≥0) • y) _ (fin.smul _) (hyCond.smul m)) rfl
    close' (fun v => by rw [hG, hAbsNLe, Nat.cast_pow]; exact controlled_approx_of_same_point v (eventually_sizeParams_of_large_radius v)) (by
      rw [hSumEqK, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) hOrderAgree
  rw [hSumEqK, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (pairing2 y.center2 y'.center2 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - norm2 y.center2 ^ 2 + 2 *
      (5 * (L.U * L.ε)) * norm2 y.center2) +
      (K + 2 : ℕ) * 2 * norm2 y.center2 ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ norm2 y.center2 by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * norm2 y.center2 ≤ k * (norm2 y.center2 * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith)
          (normOf_nonneg _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (normOf_nonneg _) e1) hOneLeK)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (vectorJet C s ((q : ℕ) ^ m)) ≤
      (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.transferCost + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket hMulLogQNonneg
    have b := mul_le_mul_of_nonneg_right hMulLogQLe (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.transferCost = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [LiftParameters.transferCost]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hHeightAux]
  obtain ⟨x, hxFirst, hxSecond2⟩ := finish L hN Z Z id _ _ (orderIndicator o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le hOneLeK) hFinCond height
    hScaledRepresentation (hBoxForLargeP _ le_rfl) hCoordFamily.1 hSelfDiscrepancy hIdCompat card (weights.trans hCastSumLeU)
  refine ⟨x, hxFirst, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hxSecond2

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
