/- Reading edition
Proves lattice compatibility and valuation limits for prime reductions of submodule
sequences, then deduces step approximation and continuity of limiting filtration
valuations under Gaussian laws.
-/

module

public import P.Auxiliary.L.LocalRelativeDefectAndLimitBounds
public import P.Auxiliary.P.PrimeReductionApproximationAndLimits
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.G.GaussianPairContinuityAndCovariance
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.C.ClosedSublatticesOfFiltrationSteps

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}
variable {V V' : S.ResidueSubspaceFamily} {w : S.PrimeFiltrationFamily}

private theorem val_red (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.dim_red P U

private theorem val_red_sup_sub_le (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.Generated U) (h' : S.A.Generated U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.localJoinDefect P U U' := by
  have fin := ArithmeticModel.extendedLocalDefect_ne_top P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (ArithmeticModel.generated_direct_sum h h'))
  have cast : ∀ (K : Type) [CommRing K],
      intMatrixCast K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.red_shift_bounds P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (ArithmeticModel.blockSum2 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FiniteRankModel.rel_toReal_eq_dim_sub le, ← ArithmeticModel.localDefect_eq_toReal,
      ← ArithmeticModel.joinDefect_eq_localDefect] at bound
  simpa only [ArithmeticModel.blockSum2, cast, S.A.red_add, SubmoduleModel.Sub.map_blockSum_fromCols,
      SubmoduleModel.Sub.map_one2, FiniteRankModel.val_eq_dim] using bound

theorem dist_red_sup_inf_le (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.Generated U) (h' : S.A.Generated U') :
    dist2 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.localJoinDefect P U U' ∧
    dist2 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.localJoinDefect P U U' := by
  have bound := val_red_sup_sub_le P h h'
  rw [valDist_comm, valDist_of_le ((S.A.red P).mono.le_map_sup U U'), valDist_of_le ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf2 U U'
  have below := val_sup_add_val_inf2 (S.A.red P U) (S.A.red P U')
  simp only [val_red] at bound below ⊢
  linarith

private theorem AdmissibleSubspaceSequence.sum_defect_mul_log_le (h : S.AdmissibleSubspaceSequence T) (h' :
    S.AdmissibleSubspaceSequence T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.localJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendsto_normalized_join_defect h').eventually_le_const (lt_add_one _),
      FiltrationApproximation.eventually_one_le_lam S, FiltrationApproximation.eventually_one_le_J R,
    R.hU S.eventualGrowthBound, (R.hIndexJ.mono_left R.hU).eventually_ge_atTop (S.joinDefect T T' +
        1)] with i hi one hIndexJ range hundred_le_lam s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le hIndexJ (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.localJoinDefect P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.localJoinDefect P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.joinDefect T T' + 1) * (S.lam i * R.J i) := (sum_log_mul_defect_le_tsum (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hIndexJ (by norm_num)

private theorem AdmissibleSubspaceSequence.tendsto_defect_zero (h : S.AdmissibleSubspaceSequence T) (h' :
    S.AdmissibleSubspaceSequence T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.localJoinDefect p.2 (T p.1) (T' p.1)) R.indexedPrimeFilter (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.localJoinDefect P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.hIndexJ.mono_left R.hU).comp R.tendsto_fst_primesFilter)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.eventually_primes_le_inv_sq _ (.of_forall nonneg) (h.sum_defect_mul_log_le h')) (tendsto_const_nhds.div_atTop top)

private theorem dist_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    dist2 (a ⊔ a') (b ⊔ b') ≤ dist2 a b + dist2 a' b' := by
  have right := valDist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), valDist_sup_le a b a']

private theorem dist_inf_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    dist2 (a ⊓ a') (b ⊓ b') ≤ dist2 a b + dist2 a' b' := by
  have right := valDist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), valDist_inf_le a b a']

theorem RepresentsReduction.sup2 (h : S.RepresentsReduction T V) (h' : S.RepresentsReduction T' V') :
    S.RepresentsReduction (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.sup2 h'.tm, squeeze_zero (fun _ => valDist_nonneg _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_defect_zero h'.tm).add (h.controlled_approx_of_same_point.add h'.controlled_approx_of_same_point))⟩
  exact (valDist_triangle _ _ _).trans
    (add_le_add (dist_red_sup_inf_le p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (dist_sup_le_add _ _ _ _))

theorem RepresentsReduction.inf2 (h : S.RepresentsReduction T V) (h' : S.RepresentsReduction T' V') :
    S.RepresentsReduction (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.inf2 h'.tm, squeeze_zero (fun _ => valDist_nonneg _ _) (fun p => ?_)
    (by simpa using (h.tm.tendsto_defect_zero h'.tm).add (h.controlled_approx_of_same_point.add h'.controlled_approx_of_same_point))⟩
  exact (valDist_triangle _ _ _).trans
    (add_le_add (dist_red_sup_inf_le p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (dist_inf_le_add _ _ _ _))

private theorem tendsto_val_red (T : S.SubmoduleSequence) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.indexedPrimeFilter (𝓝 (val (S.weightLevelSet T))) :=
  ((S.latticeUltralimit.tendsto_val_of_dist_tendsto_zero T).comp R.tendsto_fst_primesFilter).congr fun p => (val_red p.2 _).symm

private theorem RepresentsReduction.tendsto_val_of_dist_tendsto_zero (h : S.RepresentsReduction T V) : Tendsto (fun p =>
    val (V p)) R.indexedPrimeFilter (𝓝 (val (S.weightLevelSet T))) :=
  (tendsto_val_red T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ =>
      abs_val_sub_le_valDist _ _) h.controlled_approx_of_same_point)

theorem RepresentsReduction.tendsto_rel (h : S.RepresentsReduction T V) (h' : S.RepresentsReduction T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.indexedPrimeFilter (𝓝 (rel (S.weightLevelSet T) (S.weightLevelSet T'))) := by
  simp only [rel_eq_val_sup_sub, ← class_sup]
  exact (h.sup2 h').tendsto_val_of_dist_tendsto_zero.sub h'.tendsto_val_of_dist_tendsto_zero

private theorem eventually_lam_pos : ∀ᶠ p in R.indexedPrimeFilter, (0 : ℝ) < S.lam p.1 :=
  R.tendsto_fst_primesFilter.eventually ((FiltrationApproximation.tendsto_lambda_atTop S).eventually_gt_atTop 0)

private theorem tendsto_mul_lam_div_lam (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((FiltrationApproximation.tendsto_lambda_atTop S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem ControlledApprox.tendsto_rel_zero {w' : S.PrimeFiltrationFamily} (e : S.ControlledApprox w w')
    {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.indexedPrimeFilter (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.indexedPrimeFilter (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.indexedPrimeFilter (𝓝 0) := by
  have hSubTendsto := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div hSubTendsto (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => rel_nonneg _ _) ?_ lim
  filter_upwards [hSubTendsto.eventually_const_lt (sub_pos.2 lt), eventually_lam_pos (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have hPointwiseEstimate := Filtration2.sq_mul_rel_le_dist_sq (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at hPointwiseEstimate
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section ExtremalProfileBounds
variable (h : S.IntegralChangeOfBasis x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.indexedPrimeFilter (𝓝 β))
include h hb

private theorem IntegralChangeOfBasis.tendsto_rel_red_step_zero (lt : β < γ) (hT : S.weightLevelSet T ≤ (S.copyIndex x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.indexedPrimeFilter (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.latticeUltralimit.class_le_iff_tendsto_rel_zero.1 (hT.trans
      (DegreeCompatible.copy_step_le_of_limit_lt hy (tendsto_mul_lam_div_lam c) high))).comp R.tendsto_fst_primesFilter
  have second := ControlledApprox.tendsto_rel_zero e ((tendsto_mul_lam_div_lam c).comp R.tendsto_fst_primesFilter) hb low
  refine squeeze_zero (fun _ => rel_nonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_triangle _ _ _).trans (add_le_add (rel_map_le (S.A.red p.2).mono (val_red p.2) _ _) le_rfl)

private theorem IntegralChangeOfBasis.tendsto_rel_step_red_zero (lt : γ < β) (hT : (S.copyIndex x).step γ ≤ S.weightLevelSet T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.indexedPrimeFilter (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := ControlledApprox.tendsto_rel_zero (ControlledApprox.symm e) hb ((tendsto_mul_lam_div_lam γ).comp
      R.tendsto_fst_primesFilter) lt
  have second := (S.latticeUltralimit.class_le_iff_tendsto_rel_zero.1 ((DegreeCompatible.scaled_step_le_class_of_lt hy
      (tendsto_mul_lam_div_lam γ) le_rfl).trans hT)).comp R.tendsto_fst_primesFilter
  refine squeeze_zero (fun _ => rel_nonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (rel_triangle _ _ _).trans (add_le_add le_rfl (rel_map_le (S.A.red p.2).mono (val_red p.2) _ _))

private theorem IntegralChangeOfBasis.val_step_le_of_tendsto2 (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.indexedPrimeFilter (𝓝 G)) : val ((S.copyIndex x).step γ) ≤ G := by
  have lim := hG.add (h.tendsto_rel_red_step_zero hb lt (S.class_representative _).le)
  rw [add_zero] at lim
  rw [← S.class_representative ((S.copyIndex x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendsto_val_red _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((val_sub_eq_rel_sub _ _).trans_le (sub_le_self _ (rel_nonneg _ _)))

private theorem IntegralChangeOfBasis.le_val_step_of_tendsto (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.indexedPrimeFilter (𝓝 G)) : G ≤ val ((S.copyIndex x).step γ) := by
  have lim := (tendsto_val_red (S.outputMatrix ((S.copyIndex x).step γ))).add (h.tendsto_rel_step_red_zero hb lt
      (S.class_representative _).ge)
  rw [add_zero, S.class_representative] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((val_sub_eq_rel_sub _ _).trans_le (sub_le_self _ (rel_nonneg _ _)))

end ExtremalProfileBounds

private theorem eventually_rel_red_add_lt {ε : ℝ} (h : rel (S.weightLevelSet T) (S.weightLevelSet T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.indexedPrimeFilter (𝓝 0)) :
    ∀ᶠ p in R.indexedPrimeFilter, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.latticeUltralimit.tendsto_rel T T').comp R.tendsto_fst_primesFilter).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (rel_map_le (S.A.red p.2).mono (val_red p.2) _ _) le_rfl).trans_lt hp

theorem IntegralChangeOfBasis.approx_step_of_continuousAt (h : S.IntegralChangeOfBasis x w) {β : ℝ} (hc :
    ContinuousAt (fun c => val ((S.copyIndex x).step c)) β) (hT : S.AdmissibleSubspaceSequence T)
    (e : S.weightLevelSet T = (S.copyIndex x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.indexedPrimeFilter (𝓝 β)) :
    S.RepresentsReduction T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.copyIndex x).step c) ((S.copyIndex x).step a) =
      val ((S.copyIndex x).step c) - val ((S.copyIndex x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.copyIndex x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [valDist_eq_rel_add_rel]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (rel_nonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (rel_nonneg _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, controlled_approx_of_same_point, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.weightLevelSet T) (S.weightLevelSet (S.outputMatrix ((S.copyIndex x).step γ))) < ε := by
      rw [e, S.class_representative, drop (le_of_lt lt)]
      linarith
    filter_upwards [eventually_rel_red_add_lt small (h.tendsto_rel_red_step_zero hb lt (S.class_representative _).le)] with p hp
    exact (rel_triangle _ _ _).trans_lt hp
  ·
    obtain ⟨γ, controlled_approx_of_same_point, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.weightLevelSet (S.outputMatrix ((S.copyIndex x).step γ))) (S.weightLevelSet T) < ε := by
      rw [e, S.class_representative, drop (le_of_lt lt)]
      linarith
    filter_upwards [eventually_rel_red_add_lt small (h.tendsto_rel_step_red_zero hb lt (S.class_representative _).ge)] with p hp
    exact (rel_triangle _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem val_step_mul_of_gaussian {L : Type*} [CompleteValuedLattice L] {y : Filtration2 L} {d t : ℝ} (pos : 0 < t)
    (law : y.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = scaledGaussianTail (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← Filtration2.distribution_Ici, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, scaledGaussianTail]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem IntegralChangeOfBasis.continuous_val_step_of_gaussian (h : S.IntegralChangeOfBasis x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.indexedPrimeFilter, (w p).extendedGroupLaw = ProbabilityTheory.gaussianReal 0 (MetricCone.norm2 (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.copyIndex x).step c) := by
  have ne : norm2 x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (scaledGaussianTail (norm2 x)) := continuous_iff_continuousAt.2 fun c =>
    (BinaryToPair.continuous_at_scaled_gaussian_tail ne c).comp (f := fun c => (norm2 x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.indexedPrimeFilter (𝓝 c) :=
    fun c => (tendsto_mul_lam_div_lam c).comp R.tendsto_fst_primesFilter
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.indexedPrimeFilter (𝓝 (scaledGaussianTail
      (norm2 x) c)) := fun c => by
    refine ((BinaryToPair.continuous_at_scaled_gaussian_tail ne c).tendsto.comp (h.tendsto_scaled_norm.prodMk_nhds
        tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, eventually_lam_pos (S := S)] with p law pos
    exact (val_step_mul_of_gaussian pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.le_val_step_of_tendsto (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.val_step_le_of_tendsto2 (level c) hc (lim c)

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
