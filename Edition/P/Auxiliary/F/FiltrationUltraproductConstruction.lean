/- Reading edition
Constructs unique ultraproduct filtrations from uniformly approximable families using left
limits of coordinate steps and proves convergence of joint integrals for continuous
functions of quadratic growth.
-/

module

public import P.Auxiliary.U.UniformFiltrationTruncation
public import P.Auxiliary.F.FiltrationCriterionFromMeasureTails

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.FiltrationUltraproduct
universe u
open MetricCone Filtration2

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem prod_norm_sq_le_sum_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]

theorem sq_add_sq_le_two_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith

theorem integrable_norm_sq_jointMeasure (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (jointMeasure x y) :=
  ((memLp_fst_jointMeasure x y).integrable_sq.add (memLp_snd_jointMeasure x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (prod_norm_sq_le_sum_sq p))

theorem joint_tail_le_truncation_errors (x y : Filtration2 L) (A : ℝ≥0) :
    ∫ p, reductionDefect A p ∂jointMeasure x y ≤ dist x (x.truncate2 A) ^ 2 + dist y (y.truncate2 A) ^ 2 := by
  have cont := continuous_squaredExcess (E := ℝ) A
  have hSquaredExcessXIntegrable := integrable_squaredExcess (integrable_norm_sq_distribution x) A
  have hSquaredExcessYIntegrable := integrable_squaredExcess (integrable_norm_sq_distribution y) A
  rw [dist_sq_truncate_eq_integral, dist_sq_truncate_eq_integral]
  rw [← map_fst_jointMeasure x y] at hSquaredExcessXIntegrable ⊢
  rw [← map_snd_jointMeasure x y] at hSquaredExcessYIntegrable ⊢
  have hMeasFst := hSquaredExcessXIntegrable.comp_measurable measurable_fst
  have hMeasSnd := hSquaredExcessYIntegrable.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (integrable_squaredExcess (integrable_norm_sq_jointMeasure x y) A) (hMeasFst.add hMeasSnd) fun p => ?_).trans_eq
    (integral_add hMeasFst hMeasSnd)
  simp only [reductionDefect, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraLimit 𝒰 L N) {x y : ∀ i, Filtration2 (L i)}

theorem uniformlyApproximableAlong.exists_joint_tail_bound (hx : uniformlyApproximableAlong 𝒰 x) (hy :
    uniformlyApproximableAlong 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, reductionDefect A p ∂jointMeasure (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.pair2 hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (joint_tail_le_truncation_errors _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]

def forwardStep (x : ∀ i, Filtration2 (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def leftLimitStep (x : ∀ i, Filtration2 (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, forwardStep U x b

theorem antitone_forwardStep (x : ∀ i, Filtration2 (L i)) : Antitone (forwardStep U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h

theorem antitone_leftLimitStep (x : ∀ i, Filtration2 (L i)) : Antitone (leftLimitStep U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)

theorem leftLimitStep_le_forwardStep (x : ∀ i, Filtration2 (L i)) {a b : ℝ} (h : b < a) : leftLimitStep U x a ≤ forwardStep U x b :=
  biInf_le _ (mem_Iio.2 h)

theorem tendsto_jointMeasure_Ici_prod (x y : ∀ i, Filtration2 (L i)) (a b : ℝ) :
    Tendsto (fun i => (jointMeasure (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (forwardStep U x a ⊓ forwardStep U y b))) := by
  simp only [jointMeasure_Ici_prod_Ici, forwardStep, ← map_inf U.cls]
  exact U.tendsto_val_of_dist_tendsto_zero _

theorem limit_measure_Ici_prod_eq {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h : WeaklyConverges (fun i => jointMeasure (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (leftLimitStep U x a ⊓ leftLimitStep U y b) := by
  have pos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have hSubInvMonotone : ∀ c : ℝ, Monotone fun n : ℕ => c - 1 / ((n : ℝ) + 1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step : ∀ {a b a' b' : ℝ}, a' < a → b' < b → val (forwardStep U x a ⊓ forwardStep U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (forwardStep U x a' ⊓ forwardStep U y b') := fun {a b a' b'} ha hb => by
    have sub : Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.closed_open_measure_limit_bounds (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendsto_jointMeasure_Ici_prod U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendsto_jointMeasure_Ici_prod U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := CompleteValuedLattice.tendsto_val_iInf (a := fun n : ℕ => forwardStep U x (a - 1 / (n + 1)) ⊓
      forwardStep U y (b - 1 / (n + 1)))
      fun m n hmn => inf_le_inf (antitone_forwardStep U x (hSubInvMonotone a hmn)) (antitone_forwardStep U y (hSubInvMonotone b hmn))
    rw [iInf_inf_eq, ← iInf_Iio_eq_iInf_seq (antitone_forwardStep U x), ← iInf_Iio_eq_iInf_seq (antitone_forwardStep U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (hSubInvMonotone a hmn)) (Ici_subset_Ici.2 (hSubInvMonotone b hmn))) ⟨0,
          measure_ne_top _ _⟩
    have meet : ∀ c : ℝ, ⋂ n : ℕ, Ici (c - 1 / ((n : ℝ) + 1)) = Ici c := fun c =>
      (iInf_Iio_eq_iInf_seq (s := fun c : ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (ValuedLattice.val_mono (inf_le_inf (leftLimitStep_le_forwardStep U x h₂)
        (leftLimitStep_le_forwardStep U y h₄))).trans (step h₁ h₃).1

include U in
theorem exists_joint_limit_integrable_sq (hx : uniformlyApproximableAlong 𝒰 x) (hy : uniformlyApproximableAlong 𝒰 y) :
    ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    WeaklyConverges (fun i => jointMeasure (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.exists_joint_tail_bound hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂jointMeasure (x i) (y i) ≤ 2 * A ^ 2 * C + 2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := secondMoment_le_add_squaredExcess (integrable_norm_sq_jointMeasure (x i) (y i)) A
    rw [jointMeasure_univ] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := exists_weak_ultralimit_of_moment_le 𝒰 (fun i => jointMeasure (x i) (y i)) (fun i =>
      integrable_norm_sq_jointMeasure _ _)
    (hC.mono fun i hi => (jointMeasure_univ _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.integrable_and_integral_le_of_nonneg (by fun_prop) (fun p => sq_nonneg _)
    (fun i => integrable_norm_sq_jointMeasure _ _) hM).1⟩

theorem isFiltration_leftLimitStep (hx : uniformlyApproximableAlong 𝒰 x) : IsFiltration (leftLimitStep U x) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_joint_limit_integrable_sq U hx hx
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine isFiltration_of_measure_tail (antitone_leftLimitStep U x) (iInf_Iio_eq_iInf_Iio_Iio _) (μ :=
      γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (leftLimitStep U x a), ← limit_measure_Ici_prod_eq U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, jointMeasure_univ, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendsto_mass
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_of_quadratic_growth int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (sq_add_sq_le_two_norm_sq p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]

structure isUltraproductFiltration (x : ∀ i, Filtration2 (L i)) (z : Filtration2 N) : Prop where
  hNonzero14 : uniformlyApproximableAlong 𝒰 x
  step : ∀ a, z.step a = leftLimitStep U x a

theorem exists_ultraproduct_filtration (hx : uniformlyApproximableAlong 𝒰 x) : ∃ z, isUltraproductFiltration U x z :=
    ⟨.of_dist_le2 _ (isFiltration_leftLimitStep U hx), hx, fun _ => rfl⟩

variable {U} {z w : Filtration2 N}

theorem isUltraproductFiltration.unique2 (h : isUltraproductFiltration U x z) (h' : isUltraproductFiltration U x w) : z = w :=
  Filtration2.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem isUltraproductFiltration.tendsto_integral_jointMeasure (hx : isUltraproductFiltration U x z) (hy :
    isUltraproductFiltration U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂jointMeasure (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂jointMeasure z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := exists_joint_limit_integrable_sq U hx.hNonzero14 hy.hNonzero14
  have hCNonneg : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [jointMeasure_unique z w fun a b => by rw [limit_measure_Ici_prod_eq U hγ, hx.step, hy.step]]
  refine hγ.tendsto_integral_of_quadratic_growth (fun i => integrable_norm_sq_jointMeasure _ _) int
      (hx.hNonzero14.exists_joint_tail_bound hy.hNonzero14) hf (K := 2 * C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (sq_add_sq_le_two_norm_sq p) hCNonneg]

end AuxiliaryTheory.FiltrationUltraproduct
