/- Reading edition
Defines quantiles of antitone profiles with constant tails and uses their joint
distribution to establish integral additivity, a vanishing criterion and the
Cauchy–Schwarz inequality.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureMarginals

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.PartitionQuantiles

structure IsTailProfile (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def quantile (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem quantile_eq_of_superlevel_iff {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : quantile e h = a := by
  rw [quantile, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace IsTailProfile
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : IsTailProfile E e) (t : ℝ) : e t ≤ E :=
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem nonneg2 (p : IsTailProfile E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem total_nonneg2 (p : IsTailProfile E e) : 0 ≤ E := (p.nonneg2 0).trans (p.le 0)

theorem le_quantile_iff (p : IsTailProfile E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ quantile e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, controlled_approx_of_same_point⟩ := p.left (quantile e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (quantile e h) hε)
  exact (le_of_le_of_eq hs (controlled_approx_of_same_point s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem quantile_antitone_on (p : IsTailProfile E e) : AntitoneOn (quantile e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.le_quantile_iff h₁ _).2 (le.trans ((p.le_quantile_iff h₂ _).1 le_rfl))

theorem quantile_aemeasurable (p : IsTailProfile E e) : AEMeasurable (quantile e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.quantile_antitone_on

theorem finite_bddAbove (p : IsTailProfile E e) : ∃ C, ∀ h ∈ Ioc 0 E, |quantile e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.le_quantile_iff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.le_quantile_iff hh b).1 le).trans_eq (hb b le_rfl))

theorem integrable_on_quantile_mul (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    IntegrableOn (fun h => quantile e h * quantile e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.finite_bddAbove
  obtain ⟨C', hC'⟩ := p'.finite_bddAbove
  refine (integrable_const (C * C')).mono' (p.quantile_aemeasurable.mul p'.quantile_aemeasurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem interval_integrable_quantile_mul (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    IntervalIntegrable (fun h => quantile e h * quantile e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.total_nonneg2).2 (p.integrable_on_quantile_mul p')

def extendedGroupLaw (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (quantile e h, quantile e' h)

instance : IsFiniteMeasure (extendedGroupLaw E e e') := by unfold extendedGroupLaw; infer_instance

theorem joint_measure_upper_rectangle (p : IsTailProfile E e) (p' : IsTailProfile E e') (s t : ℝ) :
    (extendedGroupLaw E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have hMeasurableIciProd : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (quantile e h, quantile e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.le_quantile_iff hh s).1 h₁, (p'.le_quantile_iff hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.le_quantile_iff hh s).2 h₁, (p'.le_quantile_iff hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, extendedGroupLaw, Measure.map_apply_of_aemeasurable (p.quantile_aemeasurable.prodMk
      p'.quantile_aemeasurable) hMeasurableIciProd,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.nonneg2 s) (p'.nonneg2 t))]

theorem integrable_law_iff (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (extendedGroupLaw E e e') :=
  (integrable_map_measure (by fun_prop) (p.quantile_aemeasurable.prodMk p'.quantile_aemeasurable)).2 (p.integrable_on_quantile_mul p')

theorem integral_law_eq_integral_comp (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    ∫ z, z.1 * z.2 ∂extendedGroupLaw E e e' = ∫ h in (0 : ℝ)..E, quantile e h * quantile e' h := by
  rw [extendedGroupLaw, integral_map (p.quantile_aemeasurable.prodMk p'.quantile_aemeasurable) (by fun_prop),
    intervalIntegral.integral_of_le p.total_nonneg2]

theorem integral_quantile_mul_add_of_min_add (hProfileE : IsTailProfile E e) (pe' : IsTailProfile E e') (pf :
    IsTailProfile F f) (pf' : IsTailProfile F f')
    (hProfileG : IsTailProfile G g) (hProfileGPrime : IsTailProfile G g') (h : ∀ s t, min (g s) (g' t) =
        min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, quantile g h * quantile g' h =
      (∫ h in (0 : ℝ)..E, quantile e h * quantile e' h) + ∫ h in (0 : ℝ)..F, quantile f h * quantile f' h := by
  have sum : extendedGroupLaw G g g' = extendedGroupLaw E e e' + extendedGroupLaw F f f' :=
      Filtration2.measure_ext_Ici_prod_Ici fun s t => by
    rw [measureReal_add_apply, hProfileG.joint_measure_upper_rectangle hProfileGPrime,
        hProfileE.joint_measure_upper_rectangle pe', pf.joint_measure_upper_rectangle pf', h]
  rw [← hProfileG.integral_law_eq_integral_comp hProfileGPrime, ← hProfileE.integral_law_eq_integral_comp pe',
      ← pf.integral_law_eq_integral_comp pf', sum,
    integral_add_measure (hProfileE.integrable_law_iff pe') (pf.integrable_law_iff pf')]

theorem integral_quantile_sq_add (hProfileE : IsTailProfile E e) (pf : IsTailProfile F f) (hProfileG :
    IsTailProfile G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, quantile g h * quantile g h =
      (∫ h in (0 : ℝ)..E, quantile e h * quantile e h) + ∫ h in (0 : ℝ)..F, quantile f h * quantile f h := by
  refine integral_quantile_mul_add_of_min_add hProfileE hProfileE pf pf hProfileG hProfileG fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (hProfileG.anti st), min_eq_right (hProfileE.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (hProfileG.anti st), min_eq_left (hProfileE.anti st), min_eq_left (pf.anti st), h]

theorem profile_of_integral_quantile_sq_zero (p : IsTailProfile E e) (h : ∫ h in (0 : ℝ)..E, quantile e h * quantile e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.total_nonneg2, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.integrable_on_quantile_mul p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, quantile e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.nonneg2 t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.le_quantile_iff ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, controlled_approx_of_same_point⟩ := p.left t
    rw [← controlled_approx_of_same_point (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.nonneg2 _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.le_quantile_iff ⟨(p.nonneg2 _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem integral_sub_sq_eq (p : IsTailProfile E e) (p' : IsTailProfile E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * quantile e h - quantile e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, quantile e h * quantile e h) +
      (∫ h in (0 : ℝ)..E, quantile e' h * quantile e' h) - 2 * c * ∫ h in (0 : ℝ)..E, quantile e h * quantile e' h := by
  have i₁ := (p.interval_integrable_quantile_mul p).const_mul (c ^ 2)
  have i₂ := p'.interval_integrable_quantile_mul p'
  have i₃ := (p.interval_integrable_quantile_mul p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem integral_quantile_mul_sq_le (p : IsTailProfile E e) (p' : IsTailProfile E e') :
    (∫ h in (0 : ℝ)..E, quantile e h * quantile e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, quantile e h * quantile e h) * ∫ h in (0 : ℝ)..E, quantile e' h * quantile e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, quantile e h * quantile e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, quantile e h * quantile e' h) (c := ∫ h in (0 : ℝ)..E, quantile e' h * quantile e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * quantile e h - quantile e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.total_nonneg2 fun _ _ => sq_nonneg _
      rw [p.integral_sub_sq_eq p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end IsTailProfile
end AuxiliaryTheory.PartitionQuantiles
