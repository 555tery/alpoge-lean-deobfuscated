/- Reading edition
Proves the embedding-integral norm is linear-compatible, conjugation-symmetric and a
continuous homogeneous gauge, using elementary power inequalities, measurability of fibre
sums and countability of degenerate values.
-/

import P.SurfaceInequalities.A.ArithmeticCurveInputPropositions

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open Module NumberField SmoothCurveData MeasureTheory Filter Topology Polynomial IntermediateField
open scoped ENNReal NNReal

namespace PeriodGaugeProperties

theorem add_rpow_le_weighted_sum (a b η : ℝ≥0) (hη : 0 < η) {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (1 + η) ^ p * a ^ p + (1 + η⁻¹) ^ p * b ^ p := by
  rw [← NNReal.mul_rpow, ← NNReal.mul_rpow, one_add_mul, one_add_mul]
  rcases le_total b (η * a) with h | h
  · exact le_add_right (NNReal.rpow_le_rpow (by gcongr) hp)
  · exact le_add_left (NNReal.rpow_le_rpow (add_comm a b ▸ add_le_add le_rfl ((le_inv_mul_iff₀ hη).2 h)) hp)

theorem nnnorm_sum_mul_rpow_le {n : ℕ} (e z : Fin n → ℂ) {p : ℝ} (hp : 0 < p) :
    ‖∑ j, e j * z j‖₊ ^ p ≤ (n * ‖e‖₊) ^ p * ∑ j, ‖z j‖₊ ^ p := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · simp [hp.ne']
  obtain ⟨l, hl⟩ := Finite.exists_max fun j => ‖z j‖₊
  refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum (f := fun j => ‖z j‖₊ ^ p) (fun _ _ => by positivity)
    (Finset.mem_univ l)) _)
  rw [← NNReal.mul_rpow]
  refine NNReal.rpow_le_rpow ((nnnorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖e‖₊ * ‖z l‖₊) fun j _ =>
    (nnnorm_mul_le _ _).trans (mul_le_mul' (nnnorm_le_pi_nnnorm e j) (hl j))).trans_eq ?_)) hp.le
  simp [mul_assoc]

theorem continuous_of_weighted_rpow_bound {n : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞} {p : ℝ} (hp : 0 < p) {I : ℝ≥0} (h : ∀ η : ℝ≥0, 0 < η → ∀ c c',
    N c' ≤ ((1 + η) ^ p : ℝ≥0) * N c + ((1 + η⁻¹) ^ p * (n * ‖c' - c‖₊) ^ p * I : ℝ≥0)) : Continuous N := by
  have key : ∀ (c : Fin n → ℂ) (a b : ℝ≥0∞), a < b → ∃ η : ℝ≥0, 0 < η ∧ ∀ᶠ c' in 𝓝 c,
      ((1 + η) ^ p : ℝ≥0) * a + ((1 + η⁻¹) ^ p * (n * ‖c' - c‖₊) ^ p * I : ℝ≥0) < b := fun c a b hab => by
    lift a to ℝ≥0 using hab.ne_top
    have cp := NNReal.continuous_rpow_const hp.le
    have h1 : Continuous fun η : ℝ≥0 => (((1 + η) ^ p * a : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp ((cp.comp (continuous_const.add continuous_id)).mul continuous_const)
    obtain ⟨η, h2, h3⟩ := (((h1.tendsto 0).eventually (gt_mem_nhds (a := b) (by simpa using hab))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin |>.exists
    have h4 : Continuous fun c' : Fin n → ℂ =>
        (((1 + η) ^ p * a + (1 + η⁻¹) ^ p * (n * ‖c' - c‖₊) ^ p * I : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (continuous_const.add ((continuous_const.mul (cp.comp
        (continuous_const.mul (continuous_id.sub continuous_const).nnnorm))).mul continuous_const))
    exact ⟨η, h3, (h4.tendsto c).eventually (gt_mem_nhds (a := b) (by simpa [hp.ne'] using h2))⟩
  refine continuous_iff_continuousAt.2 fun c => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨η, h1, h2⟩ := key c _ _ ha
    refine h2.mono fun c' h3 => lt_of_not_ge fun h4 => h3.not_ge ((h η h1 c' c).trans ?_)
    rw [← nnnorm_neg, neg_sub]
    gcongr
  · obtain ⟨η, h1, h2⟩ := key c _ _ ha
    exact h2.mono fun c' h3 => (h η h1 c c').trans_lt h3

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {σ : E →+* ℂ} {t : K} {n : ℕ}

theorem measurable_tsum_embedding_fibre (k : CurveFoundationInputs) (hK : IsFunctionField2 E K) (ht : Transcendental E t) (s : Fin n → K)
    {Φ : (Fin n → ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun T => ∑' χ : {χ : embeddingsOver K σ // χ.1 t = T}, Φ fun j => χ.1.1 (s j) := by
  have := (k.separable2 E K hK.1).1 t ht
  obtain ⟨y, hy⟩ := Field.exists_primitive_element E⟮t⟯ K
  have h1 : ∀ u ∈ E⟮t, y⟯, ∃ R : ℂ × ℂ → ℂ, Measurable R ∧ ∀ χ : embeddingsOver K σ, χ.1 u = R (χ.1 t, χ.1 y) := fun u hu => by
    induction hu using adjoin_induction with
    | mem x hx =>
      obtain rfl | rfl := hx
      exacts [⟨_, measurable_fst, fun _ => rfl⟩, ⟨_, measurable_snd, fun _ => rfl⟩]
    | algebraMap x => exact ⟨fun _ => σ x, measurable_const, fun χ => RingHom.congr_fun χ.2 x⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨R, r, ha⟩, R', r', hb⟩ := And.intro ha hb
      exact ⟨_, r.add r', fun χ => by rw [map_add, ha, hb]; rfl⟩
    | inv a _ ha =>
      obtain ⟨R, r, ha⟩ := ha
      exact ⟨_, r.inv, fun χ => by rw [map_inv₀, ha]; rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨⟨R, r, ha⟩, R', r', hb⟩ := And.intro ha hb
      exact ⟨_, r.mul r', fun χ => by rw [map_mul, ha, hb]; rfl⟩
  choose R r hR using fun j => h1 (s j) (by rw [← adjoin_simple_adjoin_simple, hy]; trivial)
  obtain ⟨M, f, f', h, e, h2, h3⟩ := k.exists_local_sheets_of_covering E K hK σ t t y 1 ht one_ne_zero (one_smul _ _).symm
  classical
  have h4 : ∀ l, Measurable ((M l).indicator fun T => Φ fun j => R j (T, (M l).piecewise (h l) 0 T)) := fun l =>
    (hΦ.comp (Measurable.of_eval fun j => (r j).comp (measurable_id.prodMk
      ((h2 l).2.2.1.measurable_piecewise continuousOn_const (h2 l).1)))).indicator (h2 l).1
  convert Measurable.tsum (L := .unconditional ℕ) h4 using 2 with T
  let g : {χ : embeddingsOver K σ // χ.1 t = T} → ℕ := fun χ => (e χ.1).1
  have g1 : ∀ χ, T ∈ M (g χ) := fun χ => χ.2.symm.trans (h3 χ.1).1 ▸ (e χ.1).2.2
  have g2 : ∀ χ : {χ : embeddingsOver K σ // χ.1 t = T}, e χ.1 = ⟨g χ, T, g1 χ⟩ := fun χ =>
    Sigma.ext rfl (heq_of_eq (Subtype.ext ((h3 χ.1).1.symm.trans χ.2)))
  rw [← Function.Injective.tsum_eq (g := g) (fun a b hab => Subtype.ext (e.injective (by
    rw [g2, g2]; exact Sigma.subtype_ext hab rfl))) fun l hl => ⟨⟨e.symm ⟨l, T, Set.mem_of_indicator_ne_zero hl⟩, by
      rw [(h3 _).1, e.apply_symm_apply]⟩, congrArg Sigma.fst (e.apply_symm_apply _)⟩]
  refine tsum_congr fun χ => ?_
  simp only [Set.indicator_of_mem (g1 χ), Set.piecewise_eq_of_mem _ _ _ (g1 χ), hR, χ.2, (h3 χ.1).2.2.2,
    ← (h3 χ.1).1, g]

theorem countable_fibres_vanishing_combination (k : CurveFoundationInputs) (hK : IsFunctionField2 E K) (ht : Transcendental E t) {s : Fin n → K}
    (hs : LinearIndependent E s) {c : Fin n → ℂ} (hc : c ≠ 0) :
    {T | ∀ χ : embeddingsOver K σ, χ.1 t = T → ∑ j, c j * χ.1 (s j) = 0}.Countable := by
  classical
  have := (k.separable2 E K hK.1).1 t ht
  let _ := σ.toAlgebra
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 hc
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero E hj
  have u0 : ∑ j, l (c j) • s j ≠ 0 := fun e => hl (Fintype.linearIndependent_iff.1 hs _ e j₀)
  set u := ∑ j, l (c j) • s j with hu
  have h1 : ∀ r : E⟮t⟯, ∃ a b : E[X], aeval t b ≠ 0 ∧ aeval t a = r * aeval t b := fun r => by
    obtain ⟨a, b, e⟩ := (mem_adjoin_simple_iff E r.1).1 r.2
    by_cases h : aeval t b = 0
    · exact ⟨0, 1, by simp, by simp [e, h]⟩
    · exact ⟨a, b, h, by rw [e, div_mul_cancel₀ _ h]⟩
  choose a b prodB hab using fun j => h1 (Algebra.trace E⟮t⟯ K (s j * u⁻¹))
  have h2 : ∀ j, aeval t (a j * ∏ i ∈ Finset.univ.erase j, b i) =
      Algebra.trace E⟮t⟯ K (s j * u⁻¹) * ∏ i, aeval t (b i) := fun j => by
    rw [map_mul, hab, map_prod, mul_assoc, Finset.mul_prod_erase _ (fun i => aeval t (b i)) (Finset.mem_univ j)]
  obtain ⟨p, hp⟩ : ∃ p : Fin n → E[X], ∀ j, aeval t (p j) = Algebra.trace E⟮t⟯ K (s j * u⁻¹) * ∏ i, aeval t (b i) :=
    ⟨_, h2⟩
  have P0 : ∑ j, C (c j) * (p j).map σ ≠ 0 := fun e => by
    have h3 : ∑ j, l (c j) • p j = 0 := Polynomial.ext fun i => by
      have := congrArg (fun q => l (coeff q i)) e
      simp only [finsetSum_coeff, coeff_C_mul, coeff_map, map_sum, coeff_zero, map_zero] at this
      rw [finsetSum_coeff, coeff_zero, ← this]
      exact Finset.sum_congr rfl fun j _ => by
        rw [coeff_smul, smul_eq_mul, mul_comm, mul_comm (c j), ← smul_eq_mul, ← map_smul]; rfl
    have h4 := congrArg (aeval t) h3
    simp only [map_sum, map_smul, hp, map_zero, ← smul_mul_assoc, ← Finset.sum_mul] at h4
    have h5 : ∑ j, l (c j) • Algebra.trace E⟮t⟯ K (s j * u⁻¹) = 0 := Subtype.ext (by
      simpa using (mul_eq_zero.1 h4).resolve_right (Finset.prod_ne_zero_iff.2 fun i _ => prodB i))
    simp only [← LinearMap.map_smul_of_tower, ← map_sum, ← smul_mul_assoc, ← Finset.sum_mul] at h5
    rw [← hu, mul_inv_cancel₀ u0, ← map_one (algebraMap E⟮t⟯ K), Algebra.trace_algebraMap] at h5
    simp [finrank_pos.ne'] at h5
  have : Countable E := (finBasis ℚ E).equivFun.injective.countable
  refine ((Algebraic.countable E ℂ).union (finite_setOfPred_isRoot P0).countable).mono fun T hT => ?_
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨ψ, chart_first_theta_coord, chart_second_theta_coord⟩ := k.embed E K E ℂ (.id E) t T ht inferInstance h
  let _ := (ψ.comp (algebraMap E⟮t⟯ K)).toAlgebra
  have h6 : ∀ j, ((p j).map σ).eval T = (∑ χ : K →ₐ[E⟮t⟯] ℂ, χ (s j * u⁻¹)) * ψ (∏ i, aeval t (b i)) := fun j => by
    rw [← trace_eq_sum_embeddings, eval_map, ← chart_second_theta_coord, ← show ψ.comp (algebraMap E K) = σ from chart_first_theta_coord, ← hom_eval₂,
      ← aeval_def, hp, map_mul]
    rfl
  simp only [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, eval_mul, eval_C, h6, ← mul_assoc, ← Finset.sum_mul,
    Finset.mul_sum, map_mul]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun χ _ => ?_, zero_mul]
  rw [← Finset.sum_mul]
  exact mul_eq_zero_of_left (hT ⟨χ.toRingHom, RingHom.ext fun x => (χ.commutes (algebraMap E _ x)).trans
    (RingHom.congr_fun chart_first_theta_coord x)⟩ ((χ.commutes (AdjoinSimple.gen E t)).trans chart_second_theta_coord)) _

end PeriodGaugeProperties
open PeriodGaugeProperties

theorem PeriodGaugeProperties : EstimatesOfSchemeInputs := by
  intro k E K _ _ _ _ hK d t m ht _ _ hm σ n s
  have hp : (0 : ℝ) < 2 / m := by positivity
  refine ⟨fun c => lintegral_congr fun T => tsum_congr fun χ => ?_, fun c => ?_, fun hs hf => ?_⟩
  · simp only [map_sum, Algebra.smul_def, map_mul, ← RingHom.congr_fun χ.1.2, RingHom.comp_apply]
  · rw [embeddingNormIntegral, ← Complex.conjLIE.measurePreserving.lintegral_comp_emb
      Complex.conjLIE.toHomeomorph.measurableEmbedding]
    refine lintegral_congr fun T => ((Equiv.tsum_eq (γ := {χ : embeddingsOver K σ // χ.1 t = T})
      ⟨fun χ => ⟨⟨star χ.1.1, RingHom.ext fun x => congrArg star (RingHom.congr_fun χ.1.2 x)⟩, congrArg star χ.2⟩,
        fun χ => ⟨⟨star χ.1.1, RingHom.ext fun x => (congrArg star (RingHom.congr_fun χ.1.2 x)).trans (star_star _)⟩,
          (congrArg star χ.2).trans (star_star _)⟩, fun χ => Subtype.ext (Subtype.ext (star_star _)),
        fun χ => Subtype.ext (Subtype.ext (star_star _))⟩ _).symm.trans (tsum_congr fun χ => ?_))
    rw [enorm_eq_nnnorm (∑ j, c j * χ.1.1 (s j)), ← nnnorm_star (∑ j, c j * χ.1.1 (s j)), star_sum]
    simp only [star_mul']
    rfl
  have hMeetEq : ∀ c : Fin n → ℂ, Measurable fun T => ∑' χ : {χ : embeddingsOver K σ // χ.1 t = T},
      ‖∑ j, c j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ) := fun c =>
    measurable_tsum_embedding_fibre k hK ht s (Φ := fun z => ‖∑ j, c j * z j‖ₑ ^ (2 / m : ℝ)) (by fun_prop)
  have hMeasurableSum : ∀ j, Measurable fun T => ∑' χ : {χ : embeddingsOver K σ // χ.1 t = T}, ‖χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ) := fun j =>
    measurable_tsum_embedding_fibre k hK ht s (Φ := fun z => ‖z j‖ₑ ^ (2 / m : ℝ)) (by fun_prop)
  obtain ⟨I, hI⟩ := show ∃ I : ℝ≥0, I = ∑ j, embeddingMass σ m (s j) t from
    ⟨_, ENNReal.coe_toNNReal (ENNReal.sum_lt_top.2 fun j _ => hf j).ne⟩
  have key : ∀ η : ℝ≥0, 0 < η → ∀ c c', embeddingNormIntegral σ m s t c' ≤ ((1 + η) ^ (2 / m : ℝ) : ℝ≥0) *
      embeddingNormIntegral σ m s t c + ((1 + η⁻¹) ^ (2 / m : ℝ) * (n * ‖c' - c‖₊) ^ (2 / m : ℝ) * I : ℝ≥0) := fun η hη c c' => by
    rw [ENNReal.coe_mul, hI]
    unfold embeddingNormIntegral embeddingMass
    rw [← lintegral_finsetSum _ fun j _ => hMeasurableSum j, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_add_left ((hMeetEq c).const_mul _)]
    refine lintegral_mono fun T => ?_
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun χ => ?_
    have e : ∑ j, c' j * χ.1.1 (s j) = ∑ j, c j * χ.1.1 (s j) + ∑ j, (c' - c) j * χ.1.1 (s j) := by
      simp [← Finset.sum_add_distrib, ← add_mul]
    simp only [enorm_eq_nnnorm, ← ENNReal.coe_rpow_of_nonneg _ hp.le, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_mul,
      ← ENNReal.coe_add, ENNReal.coe_le_coe, mul_assoc]
    rw [e]
    exact (NNReal.rpow_le_rpow (nnnorm_add_le _ _) hp.le).trans ((add_rpow_le_weighted_sum _ _ η hη hp.le).trans
      (add_le_add le_rfl (mul_le_mul_right (nnnorm_sum_mul_rpow_le _ _ hp) _)))
  refine ⟨fun c => (key 1 one_pos 0 c).trans_lt ?_, continuous_of_weighted_rpow_bound hp key, fun c hc => pos_iff_ne_zero.2 fun e => ?_,
    fun a c => ?_⟩
  · simp [embeddingNormIntegral, hp, -ENNReal.coe_mul]
  · obtain ⟨T, h1, h2⟩ := (((lintegral_eq_zero_iff (hMeetEq c)).1 e).and ((countable_fibres_vanishing_combination k hK ht hs hc (σ := σ)).ae_notMem _)).exists
    exact h2 fun χ h => by simpa [hp, hp.not_gt] using ENNReal.tsum_eq_zero.1 h1 ⟨χ, h⟩
  · unfold embeddingNormIntegral
    rw [← lintegral_const_mul _ (hMeetEq c)]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.tsum_mul_left]

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
