/- Reading edition
Combines local analytic inverses of linear coordinate maps with compactness of bounded
frames and their duals to obtain a uniform chart radius on a cone.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2

variable {N n : ℕ}

private lemma hasFDerivAt_mvPolynomial_eval2 (G : MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    HasFDerivAt (fun p : ComplexVec N => MvPolynomial.eval p G)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i G) • ContinuousLinearMap.proj i : ComplexVec N →L[ℂ] ℂ) y := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const (MvPolynomial.eval y (MvPolynomial.C a)) y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext x; simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    convert hp.mul (hasFDerivAt_apply i y) using 1
    · ext x; simp
    · ext v
      simp [MvPolynomial.pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [apply_ite, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring_nf

private lemma analytic_at_polynomial_eval (G : MvPolynomial (Fin N) ℂ) (y : ComplexVec N) :
    AnalyticAt ℂ (fun p : ComplexVec N => MvPolynomial.eval p G) y := by
  exact AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (ComplexVec N)) G y trivial

private lemma tangent_of_selected_jacobian_kernel (C : Cone N n) {y : ComplexVec N} {μ : Fin C.codim → Fin C.count}
    {h : MvPolynomial (Fin N) ℂ} (hy : y ∈ C.periodPoints2) (hh : MvPolynomial.eval y h ≠ 0)
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {V : ComplexVec N}
    (hV : ∀ a, evalGradient (C.eqn (μ a)) y ⬝ᵥ V = 0) : C.IsTangent2 y V := by
  intro j
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have key : MvPolynomial.eval y h • evalGradient (C.eqn j) y = ∑ a, MvPolynomial.eval y (c a) • evalGradient (C.eqn (μ a)) y := by
    ext i
    have := congrArg (fun P => MvPolynomial.eval y (MvPolynomial.pderiv i P)) hc
    simp [hy.2] at this
    simp [evalGradient, this]
  have h2 := congrArg (· ⬝ᵥ V) key
  simp only [smul_dotProduct, smul_eq_mul] at h2
  rw [sum_dotProduct] at h2
  simp [smul_dotProduct, hV] at h2
  tauto

private lemma mem_cone_of_selected_eqns_zero (C : Cone N n) {μ : Fin C.codim → Fin C.count} {h : MvPolynomial (Fin N) ℂ}
    (hμ : ∀ j, h * C.eqn j ∈ Ideal.span (Set.range fun a => C.eqn (μ a))) {p : ComplexVec N} (hp : p ≠ 0)
    (hh : MvPolynomial.eval p h ≠ 0) (hz : ∀ a, MvPolynomial.eval p (C.eqn (μ a)) = 0) : p ∈ C.periodPoints2 := by
  refine ⟨hp, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hμ j)
  have := congrArg (MvPolynomial.eval p) hc
  simp [hz] at this
  tauto

private lemma exists_local_analytic_frame_inverse (hC : ConeGeometry3) (C : Cone N n) {y : ComplexVec N} {B L : Fin (n + 1) → ComplexVec N}
    (hB : C.IsFrame2 y B) (hL : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) :
    ∃ (S : Set (ComplexVec N × (Fin (n + 1) → ComplexVec N))) (W : Set (ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N)))
      (g : ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N) → ComplexVec N),
      IsOpen S ∧ (y, L) ∈ S ∧ IsOpen W ∧ ((fun a => L a ⬝ᵥ y), L) ∈ W ∧
      (∀ p q L', p ∈ C.periodPoints2 → q ∈ C.periodPoints2 → (p, L') ∈ S → (q, L') ∈ S →
        (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.periodPoints2 ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
  classical
  obtain ⟨hy, hBt, hBi⟩ := hB
  obtain ⟨μ, -, h, hh, hμ⟩ := C.smooth y hy.1 hy.2
  let f : ComplexVec N × (Fin (n + 1) → ComplexVec N) → (Fin C.codim → ℂ) × ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N) :=
    fun x => (fun a => MvPolynomial.eval x.1 (C.eqn (μ a)), fun a => x.2 a ⬝ᵥ x.1, x.2)
  let paired_vector_comp_left := ContinuousLinearMap.fst ℂ (ComplexVec N) (Fin (n + 1) → ComplexVec N)
  let paired_vector_comp_right := ContinuousLinearMap.snd ℂ (ComplexVec N) (Fin (n + 1) → ComplexVec N)
  let projective_chart_result_of_embedding : Fin (n + 1) → Fin N → (ComplexVec N × (Fin (n + 1) → ComplexVec N)) →L[ℂ] ℂ :=
    fun a i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj a).comp paired_vector_comp_right)
  let pt : Fin N → (ComplexVec N × (Fin (n + 1) → ComplexVec N)) →L[ℂ] ℂ := fun i => (ContinuousLinearMap.proj i).comp paired_vector_comp_left
  have hfa2 : ∀ x, AnalyticAt ℂ f x := by
    intro x
    refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ analyticAt_snd)
    · exact analyticAt_pi_iff.2 fun a => (analytic_at_polynomial_eval _ _).comp analyticAt_fst
    · refine analyticAt_pi_iff.2 fun a => ?_
      have : (fun x : ComplexVec N × (Fin (n + 1) → ComplexVec N) => x.2 a ⬝ᵥ x.1) = ∑ i, fun x => projective_chart_result_of_embedding a i x * pt i x := by
        ext x; simp [dotProduct, projective_chart_result_of_embedding, pt, paired_vector_comp_left, paired_vector_comp_right]
      rw [this]
      exact Finset.analyticAt_sum _ fun i _ => ((projective_chart_result_of_embedding a i).analyticAt x).mul ((pt i).analyticAt x)
  let linearForms : Fin C.codim → ComplexVec N →L[ℂ] ℂ :=
    fun a => ∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ a))) • ContinuousLinearMap.proj i
  let D : (ComplexVec N × (Fin (n + 1) → ComplexVec N)) →L[ℂ] (Fin C.codim → ℂ) × ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N) :=
    (ContinuousLinearMap.pi fun a => (linearForms a).comp paired_vector_comp_left).prod
      ((ContinuousLinearMap.pi fun a => ∑ i, (L a i • pt i + y i • projective_chart_result_of_embedding a i)).prod paired_vector_comp_right)
  have hD : HasFDerivAt f D (y, L) := by
    refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ paired_vector_comp_right.hasFDerivAt)
    · exact hasFDerivAt_pi.2 fun a => (hasFDerivAt_mvPolynomial_eval2 _ _).comp (y, L) hasFDerivAt_fst
    · refine hasFDerivAt_pi.2 fun a => ?_
      have : (fun x : ComplexVec N × (Fin (n + 1) → ComplexVec N) => x.2 a ⬝ᵥ x.1) = fun x => ∑ i, projective_chart_result_of_embedding a i x * pt i x := by
        ext x; simp [dotProduct, projective_chart_result_of_embedding, pt, paired_vector_comp_left, paired_vector_comp_right]
      rw [this]
      exact HasFDerivAt.fun_sum fun i _ => ((projective_chart_result_of_embedding a i).hasFDerivAt.mul (pt i).hasFDerivAt).congr_fderiv (by
        ext u <;> simp [projective_chart_result_of_embedding, pt, paired_vector_comp_left, paired_vector_comp_right, add_comm])
  have hinj : Function.Injective D := by
    intro u v huv
    have h0 : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h3 : (u - v).2 = 0 := congrArg (fun z => z.2.2) h0
    have h2 : ∀ a, L a ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.2.1) h0) a
      simpa [D, projective_chart_result_of_embedding, pt, paired_vector_comp_left, paired_vector_comp_right, h3, dotProduct] using this
    have h1 : ∀ a, evalGradient (C.eqn (μ a)) y ⬝ᵥ (u - v).1 = 0 := by
      intro a
      have := congrFun (congrArg (fun z => z.1) h0) a
      simpa [D, linearForms, paired_vector_comp_left, evalGradient, dotProduct] using this
    have hSpan := ((hC N n C).2.2 y hy).2.2.1 B ⟨hy, hBt, hBi⟩ _ (tangent_of_selected_jacobian_kernel C hy hh hμ h1)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hSpan
    have hc0 : ∀ a, c a = 0 := by
      intro a
      have := h2 a
      rw [← hc, dotProduct_sum] at this
      simpa [dotProduct_smul, hL] using this
    have h4 : (u - v).1 = 0 := by rw [← hc]; simp [hc0]
    exact sub_eq_zero.1 (Prod.ext h4 h3)
  have hdim : Module.finrank ℂ (ComplexVec N × (Fin (n + 1) → ComplexVec N)) =
      Module.finrank ℂ ((Fin C.codim → ℂ) × ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N)) := by
    have := C.dim
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
    omega
  let e := (LinearMap.linearEquivOfInjective (D : _ →ₗ[ℂ] _) hinj hdim).toContinuousLinearEquiv
  have he : (e : (ComplexVec N × (Fin (n + 1) → ComplexVec N)) →L[ℂ] _) = D := ContinuousLinearMap.ext fun x => rfl
  have hstrict : HasStrictFDerivAt f (e : (ComplexVec N × (Fin (n + 1) → ComplexVec N)) →L[ℂ] _) (y, L) := by
    rw [he, ← hD.fderiv]; exact (hfa2 _).hasStrictFDerivAt
  let hRNonneg3 := hstrict.toOpenPartialHomeomorph f
  let O : Set (ComplexVec N × (Fin (n + 1) → ComplexVec N)) := {x | x.1 ≠ 0 ∧ MvPolynomial.eval x.1 h ≠ 0 ∧
    fderiv ℂ f x ∈ range ((↑) : ((ComplexVec N × (Fin (n + 1) → ComplexVec N)) ≃L[ℂ]
      ((Fin C.codim → ℂ) × ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N))) → _ →L[ℂ] _)}
  have hfd : Continuous (fderiv ℂ f) := by
    have hf' : AnalyticOnNhd ℂ f univ := fun x _ => hfa2 x
    exact continuous_iff_continuousAt.2 fun x => ((hf'.fderiv_of_isOpen isOpen_univ) x (mem_univ x)).continuousAt
  have hO : IsOpen O := (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun (Continuous.comp (MvPolynomial.continuous_eval (p := h)) continuous_fst) continuous_const).inter
      (ContinuousLinearEquiv.isOpen.preimage hfd))
  let R := hRNonneg3.restrOpen O hO
  have hR : ∀ x, R x = f x := fun x => rfl
  have hfy : f (y, L) = (0, (fun a => L a ⬝ᵥ y), L) := by
    simp only [f, Prod.mk.injEq, and_true, and_true]
    exact funext fun a => hy.2 (μ a)
  have hsrc : (y, L) ∈ R.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hy.1, hh, e, he.trans hD.fderiv.symm⟩
  refine ⟨R.source, {w | ((0 : Fin C.codim → ℂ), w) ∈ R.target}, fun w => (R.symm (0, w)).1, R.open_source, hsrc,
    R.open_target.preimage (continuous_const.prodMk continuous_id), ?_, ?_, ?_⟩
  · show (0, ((fun a => L a ⬝ᵥ y), L)) ∈ R.target
    rw [← hfy, ← hR]; exact R.map_source hsrc
  · intro p q L' hp hq hpS hq2 hpq
    have hf2 : R (p, L') = R (q, L') := by
      rw [hR, hR]
      simp only [f, Prod.mk.injEq, and_true]
      exact ⟨funext fun a => (hp.2 (μ a)).trans (hq.2 (μ a)).symm, funext hpq⟩
    exact congrArg Prod.fst (R.injOn hpS hq2 hf2)
  · intro w hw
    have hz : R.symm (0, w) ∈ R.source := R.map_target hw
    have hfz : f (R.symm (0, w)) = (0, w) := R.right_inv hw
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    obtain ⟨-, hLt, hz2, i, hi⟩ := hz
    have hz3 : (R.symm (0, w)).2 = w.2 := congrArg (fun u => u.2.2) hfz
    refine ⟨?_, mem_cone_of_selected_eqns_zero C hμ hLt hz2 fun a => congrFun (congrArg (fun u => u.1) hfz) a, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N) => ((0 : Fin C.codim → ℂ), w)) w :=
        analyticAt_const.prod analyticAt_id
      have h2 : AnalyticAt ℂ R.symm (0, w) := R.analyticAt_symm hw (hfa2 _) hi.symm
      exact analyticAt_fst.comp (h2.comp h1)
    · have : ((R.symm (0, w)).1, w.2) = R.symm (0, w) := Prod.ext rfl hz3.symm
      rw [this]; exact R.map_target hw
    · intro a
      have := congrFun (congrArg (fun u => u.2.1) hfz) a
      simp only [f] at this
      rw [← hz3]; exact this

private lemma isCompact_bounded_dual_frame_triples (C : Cone N n) (T : ℝ) :
    IsCompact {x : ComplexVec N × (Fin (n + 1) → ComplexVec N) × (Fin (n + 1) → ComplexVec N) |
      (∀ j, MvPolynomial.eval x.1 (C.eqn j) = 0) ∧ (∀ b j, evalGradient (C.eqn j) x.1 ⬝ᵥ x.2.2 b = 0) ∧
      ‖x.1‖ ≤ T ∧ 1 ≤ T * ‖x.1‖ ∧ ‖x.2.2‖ ≤ T ∧ ‖x.2.1‖ ≤ T ∧
      ∀ a b, x.2.1 a ⬝ᵥ x.2.2 b = if a = b then 1 else 0} := by
  have hg : ∀ j, Continuous fun p : ComplexVec N => evalGradient (C.eqn j) p := fun j =>
    continuous_pi fun i => MvPolynomial.continuous_eval _
  have hL : Continuous fun x : ComplexVec N × (Fin (n + 1) → ComplexVec N) × (Fin (n + 1) → ComplexVec N) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have hB : Continuous fun x : ComplexVec N × (Fin (n + 1) → ComplexVec N) × (Fin (n + 1) → ComplexVec N) => x.2.2 :=
    continuous_snd.comp continuous_snd
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [ofPred_and, ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun j =>
        isClosed_eq ((MvPolynomial.continuous_eval _).comp continuous_fst) continuous_const) <|
      IsClosed.inter (isClosed_iInter fun b => isClosed_iInter fun j =>
        isClosed_eq (((hg j).comp continuous_fst).dotProduct ((continuous_apply b).comp hB)) continuous_const) <|
      IsClosed.inter (isClosed_le continuous_fst.norm continuous_const) <|
      IsClosed.inter (isClosed_le continuous_const (continuous_const.mul continuous_fst.norm)) <|
      IsClosed.inter (isClosed_le hB.norm continuous_const) <|
      IsClosed.inter (isClosed_le hL.norm continuous_const) <|
      isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (((continuous_apply a).comp hL).dotProduct ((continuous_apply b).comp hB)) continuous_const
  · refine (isBounded_closedBall (x := 0) (r := T)).subset fun x hx => ?_
    obtain ⟨-, -, h1, -, h3, h4, -⟩ := hx
    rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff]
    exact ⟨h1, h4, h3⟩

private lemma isCompact_bounded_dual_frame_pairs (C : Cone N n) (T : ℝ) :
    IsCompact {k : ComplexVec N × (Fin (n + 1) → ComplexVec N) | ∃ B, C.IsFrame2 k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} := by
  convert (isCompact_bounded_dual_frame_triples C T).image (f := fun x => (x.1, x.2.1)) (by fun_prop) using 1
  ext ⟨y, L⟩
  simp only [mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨B, ⟨⟨-, hy⟩, htan, -⟩, h1, h2, h3, h4, hd⟩
    exact ⟨y, L, B, ⟨hy, fun b j => htan b j, h1, h2, h3, h4, hd⟩, rfl, rfl⟩
  · rintro ⟨y', L', B, ⟨hy, htan, h1, h2, h3, h4, hd⟩, rfl, rfl⟩
    refine ⟨B, ⟨⟨?_, hy⟩, fun b j => htan b j, ?_⟩, h1, h2, h3, h4, hd⟩
    · rintro rfl
      norm_num at h2
    · rw [Fintype.linearIndependent_iff]
      intro c hc a
      have := congrArg (fun v => L' a ⬝ᵥ v) hc
      simpa [dotProduct_sum, dotProduct_smul, hd] using this

theorem uniform_analytic_cone_charts : UniformConeChartStep := by
  classical
  intro hC N n C T
  set K : Set (ComplexVec N × (Fin (n + 1) → ComplexVec N)) := {k | ∃ B, C.IsFrame2 k.1 B ∧ ‖k.1‖ ≤ T ∧ 1 ≤ T * ‖k.1‖ ∧
      ‖B‖ ≤ T ∧ ‖k.2‖ ≤ T ∧ ∀ a b, k.2 a ⬝ᵥ B b = if a = b then 1 else 0} with hKDef
  have hK : IsCompact K := isCompact_bounded_dual_frame_pairs C T
  have hloc : ∀ k ∈ K, ∃ (S : Set (ComplexVec N × (Fin (n + 1) → ComplexVec N)))
      (W : Set (ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N))) (g : ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N) → ComplexVec N),
      IsOpen S ∧ k ∈ S ∧ IsOpen W ∧ ((fun a => k.2 a ⬝ᵥ k.1), k.2) ∈ W ∧
      (∀ p q L', p ∈ C.periodPoints2 → q ∈ C.periodPoints2 → (p, L') ∈ S → (q, L') ∈ S → (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q) ∧
      ∀ w ∈ W, AnalyticAt ℂ g w ∧ g w ∈ C.periodPoints2 ∧ (g w, w.2) ∈ S ∧ ∀ a, w.2 a ⬝ᵥ g w = w.1 a := by
    rintro ⟨y, L⟩ ⟨B, hB, -, -, -, -, hL⟩
    exact exists_local_analytic_frame_inverse hC C hB hL
  choose! S W g hSo hMemS9 hOpenW hCenterMem3 hSumNondeg hW using hloc
  have hKSub2 : ∀ k ∈ K, k.1 ∈ C.periodPoints2 := fun k ⟨B, hB, _⟩ => hB.1
  obtain ⟨μ, hμ, hμK⟩ := lebesgue_number_lemma_of_metric hK (c := fun k : K => S k) (fun k => hSo k k.2)
    (fun k hk => mem_iUnion.2 ⟨⟨k, hk⟩, hMemS9 k hk⟩)
  have uniq : ∀ k ∈ K, ∀ p q L', p ∈ C.periodPoints2 → q ∈ C.periodPoints2 → dist p k.1 < μ → dist q k.1 < μ → dist L' k.2 < μ →
      (∀ a, L' a ⬝ᵥ p = L' a ⬝ᵥ q) → p = q := by
    intro k hk p q L' hp hq hpk hFilter hLProdLower hpq
    obtain ⟨i, hi⟩ := hμK k hk
    exact hSumNondeg i i.2 p q L' hp hq (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt hpk hLProdLower))
      (hi (by rw [mem_ball, Prod.dist_eq]; exact max_lt hFilter hLProdLower)) hpq
  let Good : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) → ComplexVec N → Prop := fun q p =>
    p ∈ C.periodPoints2 ∧ dist p q.1 < μ / 2 ∧ ∀ a, q.2.1 a ⬝ᵥ (p - q.1) = q.2.2 a
  let E : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) → ComplexVec N := fun q =>
    if h : ∃ p, Good q p then h.choose else q.1
  have hE : ∀ q, (∃ p, Good q p) → Good q (E q) := fun q h => by
    simp only [E, h, ↓reduceDIte]; exact h.choose_spec
  have hChoice : ∀ q p, Good q p → (∀ p', Good q p' → p' = p) → E q = p := fun q p hp hu => hu _ (hE q ⟨p, hp⟩)
  let τ : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) → ComplexVec (n + 1) × (Fin (n + 1) → ComplexVec N) :=
    fun q => (fun a => q.2.1 a ⬝ᵥ q.1 + q.2.2 a, q.2.1)
  have hτ : ∀ q, AnalyticAt ℂ τ q := by
    intro q
    have hf : AnalyticAt ℂ (fun q : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) => q.1) q := analyticAt_fst
    have hs : AnalyticAt ℂ (fun q : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) => q.2.1) q :=
      analyticAt_fst.comp analyticAt_snd
    have ht : AnalyticAt ℂ (fun q : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) => q.2.2) q :=
      analyticAt_snd.comp analyticAt_snd
    have h0 := analyticAt_pi_iff.1 hf
    have h2 := analyticAt_pi_iff.1 ht
    have h1 : ∀ a i, AnalyticAt ℂ (fun q : ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1) => q.2.1 a i) q :=
      fun a i => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hs a) i
    refine AnalyticAt.prod ?_ hs
    rw [analyticAt_pi_iff]
    intro a
    simp only [dotProduct]
    exact (Finset.analyticAt_fun_sum _ fun i _ => (h1 a i).fun_mul (h0 i)).fun_add (h2 a)
  have hRecover2 : ∀ k ∈ K, g k ((fun a => k.2 a ⬝ᵥ k.1), k.2) = k.1 := by
    intro k hk
    obtain ⟨-, h2, h3, h4⟩ := hW k hk _ (hCenterMem3 k hk)
    exact hSumNondeg k hk _ _ _ h2 (hKSub2 k hk) h3 (hMemS9 k hk) h4
  let U : ComplexVec N × (Fin (n + 1) → ComplexVec N) → Set (ComplexVec N × (Fin (n + 1) → ComplexVec N) × ComplexVec (n + 1)) := fun k =>
    {q | dist q.1 k.1 < μ / 4} ∩ {q | dist q.2.1 k.2 < μ} ∩ τ ⁻¹' (W k ∩ g k ⁻¹' ball k.1 (μ / 4))
  have hUo : ∀ k ∈ K, IsOpen (U k) := by
    intro k hk
    refine ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)).inter ?_
    have hSign5 : ContinuousOn (g k) (W k) := fun w hw => (hW k hk w hw).1.continuousAt.continuousWithinAt
    exact (hSign5.isOpen_inter_preimage (hOpenW k hk) isOpen_ball).preimage
      (continuous_iff_continuousAt.2 fun q => (hτ q).continuousAt)
  have hKSpec3 : ∀ k ∈ K, ∀ q ∈ U k, Good q (g k (τ q)) ∧ E q = g k (τ q) := by
    intro k hk q hq
    obtain ⟨⟨hqLower, hTwoLe7⟩, hqW, hqAux14⟩ := hq
    change dist q.1 k.1 < μ / 4 at hqLower
    change dist q.2.1 k.2 < μ at hTwoLe7
    rw [mem_preimage, mem_ball] at hqAux14
    obtain ⟨-, hp, -, hpEq3⟩ := hW k hk _ hqW
    have hDotEq2 : ∀ a, q.2.1 a ⬝ᵥ g k (τ q) = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := hpEq3
    have key : ∀ p', Good q p' → ∀ a, q.2.1 a ⬝ᵥ p' = q.2.1 a ⬝ᵥ q.1 + q.2.2 a := by
      intro p' hp' a
      have := hp'.2.2 a
      rw [dotProduct_sub] at this
      rw [← this]; ring
    have hIsGrowth : Good q (g k (τ q)) := ⟨hp, by linarith [dist_triangle (g k (τ q)) k.1 q.1, dist_comm q.1 k.1],
      fun a => by rw [dotProduct_sub, hDotEq2 a]; ring⟩
    refine ⟨hIsGrowth, hChoice q _ hIsGrowth fun p' hp' => uniq k hk p' _ q.2.1 hp'.1 hp ?_ ?_ hTwoLe7 fun a => by
      rw [key p' hp' a, hDotEq2 a]⟩
    · linarith [dist_triangle p' q.1 k.1, hp'.2.1]
    · linarith
  have hK0 : IsCompact ((fun k : ComplexVec N × (Fin (n + 1) → ComplexVec N) => (k.1, k.2, (0 : ComplexVec (n + 1)))) '' K) :=
    hK.image (by fun_prop)
  obtain ⟨ε, hε, hEpsSmall4⟩ := lebesgue_number_lemma_of_metric hK0 (c := fun k : K => U k) (fun k => hUo k k.2) (by
    rintro _ ⟨k, hk, rfl⟩
    refine mem_iUnion.2 ⟨⟨k, hk⟩, ?_⟩
    have hkStep : τ (k.1, k.2, 0) = ((fun a => k.2 a ⬝ᵥ k.1), k.2) := by simp [τ]
    refine ⟨⟨by simp; positivity, by simp; positivity⟩, ?_, ?_⟩ <;> simp only [mem_preimage, hkStep]
    · exact hCenterMem3 k hk
    · rw [hRecover2 k hk]; exact mem_ball_self (by positivity))
  refine ⟨ε / 2, by positivity, E, ?_⟩
  intro y B L hB hyT hySpec3 hMulT hRpowLe hL
  have hk : (y, L) ∈ K := ⟨B, hB, hyT, hySpec3, hMulT, hRpowLe, hL⟩
  refine ⟨?_, fun v hWitness => ?_⟩
  · have hIsGrowth : Good (y, L, 0) y := ⟨hB.1, by simp; positivity, fun a => by simp⟩
    refine hChoice _ y hIsGrowth fun p' hp' => uniq (y, L) hk p' y L hp'.1 hB.1 ?_ (by simp; positivity)
      (by simp; positivity) fun a => ?_
    · have := hp'.2.1
      simp only at this ⊢
      linarith
    · have := hp'.2.2 a
      rw [dotProduct_sub] at this
      simpa [sub_eq_zero] using this
  · obtain ⟨i, hi⟩ := hEpsSmall4 (y, L, 0) ⟨(y, L), hk, rfl⟩
    have hsub : ball (y, L, v) (ε / 2) ⊆ U i := fun q hq => hi (by
      rw [mem_ball] at hq ⊢
      have : dist (y, L, v) (y, L, (0 : ComplexVec (n + 1))) ≤ ε / 2 := by
        simpa [Prod.dist_eq] using hWitness
      linarith [dist_triangle q (y, L, v) (y, L, 0)])
    have hxU := hsub (mem_ball_self (by positivity))
    obtain ⟨hIsGrowth, hExistsE⟩ := hKSpec3 i i.2 _ hxU
    have heq : (fun q => g i (τ q)) =ᶠ[𝓝 (y, L, v)] E :=
      eventually_of_mem (ball_mem_nhds _ (by positivity)) fun q hq => (hKSpec3 i i.2 q (hsub hq)).2.symm
    rw [hExistsE]
    exact ⟨((hW i i.2 _ hxU.2.1).1.comp (hτ _)).congr heq, hIsGrowth.1, hIsGrowth.2.2⟩

end ArithmeticCore.Hyperbolic2
