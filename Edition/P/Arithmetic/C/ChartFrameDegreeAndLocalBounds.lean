/- Reading edition
Combines bounds for chart coordinates and line multipliers to control frame degrees, local
sizes, trivialized pluricanonical sections, and extended frame values.
-/

module
public import P.Arithmetic.W.WeightedChartLineFrames
public import P.Arithmetic.P.PoleBoundsForFrameSections
public import P.Arithmetic.F.FourCanonicalNumeratorRepresentations

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem Frame.bounded_aeval_of_bounded_one {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.HasPoleBound2 1 y) {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.HasPoleBound2 D (aeval y Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine Frame.degree_bound_sum _ fun i hi => ((hy.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem is_integral_of_monic_integral_coeffs {K R : Type} [Field K] [CommRing R] [Algebra R K] {p : K[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {u : K} (hu : p.eval₂ (RingHom.id K) u = 0) :
    IsIntegral R u := by
  obtain ⟨q, hq, -, mul_le_shifted_ack_pow⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hu
  exact isIntegral_trans u ⟨q, mul_le_shifted_ack_pow, hu⟩

private theorem Frame.bounded_root_of_monic {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}
    {D : ℕ} {u : K} {p : K[X]} (hp : p.Monic) (hu : p.eval u = 0)
    (hc : ∀ j, η.HasPoleBound2 ((p.natDegree - j) * D) (p.coeff j)) : η.HasPoleBound2 D u := by
  refine ⟨is_integral_of_monic_integral_coeffs hp (fun i => (hc i).1) hu, ?_⟩
  have hRoot5 : (p.scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K) (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) hu
  rw [div_eq_inv_mul, ← inv_pow]
  refine is_integral_of_monic_integral_coeffs ((monic_scaleRoots_iff _).2 hp) (fun i => ?_) hRoot5
  rw [coeff_scaleRoots, ← pow_mul, inv_pow, ← div_eq_mul_inv, Nat.mul_comm D]
  exact (hc i).2

private theorem aeval_aeval_eq_eval_map4 {F K : Type} [CommRing F] [CommRing K] [Algebra F K] (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = (P.map (aeval x).toRingHom).eval y := by
  rw [eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem valuation_le_one_of_finite_place {F : Type} [Field F] [NumberField F] {l : HeightOneSpectrum (𝓞 F)}
    {c : F} (h : (FinitePlace.mk l).1 c ≤ 1) : l.valuation F c ≤ 1 := by
  have h' : (FinitePlace.mk l) c ≤ 1 := h
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at h'
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)).1
    (by rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'; exact_mod_cast h')

private theorem nat_degree_marked_set_polynomial_le {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (r : IndexQuadruple ι → R)
    (v : MarkedBranchSet ι) : (markedSetPolynomial r v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m _ => ?_
  unfold Difference.chartFactor
  split_ifs
  · exact natDegree_X_sub_C_le _
  · compute_degree

private theorem Frame.bounded_algebra_map {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} (D : ℕ)
    (c : F) : η.HasPoleBound2 D (algebraMap F K c) := by
  simpa using Frame.degree_bound_aeval (η := η) (Q := Polynomial.C c) ((natDegree_C c).le.trans (Nat.zero_le D))

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e)

theorem line_frame_degree_eq (η : s.LineIndex) : (C.eventual_base_mem η).degree3 = s.σ.chartDegree2 * s.lineDegree η :=
  C.finrank_adjoin_line_coord η

theorem line_frame_degree_le (η : s.LineIndex) : (C.eventual_base_mem η).degree3 ≤ s.σ.chartDegree2 * s.β.d := by
  rw [C.line_frame_degree_eq]
  refine Nat.mul_le_mul_left _ ?_
  rcases η with c | v
  · exact s.β.d_pos
  · exact le_rfl

private theorem branch_polynomial_monic_nat_degree : C.π.Monic ∧ C.π.natDegree = s.β.d := by
  have hn : C.π.natDegree = s.β.d :=
    natDegree_eq_of_le_of_coeff_ne_zero C.monic.2 (by rw [C.monic.1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hn, C.monic.1], hn⟩

private theorem shifted_weierstrass_x_bounded (η : s.LineIndex) : (C.eventual_base_mem η).HasPoleBound2 1 (C.chartX3 (s.lineChart η)) := by
  rcases η with c | w
  · have h := Frame.degree_bound_aeval (η := C.eventual_base_mem (.inl c)) (Q := Polynomial.X) natDegree_X_le
    rw [aeval_X] at h
    exact h
  set T := (C.eventual_base_mem (.inr w)).T
  set x := C.chartX3 s.σ.baseChart
  set a := C.a w.1.2.1
  set c := C.a w.1.2.2 - C.a w.1.2.1
  have hc : algebraMap X.F X.K c ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne (Ne.symm w.2.1)))
  have hT : T = (aeval x C.π - algebraMap X.F X.K a) / algebraMap X.F X.K c := rfl
  obtain ⟨hm, hn⟩ := C.branch_polynomial_monic_nat_degree
  have hlt : (Polynomial.C (algebraMap X.F X.K c * T + algebraMap X.F X.K a)).natDegree < (C.π.map (algebraMap X.F X.K)).natDegree := by
    rw [natDegree_C, hm.natDegree_map, hn]
    exact s.β.d_pos
  have hdeg := natDegree_sub_eq_left_of_natDegree_lt hlt
  refine Frame.bounded_root_of_monic (u := x) ((hm.map _).sub_of_left (degree_lt_degree hlt)) ?_ fun j => ?_
  · rw [eval_sub, eval_map, eval_C, ← aeval_def, hT, mul_div_cancel₀ _ hc]
    ring
  · rw [hdeg, hm.natDegree_map, hn, mul_one, coeff_sub, coeff_map, coeff_C]
    split_ifs with hj
    · subst hj
      have h1 : (C.eventual_base_mem (.inr w)).HasPoleBound2 1 (aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X)) :=
        Frame.degree_bound_aeval (by compute_degree!)
      have he : aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X) =
          algebraMap X.F X.K (C.π.coeff 0) - (algebraMap X.F X.K c * T + algebraMap X.F X.K a) := by
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        ring
      rw [← he]
      exact h1.mono (by have := s.β.d_pos; omega)
    · rw [sub_zero]
      exact Frame.bounded_algebra_map _ _

theorem weierstrass_y_bounded (η : s.LineIndex) : (C.eventual_base_mem η).HasPoleBound2 1 (C.chartY3 (s.lineChart η)) := by
  have hx := C.shifted_weierstrass_x_bounded η
  have hLabelBound := (C.localCharts (s.lineChart η)).plane_model
  have hd := (C.localCharts (s.lineChart η)).total_degree_le s.σ.two_le
  have hn := (C.localCharts (s.lineChart η)).natDegree_eq3 s.σ.two_le
  refine Frame.bounded_root_of_monic
    (p := (C.G (s.lineChart η)).map (aeval (C.chartX3 (s.lineChart η))).toRingHom) (hLabelBound.monic.map _) ?_ fun j => ?_
  · rw [← aeval_aeval_eq_eval_map4]
    exact hLabelBound.aeval_eq_zero
  · rw [hLabelBound.monic.natDegree_map, coeff_map, hn, mul_one]
    exact Frame.bounded_aeval_of_bounded_one hx (hd.nat_degree_coeff_le_sub j)

theorem line_multiplier_bounded (η : s.LineIndex) : (C.eventual_base_mem η).HasPoleBound2 s.degreeSquaredAddRank (C.lineMultiplier η) := by
  rcases η with c | w
  · have hd := ((C.localCharts c).total_degree_le s.σ.two_le).derivative2
    have hp : (C.eventual_base_mem (.inl c)).HasPoleBound2 (8 * s.σ.g - 8 - 1) (C.chartDerivative2 c) :=
      Frame.degree_bound_aeval_aeval (C.weierstrass_y_bounded (.inl c)) hd
    refine (hp.pow s.σ.chartDegree2).mono ?_
    unfold WeightedBasisSetup.degreeSquaredAddRank RectangleRepresentation.chartDegree2
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
  · refine Frame.degree_bound_aeval ((nat_degree_marked_set_polynomial_le _ w).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _

theorem line_multiplier_mem_at_finite_place {l : HeightOneSpectrum (𝓞 X.F)} {η : s.LineIndex}
    (hη : η ∈ selectedBranchLines (C.finitePlaceQuadruples l)) : C.lineMultiplier η ∈ (C.eventual_base_mem η).localIntegralClosure l := by
  obtain ⟨w, hw, rfl⟩ := hη
  have hC (c : X.F) (hc : l.valuation X.F c ≤ 1) : Polynomial.C c ∈ lifts (l.valuation X.F).integer.subtype :=
    (mem_lifts _).2 ⟨Polynomial.C ⟨c, hc⟩, by simp⟩
  have hL : markedSetPolynomial (Difference.differenceRatio C.a) w ∈ lifts (l.valuation X.F).integer.subtype := by
    refine Subsemiring.prod_mem _ fun m _ => ?_
    unfold Difference.chartFactor
    split_ifs with hm
    · rw [sub_eq_add_neg, ← C_neg]
      refine add_mem (X_mem_lifts _) (hC _ ?_)
      rw [Valuation.map_neg]
      exact valuation_le_one_of_finite_place (hw.2.2.2.1 m hm).2
    · rw [sub_eq_add_neg, ← neg_mul, ← C_neg]
      refine add_mem (one_mem _) (mul_mem (hC _ ?_) (X_mem_lifts _))
      rw [Valuation.map_neg]
      exact valuation_le_one_of_finite_place (hw.2.2.2.2 m hm).2
  refine Frame.aeval_mem_order_ring (η := C.eventual_base_mem (.inr w)) fun i => ?_
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hL
  rw [← hq, coeff_map]
  exact (q.coeff i).2

theorem line_multiplier_infinite_place_bound {v : InfinitePlace X.F} {η : s.LineIndex} (hη : η ∈ selectedBranchLines (C.infinitePlaceQuadruples v))
    (B : ℕ) : (C.eventual_base_mem η).matrixHeight v B (C.lineMultiplier η) ≤ (s.β.r + 2) ^ s.β.r := by
  obtain ⟨w, hw, rfl⟩ := hη
  obtain ⟨φ, hφ, he⟩ := (C.eventual_base_mem (.inr w)).exists_norm_eq_matrixHeight (v := v) (B := B) (C.lineMultiplier (.inr w))
  obtain ⟨j, -, hφ1, hEvalCompat4⟩ := Set.mem_iUnion₂.mp hφ
  have hc (c : X.F) : φ (algebraMap X.F X.K c) = v.embedding c := RingHom.congr_fun hφ1 c
  have hb (q : IndexQuadruple (Fin s.β.r)) (hq : q ∈ C.infinitePlaceQuadruples v) : v (Difference.differenceRatio C.a q) ≤ s.β.r + 1 := by
    have h := hq.2
    rw [Fintype.card_fin] at h
    exact h
  rw [he]
  change ‖φ (aeval (C.eventual_base_mem (.inr w)).T (markedSetPolynomial (Difference.differenceRatio C.a) w))‖ ≤ _
  rw [markedSetPolynomial, Difference.factorProduct2, map_prod, map_prod, norm_prod]
  calc _ ≤ ∏ _m : Fin s.β.r, ((s.β.r : ℝ) + 2) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
    _ = _ := by simp
  have hn := norm_node_le_one j
  unfold Difference.chartFactor
  split_ifs with hm
  · rw [map_sub, aeval_X, aeval_C, map_sub, hEvalCompat4, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [InfinitePlace.norm_embedding_eq]
    linarith [hb _ (hw.2.2.2.1 m hm)]
  · rw [map_sub, map_one, map_mul, aeval_X, aeval_C, map_sub, map_one, map_mul, hEvalCompat4, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, InfinitePlace.norm_embedding_eq]
    have := mul_le_mul (hb _ (hw.2.2.2.2 m hm)) hn (norm_nonneg _) (by positivity)
    linarith

private theorem order_one_or_marked_polynomial_zero (w : MarkedBranchSet (Fin s.β.r)) (P : Place2 X.closure2 X.L)
    (hP : P.1 (algebraMap X.K X.L (C.eventual_base_mem (.inr w)).T) ≤ 1) :
    P.ord2 (algebraMap X.K X.L (C.eventual_base_mem (.inr w)).T -
        algebraMap X.closure2 X.L (P.ev (algebraMap X.K X.L (C.eventual_base_mem (.inr w)).T))) = 1 ∨
      aeval (P.ev (algebraMap X.K X.L (C.eventual_base_mem (.inr w)).T)) (markedSetPolynomial (Difference.differenceRatio C.a) w) = 0 := by
  set x := C.chartX3 s.σ.baseChart
  set LiftConsistency := algebraMap X.K X.L (C.eventual_base_mem (.inr w)).T
  set t := algebraMap X.K X.L (aeval x C.π)
  set ι := algebraMap X.closure2 X.L
  set κ := algebraMap X.F X.closure2
  set i₀ := w.1.2.1
  set j₀ := w.1.2.2
  have hFourK (z : X.F) : algebraMap X.K X.L (algebraMap X.F X.K z) = ι (κ z) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hNonzero (i j : Fin s.β.r) (h : i ≠ j) : κ (C.a i - C.a j) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne h))
  have hc : ι (κ (C.a j₀ - C.a i₀)) ≠ 0 := (_root_.map_ne_zero _).2 (hNonzero _ _ (Ne.symm w.2.1))
  have hT : LiftConsistency = (t - ι (κ (C.a i₀))) / ι (κ (C.a j₀ - C.a i₀)) := by
    change algebraMap X.K X.L ((aeval x C.π - algebraMap X.F X.K (C.a i₀)) /
      algebraMap X.F X.K (C.a j₀ - C.a i₀)) = _
    rw [map_div₀, map_sub, hFourK, hFourK]
  have hconst (z : X.closure2) : P.1 (ι z) ≤ 1 := (P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.order_algebraMap])
  have ht : t = ι (κ (C.a j₀ - C.a i₀)) * LiftConsistency + ι (κ (C.a i₀)) := by
    rw [hT, mul_div_cancel₀ _ hc]
    ring
  have htP : P.1 t ≤ 1 := by
    rw [ht]
    exact P.1.map_add_le ((map_mul P.1 _ _).trans_le (mul_le_one' (hconst _) hP)) (hconst _)
  have hx : P.1 (algebraMap X.K X.L x) ≤ 1 := by
    obtain ⟨hm, hn⟩ := C.branch_polynomial_monic_nat_degree
    have hlt : (Polynomial.C (Polynomial.X : X.closure2[X])).natDegree < ((C.π.map κ).map Polynomial.C).natDegree := by
      rw [natDegree_C, (hm.map κ).natDegree_map, hm.natDegree_map, hn]
      exact s.β.d_pos
    refine valuation_root_le_one_of_monic P (x := t) (((hm.map κ).map _).sub_of_left (degree_lt_degree hlt)) ?_ htP
    have hr : ((aeval t).toRingHom.comp Polynomial.C).comp κ = algebraMap X.F X.L := by
      ext z
      simp [κ, ← IsScalarTower.algebraMap_apply]
    rw [aeval_aeval_eq_eval_map4, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hr, Polynomial.map_C,
      eval_sub, eval_map, eval_C, ← aeval_def, aeval_algebraMap_apply]
    simp [t]
  have hAux : LiftConsistency - ι ((P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀)) = ι (κ (C.a j₀ - C.a i₀))⁻¹ * (t - ι (P.ev t)) := by
    simp only [hT, map_div₀, map_sub, map_inv₀]
    field_simp
    ring
  have hRealization : P.ev LiftConsistency = (P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀) := by
    refine P.ev_eq_of_residue ?_
    rw [hAux, map_mul]
    exact (mul_le_of_le_one_left' (hconst _)).trans_lt (P.valuation_sub_ev_lt_one htP)
  by_cases hb : ∃ i, P.ev t = κ (C.a i)
  · right
    obtain ⟨i, hi⟩ := hb
    rw [hRealization, hi, markedSetPolynomial, Difference.factorProduct2, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold Difference.chartFactor Difference.differenceRatio
    split_ifs with hm
    · simp only [map_sub, aeval_X, aeval_C, map_div₀]
      rw [sub_self]
    · have hii := hNonzero i i₀ (fun h => hm (by rw [h]; exact w.2.2.1))
      have hJ3 := hNonzero _ _ (Ne.symm w.2.1)
      simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, map_div₀, κ, i₀, j₀] at hii hJ3 ⊢
      field_simp
      ring
  · left
    push Not at hb
    have h1 := C.branch t rfl P hx hb
    change P.ord2 (t - ι (P.ev t)) = 1 at h1
    have hPos12 : t - ι (P.ev t) ≠ 0 := fun h0 => by
      rw [h0] at h1
      simp [Place2.ord2] at h1
    rw [hRealization, hAux, P.order_mul3 (inv_ne_zero hc |> fun h => by rwa [map_inv₀]) hPos12, P.order_algebraMap, zero_add, h1]

private theorem trivialized_section_bounded (η : s.LineIndex) {k : ℕ} {f : X.K} (hf : f ∈ X.indexedComponent k) :
    (C.eventual_base_mem η).HasPoleBound2 (k * s.degreeSquaredAddRank) ((C.eventual_base_mem η).triv k f) := by
  rcases η with c | w
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_mul]
      refine Frame.bounded_of_ord_lower_bound X.closure2 X.L fun P => ?_
      simp only [Nat.cast_zero, zero_mul, Frame.triv_apply, pow_zero, mul_one]
      rcases eq_or_ne f 0 with rfl | hfNe15
      · simp [Place2.ord2]
      have h := (mem_riemann_roch_iff_effective ((_root_.map_ne_zero _).2 hfNe15)).1 (mem_descended_pluricanonical_space.1 hf)
      simpa [principal_divisor_apply] using h P
    obtain ⟨N, hN⟩ := (C.localCharts c).exists_pluricanonical_numerator s.σ.two_le hk hf
    have hd : derivativeWrt X.F X.x (C.chartX3 c) * derivativeWrt X.F (C.chartX3 c) X.x = 1 := by
      rw [mul_comm]
      exact (C.line_differential_reciprocal (.inl c)).2
    have trivialData2 : (C.eventual_base_mem (.inl c)).triv k f = aevalAeval (C.chartX3 c) (C.chartY3 c) N := by
      change f * (C.chartDerivative2 c ^ s.σ.chartDegree2 * derivativeWrt X.F (C.chartX3 c) X.x) ^ k = _
      have he := hN.eq
      rw [mul_pow, ← pow_mul, mul_comm s.σ.chartDegree2 k, ← mul_assoc]
      change f * C.chartDerivative2 c ^ (k * (8 * s.σ.g - 8)) * _ = _
      rw [← he, mul_assoc, ← mul_pow]
      exact (congrArg (_ * · ^ k) hd).trans (by rw [one_pow, mul_one])
    rw [trivialData2]
    refine (Frame.degree_bound_aeval_aeval (C.weierstrass_y_bounded (.inl c)) hN.total_degree_le).mono ?_
    unfold WeightedBasisSetup.degreeSquaredAddRank RectangleRepresentation.chartDegree2
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · refine Frame.triv_bounded_of_simple_branch_points X.closure2 X.L X.transcendental (Λ := markedSetPolynomial (Difference.differenceRatio C.a) w)
      rfl ?_ (C.order_one_or_marked_polynomial_zero w) hf
    refine (nat_degree_marked_set_polynomial_le _ w).trans ?_
    rw [Fintype.card_fin]
    unfold WeightedBasisSetup.degreeSquaredAddRank
    omega

theorem pluricanonical_frame_bounds (hT : ChartTreeHypotheses) (k : ℕ) :
    (C.selectedLineFrames hT).FrameBounds (X.indexedComponent k) k (s.σ.chartDegree2 * s.β.d) (k * s.degreeSquaredAddRank) :=
  ⟨C.line_frame_degree_le, fun η _ hf => C.trivialized_section_bounded η hf⟩

theorem extended_frame_values_bounded {f : WeightedBasisIndex s.σ.g → X.K} (hf : ∀ i, f i ∈ X.indexedComponent i.1.1) (η : s.LineIndex)
    (c : ExtendedBasisIndex s.σ.g) :
    (C.eventual_base_mem η).HasPoleBound2 ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) (C.extendedFrameValues f η c) := by
  have hp : 1 ≤ s.degreeSquaredAddRank := by
    unfold WeightedBasisSetup.degreeSquaredAddRank
    have := C.two_le
    omega
  have hw : 1 ≤ 8 * s.σ.chartDegree2 + 2 := by omega
  rcases c with i | b
  · refine (C.trivialized_section_bounded η (hf i)).mono (Nat.mul_le_mul_right _ ?_)
    exact (Finset.mem_Icc.1 i.1.2).2
  · cases b
    · exact (C.weierstrass_y_bounded η).mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    · exact (C.line_multiplier_bounded η).mono (Nat.le_mul_of_pos_left _ (by omega))

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
