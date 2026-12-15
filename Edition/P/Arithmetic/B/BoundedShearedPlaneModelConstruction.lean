/- Reading edition
Chooses a small integral shear with nonzero leading specialization and combines
coefficient estimates to construct a bounded plane model preserving transformed solutions.
-/

import P.Arithmetic.B.BivariateShearHouseBounds
import P.Arithmetic.S.ShearPreservesCurveFieldGenerators
import P.Arithmetic.B.BoundedIntegralPolynomialMultiple
import P.Arithmetic.B.BoundedDerivativeBezoutRelation
import P.Arithmetic.B.BoundedSeparablePolynomialCover

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.boundedShearedPlaneModel
open NumberField Polynomial IntermediateField Module PlaneModel2 D

theorem exists_small_shear_nonzero {R : Type} [CommRing R] [IsDomain R] [CharZero R] (G : MvPolynomial (Fin 2) R)
    (hGNonneg : G ≠ 0) : ∃ κ ≤ G.totalDegree, (topDegreeSpecialization G G.totalDegree).eval (κ : R) ≠ 0 := by
  classical
  set N := G.totalDegree with hN
  have hNonzero : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hGNonneg (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨d, hd, hDLe3⟩ := Finset.exists_mem_eq_sup G.support hNonzero (fun s ↦ s.sum fun _ e ↦ e)
  have hDegreeEq10 : d 0 + d 1 = N := by
    have h : N = d.sum fun _ e ↦ e := hDLe3
    rw [h, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hcoeff : (topDegreeSpecialization G N).coeff (d 0) = G.coeff d := by
    rw [topDegreeSpecialization, finset_sum_coeff, Finset.sum_eq_single d]
    · rw [if_pos hDegreeEq10, coeff_monomial, if_pos rfl]
    · intro b _ hBounded3
      split_ifs with h
      · rw [coeff_monomial, if_neg]
        intro h0
        apply hBounded3
        ext k
        fin_cases k
        · exact h0
        · show b 1 = d 1
          omega
      · rfl
    · intro h
      exact absurd hd h
  have hp0 : topDegreeSpecialization G N ≠ 0 := fun h ↦ by
    have h' := hcoeff
    rw [h, coeff_zero] at h'
    exact (MvPolynomial.mem_support_iff.mp hd) h'.symm
  have hdeg : (topDegreeSpecialization G N).natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun b hb ↦ by
    have := sum_exponents_le_of_total_degree_le2 le_rfl hb
    split_ifs
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  by_contra imported_bound_spec
  push_neg at imported_bound_spec
  have hsub : ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : R))).val ⊆ (topDegreeSpecialization G N).roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [mem_roots hp0]
    exact imported_bound_spec k (by rw [Finset.mem_range] at hk; omega)
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

theorem sheared_height_le_cubic_bound (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1) ≤
      6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  have hDerivAux : 1 ≤ (d : ℝ) * (H + 1) := by nlinarith
  have h1 : 2 * (δ : ℝ) + 2 ≤ 2 * ((δ : ℝ) + 2) := by linarith
  have h2 : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ 2 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ 2 * (d : ℝ) * (H + 1) := by positivity
    nlinarith
  have h3 : (δ : ℝ) * (δ + 2) + 1 ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h4 : (δ : ℝ) * (δ + 2) + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have h5 : ((δ : ℝ) + 2) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (d * (H + 1)) := le_mul_of_one_le_right (by positivity) hDerivAux
    nlinarith
  calc (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1)
      ≤ (2 * ((δ : ℝ) + 2)) * (3 * (d * ((δ : ℝ) + 2) ^ 2 * (H + 1))) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by ring

theorem model_height_le_pow_twenty (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ ((δ : ℝ) * d + 2) ^ 20 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  set u : ℝ := (δ : ℝ) + 2 with hu
  set D : ℝ := (d : ℝ) with hD
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hDerivAux : 1 ≤ D * (H + 1) := by nlinarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) = 2 * (δ : ℝ) ^ 3 := by push_cast; ring
  have hUnit : 2 * (δ : ℝ) ^ 3 ≤ 2 * u ^ 3 := by gcongr; linarith
  have hOneLeCube2 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hU9 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hP : 1 ≤ D * u ^ 6 * (H + 1) := by
    have : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    nlinarith
  have hlog : Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤ 9 * (D * u ^ 6 * (H + 1)) := by
    have h := Real.log_le_sub_one_of_pos (x := 4 * (2 * (δ : ℝ) ^ 3) + 4) (by positivity)
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  have hLambdaLower : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) ≤ 7 * (D * u ^ 6 * (H + 1)) := by
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  rw [hn]
  have hsum : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤
      16 * (D * u ^ 6 * (H + 1)) := by linarith
  have hnn : 0 ≤ u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) := by
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 4 * (2 * (δ : ℝ) ^ 3) + 4 by
      nlinarith [pow_nonneg (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ) 3])
    have h2 : 0 ≤ 6 * D * u ^ 3 * (H + 1) + 1 := by nlinarith
    nlinarith
  have hWitness : u ≤ (δ : ℝ) * D + 2 := by rw [hu]; nlinarith
  have hValEq3 : D ≤ (δ : ℝ) * D + 2 := by nlinarith
  have hv1 : 1 ≤ (δ : ℝ) * D + 2 := by linarith
  calc 2 * (δ : ℝ) ^ 3 * (u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4))
      ≤ 2 * u ^ 3 * (16 * (D * u ^ 6 * (H + 1))) := mul_le_mul hUnit hsum hnn (by nlinarith)
    _ = 32 * D * u ^ 9 * (H + 1) := by ring
    _ ≤ u ^ 4 * D * u ^ 9 * (H + 1) := by
        have : (32 : ℝ) ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hu3 4]
        gcongr
    _ = D * u ^ 13 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) * ((δ : ℝ) * D + 2) ^ 13 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * D + 2) ^ 14 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) ^ 20 * (H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv1 (by norm_num)) (by linarith)

theorem planeModel_sized_mono {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : PlaneModel2.Sized2 P n Λ) (hΛ : Λ ≤ Λ') : PlaneModel2.Sized2 P n Λ' :=
  ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun j ↦ ((h.2 k).2 j).trans hΛ⟩⟩

set_option maxHeartbeats 800000 in
theorem normalize_with_positions (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers) (G : MvPolynomial (Fin 2) K)
    (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] (x y : Ω) (d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) (Λ : ℝ)
    (hΛ : ((δ : ℝ) * d + 2) ^ 20 * (H + 1) ≤ Λ) (c : 𝓞 K) (hc : c ≠ 0) (G₀ : MvPolynomial (Fin 2) (𝓞 K))
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (c : K) * G)
    (hHouseBound : ∀ toExponent2, Real.log (max 1 (house ((G₀.coeff toExponent2 : 𝓞 K) : K))) ≤ 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1))
    (hδ : G.totalDegree ≤ δ) (hgen : IsPlaneFunctionFieldModel (MvPolynomial.map i G) x y) :
    ∃ (M : ImportedModel K δ Λ) (C : SaturatedFiltration Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ Λ ∧ C.t = x - κ * y ∧
      M.ForGenericSequence i C (algebraMap AlgNumbers Ω (i a₀) * y) ∧ DegreeBound3 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value2 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0 := by
  obtain ⟨hirr, hx, hxy, hRoot5⟩ := hgen
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* AlgNumbers := i.comp (algebraMap (𝓞 K) K) with hF4
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h ↦ Polynomial.map_injective f hf h
  have hCastC : (c : K) ≠ 0 := fun h ↦ hc (halg (by simpa using h))
  have hFEq2 : MvPolynomial.map f G₀ = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [hF4, ← MvPolynomial.map_map, hG₀, map_mul, MvPolynomial.map_C]
  have hIrred : Irreducible (MvPolynomial.map f G₀) := by
    rw [hFEq2]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero i).mpr hCastC)).map MvPolynomial.C)).mpr hirr
  have hAevalZero3 : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) = 0 := by rw [hFEq2, map_mul, hRoot5, mul_zero]
  have hGNe4 : G₀ ≠ 0 := fun h ↦ hIrred.ne_zero (by rw [h, map_zero])
  have hTotalDegLe : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hδ)
  set N := G₀.totalDegree with hNSpec
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hNBound : N = 0 := by omega
    have hc0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hNBound
    rw [hc0, MvPolynomial.map_C] at hIrred
    by_cases hz : f (G₀.coeff 0) = 0
    · exact hIrred.ne_zero (by rw [hz, map_zero])
    · exact hIrred.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  have hδ1 : 1 ≤ δ := hN1.trans hTotalDegLe
  obtain ⟨κ, hLogLower2, ha0⟩ := exists_small_shear_nonzero G₀ hGNe4
  set a₀ : 𝓞 K := (topDegreeSpecialization G₀ N).eval (κ : 𝓞 K) with ha₀
  set g := shearMatrix G₀ N a₀ κ with hg
  obtain ⟨hMon, hgEq2⟩ := sheared_monic_and_natDegree G₀ N a₀ (κ : 𝓞 K) hN1 le_rfl
  have hDegree : DegreeBound3 g N := sheared_coeff_degree_bound G₀ N a₀ (κ : 𝓞 K) le_rfl
  have hA : f a₀ ≠ 0 := (map_ne_zero_iff f hf).mpr ha0
  have hA' : algebraMap AlgNumbers Ω (f a₀) ≠ 0 := (_root_.map_ne_zero _).mpr hA
  have hRealization : MvPolynomial.eval₂ ((algebraMap AlgNumbers Ω).comp f) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) =
        MvPolynomial.eval₂ ((algebraMap AlgNumbers Ω).comp f) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rw [← h, hAevalZero3]
  have hVal2 : g.eval₂ (eval₂RingHom ((algebraMap AlgNumbers Ω).comp f) (x - κ * y)) (algebraMap AlgNumbers Ω (f a₀) * y) = 0 := by
    have h := eval_sheared_polynomial ((algebraMap AlgNumbers Ω).comp f) G₀ N (κ : 𝓞 K) hN1 le_rfl (x - κ * y) y
    rw [map_natCast, sub_add_cancel, hRealization, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hA'
    · exact h
  have hStepError := transcendental_shear_of_monic_relation f g hMon x y (f a₀) hA κ hx hVal2
  have hCurveAux5 := adjoin_sheared_pair_eq_top x y (f a₀) hA κ hxy
  have hIrredAux := irreducible_sheared_polynomial f G₀ N κ hN1 le_rfl hA hIrred
  have hNormSq : MvPolynomial.aeval ![x - κ * y, algebraMap AlgNumbers Ω (f a₀) * y] (bivariateToMvPolynomial2 (g.map (mapRingHom f))) = 0 := by
    rw [aeval_nestedToBivariate_map]
    exact hVal2
  obtain ⟨C', hCurveSpec2, hCurveDegree⟩ := exists_analytic_tangent_curve _ _ _ 0 hStepError hCurveAux5 hNormSq hIrredAux
  have hDegreeComparison2 : C'.coveringDegree = N := by
    rw [hCurveDegree, bivariateToNested_nestedToBivariate, natDegree_map_eq_of_injective hfK, hgEq2]
  have heq : AlgNumbers⟮x - κ * y⟯ = AlgNumbers⟮C'.t⟯ := by
    rw [hCurveSpec2, map_zero, sub_zero]
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · have h := inv_mem (mem_adjoin_simple_self AlgNumbers (x - κ * y)⁻¹)
      rwa [inv_inv] at h
    · exact inv_mem (mem_adjoin_simple_self AlgNumbers _)
  have hfin : FiniteDimensional AlgNumbers⟮x - κ * y⟯ Ω := by rw [heq]; exact C'.finite
  have : coordinateData.V.hasGraphSizeBound AlgNumbers Ω := ⟨⟨x - κ * y, hStepError, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgNumbers Ω).injective
  have hsep : FunctionFields.IsSeparatingElement AlgNumbers (x - κ * y) := ⟨hStepError, inferInstance⟩
  let C : SaturatedFiltration Ω := ⟨x - κ * y, hStepError, hfin, FunctionFields.derivativeWrt AlgNumbers (x - κ * y), FunctionFields.derivative_self hsep⟩
  have hDegreeAux5 : C.coveringDegree = N := by
    show finrank AlgNumbers⟮x - κ * y⟯ Ω = N
    rw [heq]
    exact hDegreeComparison2
  have hEvalAux23 : Function.Injective (aeval C.t : AlgNumbers[X] →ₐ[AlgNumbers] Ω) := transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) = eval₂RingHom ((algebraMap AlgNumbers Ω).comp f) C.t := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_ <;> simp
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (algebraMap AlgNumbers Ω (f a₀) * y) = 0 := by
    rw [eval₂_map, hcomp]
    exact hVal2
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.coveringDegree := by
    rw [natDegree_map_eq_of_injective hfK, hgEq2, hDegreeAux5]
  have hAdjunction := separable_map_of_monic_generator_relation C (g.map (mapRingHom f)) (hMon.map _) _ hp0 hpdeg hCurveAux5
  rw [Polynomial.map_map] at hAdjunction
  set L₀ : ℝ := 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) with hLogEstimate
  have hLBound : 0 ≤ L₀ := by positivity
  have hE : ∀ toExponent2, house ((G₀.coeff toExponent2 : 𝓞 K) : K) ≤ Real.exp L₀ := fun toExponent2 ↦ by
    have h := hHouseBound toExponent2
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  have hDegLeDelta : N ≤ δ := hTotalDegLe
  obtain ⟨hUpperBound10, hgs⟩ := shear_coefficient_and_house_norm_bounds G₀ hN1 hDegLeDelta le_rfl hLogLower2 (Real.one_le_exp hLBound) hE
  set wittMat : ℝ := 2 * Real.exp L₀ * ((δ : ℝ) + 1) ^ (δ + 2) with hBb
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have hOneLeMat : 1 ≤ wittMat := by
    have h1 : 1 ≤ ((δ : ℝ) + 1) ^ (δ + 2) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L₀ := Real.one_le_exp hLBound
    rw [hBb]; nlinarith
  have hLogB : Real.log wittMat ≤ L₀ + δ * (δ + 2) + 1 := by
    rw [hBb, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
    have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
      linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
    have h3 : ((δ + 2 : ℕ) : ℝ) * Real.log ((δ : ℝ) + 1) ≤ ((δ : ℝ) + 2) * δ := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  set logBound4 : ℝ := 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) with hLogBoundDef3
  have hLogBoundNonneg5 : 0 ≤ logBound4 := by positivity
  have hMulLogLe2 : (2 * δ + 2 : ℕ) * Real.log wittMat ≤ logBound4 := by
    have h := sheared_height_le_cubic_bound δ d hδ1 hd H hH
    have h0 : 0 ≤ Real.log wittMat := Real.log_nonneg hOneLeMat
    calc ((2 * δ + 2 : ℕ) : ℝ) * Real.log wittMat ≤ (2 * (δ : ℝ) + 2) * (L₀ + δ * (δ + 2) + 1) := by
          push_cast; exact mul_le_mul_of_nonneg_left hLogB (by positivity)
      _ ≤ logBound4 := h
  have hsize : ∀ k j, Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ logBound4 := fun k j ↦ by
    have h1 := (house_coeff_coeff_le_house_sum g k j).trans hgs
    calc Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ Real.log (wittMat ^ (2 * δ + 2)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ hOneLeMat) h1)
      _ = (2 * δ + 2 : ℕ) * Real.log wittMat := Real.log_pow _ _
      _ ≤ logBound4 := hMulLogLe2
  have hLogA2 : Real.log (max 1 (house (a₀ : K))) ≤ logBound4 := by
    calc Real.log (max 1 (house (a₀ : K))) ≤ Real.log wittMat := Real.log_le_log (by positivity) (max_le hOneLeMat hUpperBound10)
      _ ≤ (2 * δ + 2 : ℕ) * Real.log wittMat := le_mul_of_one_le_left (Real.log_nonneg hOneLeMat) (by
          push_cast; linarith)
      _ ≤ logBound4 := hMulLogLe2
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := fun k ↦ by
    rw [hgEq2]
    by_cases hk : g.coeff k = 0
    · rw [hk, natDegree_zero]; exact Nat.zero_le _
    · have h := hDegree k hk
      have : N - k ≤ δ * (N - k) := Nat.le_mul_of_pos_left _ hδ1
      omega
  obtain ⟨B, Δ, hBezout, hΔ, hDerivation2, hDeltaBounds⟩ := exists_sized_derivative_bezout_relation g δ logBound4 hLogBoundNonneg5 hMon (by rw [hgEq2]; exact hN1)
    (by rw [hgEq2]; exact hDegLeDelta) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), hEvalAux23.comp hfK, hAdjunction⟩
  have hLambdaLower : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (logBound4 + 1) := by positivity
  obtain ⟨R, hRBound5, hFiltration, hRSpec3⟩ := exists_sized_separable_pow_multiple Δ (2 * δ ^ 3) _ hLambdaLower hΔ hDeltaBounds
  have hIneq := model_height_le_pow_twenty δ d hδ1 hd H hH
  have hPowLeLambda : ((δ : ℝ) + 2) ^ 3 * (logBound4 + 1) ≤ Λ := by
    have hLogNonneg : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hn : (1 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * δ ^ 3 := by have := Nat.one_le_pow 3 δ hδ1; omega
      exact_mod_cast this
    have h := le_mul_of_one_le_left (add_nonneg hLambdaLower hLogNonneg) hn
    linarith
  have hLogBoundLe : logBound4 ≤ ((δ : ℝ) + 2) ^ 3 * (logBound4 + 1) := by
    have : 1 ≤ ((δ : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hLambdaBound10 : ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (logBound4 + 1) + Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ Λ :=
    hIneq.trans hΛ
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hgSized : PlaneModel2.Sized2 g (2 * δ ^ 3) Λ := by
    refine ⟨by rw [hgEq2]; nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ], fun k ↦ ⟨?_, fun j ↦
      (hsize k j).trans (hLogBoundLe.trans hPowLeLambda)⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [hgEq2]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  have hCardAux9 : DegreeBound3 g g.natDegree := by rw [hgEq2]; exact hDegree
  refine ⟨⟨g, B, Δ, R, hMon, by rw [hgEq2]; exact hDegLeDelta, hw, hBezout, hΔ, hRBound5, hFiltration,
    ⟨hgSized, planeModel_sized_mono hDerivation2 hPowLeLambda, planeModel_sized_mono hDeltaBounds hPowLeLambda, planeModel_sized_mono hRSpec3 hLambdaBound10⟩⟩,
    C, κ, a₀, hLogLower2.trans hDegLeDelta, ha0, hLogA2.trans (hLogBoundLe.trans hPowLeLambda), rfl, ⟨hVal2, hCurveAux5, hDegreeAux5.trans hgEq2.symm⟩,
    hCardAux9, ?_⟩
  intro P hP
  have h := eval_sheared_polynomial (algebraMap (𝓞 K) K) G₀ N (κ : 𝓞 K) hN1 le_rfl (P 0 - κ * P 1) (P 1)
  rw [map_natCast, sub_add_cancel] at h
  have hP' : (![P 0, P 1] : Fin 2 → K) = P := by
    funext k
    fin_cases k <;> rfl
  have hEvalZero3 : MvPolynomial.eval₂ (algebraMap (𝓞 K) K) ![P 0, P 1] G₀ = 0 := by
    rw [hP', ← MvPolynomial.eval_map, hG₀, map_mul, MvPolynomial.eval_C, hP, mul_zero]
  rw [hEvalZero3, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ((map_ne_zero_iff _ halg).mpr ha0)
  · exact h

theorem _root_.ArithmeticCore.EffectiveDiophantineBounds.exists_siegel_model_of_generators : boundedShearedPlaneModel := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  obtain ⟨m, G₀, hm, hG₀, -, hHouseBound⟩ := exists_bounded_integral_multiple2 G δ H hδ hH
  have hHNonneg : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show StatementData.ht (0 : K) = 0 by simp [StatementData.ht, Height.logHeight₁_zero]] at h
  have hm0 : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have hScaling : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (((m : 𝓞 K) : K)) * G := by
    rw [hG₀, MvPolynomial.smul_eq_C_mul]
    simp
  exact normalize_with_positions δ K i G Ω x y (finrank ℚ K) Module.finrank_pos H hHNonneg _ (by push_cast; exact le_rfl) (m : 𝓞 K) hm0 G₀
    hScaling hHouseBound hδ hgen

end ArithmeticCore.EffectiveDiophantineBounds.boundedShearedPlaneModel
