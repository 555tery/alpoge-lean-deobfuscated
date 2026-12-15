/- Reading edition
Combines compatible maps of period covers with graph equation bounds to establish
isomorphism criteria for shared and linked certificates.
-/

import P.Periods.C.CertificateReductionAwayFromDivisors
import P.Periods.C.CertificatesFromBoundedThetaValues
import P.Periods.T.ThetaGraphCompatibleLinearIsomorphism
import P.Periods.G.GaloisFormsAndCertificateGraphs

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {K : AlgebraicIntermediateField2} [NumberField K] {A B : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ}
    {g q k m m' : ℕ} {F : AnalyticUniformization2 A e g}
  {F' : AnalyticUniformization2 B e g} {Y : GaloisThetaCover g q m (Points4 A (e.comp (algebraMap K AlgebraicClosureRat)))
    (pointwiseFixingSubgroup2 (e '' K))}
  {Y' : GaloisThetaCover g q m' (Points4 B (e.comp (algebraMap K AlgebraicClosureRat))) (pointwiseFixingSubgroup2 (e '' K))}

omit [NumberField K] in
private theorem AnalyticUniformization2.IsAdapted6.action_filtrationRingMap (h : F.IsAdapted6 Y) {σ : pointwiseFixingSubgroup2 (e '' K)}
    {s : absoluteFixingGroup2 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : GeometricPoints2 A) :
      Y.action σ (Points4.mapPoints A e rfl P) = Points4.mapPoints A e rfl (s • P) := by
  refine Points4.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (specMap4 e) P.toSchemeHom) =
    CategoryTheory.CategoryStruct.comp (specMap4 e) (CategoryTheory.CategoryStruct.comp
      (specMap4 (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat)) P.toSchemeHom)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z =>
    (hs z).symm]

private theorem inv_mulVec_mulVec {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem AnalyticUniformization2.IsAdapted6.isomorphic_of_equivariant_period_equiv (h : F.IsAdapted6 Y) (h' : F'.IsAdapted6 Y')
    {U : RealCoordinatePair (Fin g) ≃ₗ[ℝ] RealCoordinatePair (Fin g)}
    (u : Y.IsCompatibleMap Y' U) (u' : Y'.IsCompatibleMap Y U.symm) : AreIsomorphic A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.isPeriodMatrix.exists_period_map_equiv
  obtain ⟨P', hP'⟩ := Y'.cover.isPeriodMatrix.exists_period_map_equiv
  obtain ⟨T, hT⟩ := u.linear
  have jet_block_map_eq_top (z) : ∃ a, N *ᵥ periodMap Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) :
    toLin' (N' * T * N⁻¹) (N *ᵥ periodMap Y.cover.Ω a) = N' *ᵥ periodMap Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, inv_mulVec_mulVec hN, ← mulVec_mulVec, ← hT,
      LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := jet_block_map_eq_top z
    obtain ⟨b, rfl⟩ := jet_block_map_eq_top w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, inv_mulVec_mulVec hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine galois_descent_of_period_matrices.isomorphic_of_equivariant_period_equiv F F' (.ofInjectiveEndo _ inj) (fun z =>
    ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := jet_block_map_eq_top z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := jet_block_map_eq_top z
    obtain ⟨b, rfl⟩ := jet_block_map_eq_top w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := exists_complex_aut_lifting_aut e s.1
    let τ : pointwiseFixingSubgroup2 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.action_filtrationRingMap (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.action_filtrationRingMap (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (symplecticIndex g → ℝ) ≃ₗ[ℝ] RealCoordinatePair (Fin g)}
    {E E' a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ}
  {U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)}

omit [NumberField K] in
private theorem AnalyticUniformization2.IsSymplecticFrame.integral_of_map_eq_zero (form : F.IsSymplecticFrame Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ periodMap Y.cover.Ω x)) {x : symplecticIndex g →
      ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : symplecticIndex g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.riemann_form.2.1 (by simpa using hc)⟩

theorem AnalyticUniformization2.IsAdapted6.isCompatibleLift_of_intertwining (h : F.IsAdapted6 Y) (h' : F'.IsAdapted6 Y') (hNoeth : N.det ≠ 0)
    (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ periodMap Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ periodMap Y'.cover.Ω x))
      (form : F.IsSymplecticFrame Y.cover.Ω N T E)
    (hIsForm2 : F'.IsSymplecticFrame Y'.cover.Ω N' T' E') (linear : IntertwinesComplex F.complex F'.complex a)
    (conjugate : ∀ s, Intertwines2 (F.law s) (F'.law s) a a) (hU : ∀ x,
      U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.IsCompatibleMap Y' U := by
  have kernel (v) (hWitness : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.integral_of_map_eq_zero map hWitness
    rw [hU, map', hIsForm2.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ hWitness hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (intertwiner_iff_period_matrix_map F.riemann_form F'.riemann_form).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM,
      ← inv_mulVec_mulVec hN' (periodMap _ _), hU,
      hIsForm2.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.exists_hom_of_complex_intertwiner F' linear
  have point (c : symplecticIndex g → ℚ) :
    Y.cover.map (T fun i => c i) = Points4.mapPoints A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : symplecticIndex g → ℚ) :
    Y'.cover.map (U (T fun i => c i)) = Points4.mapPoints B e rfl (φ (F.torsion c)) := by
    rw [hU, map', hIsForm2.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := exists_restriction_to_alg_closure e σ.1
  let s : absoluteFixingGroup2 K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at hWitness
  obtain ⟨c, hc⟩ := form.integral_of_map_eq_zero map hWitness
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i =>
    (c i : ZMod n)) i)
  have law := (F.hGaloisAction s n c c').2 (funext hc').symm
  rw [point, h.action_filtrationRingMap hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.action_filtrationRingMap hs, (AnalyticUniformization2.intertwinesGalois_iff hφ hφ s).1 (conjugate s) n c, law,
    ← point', this]

omit [NumberField K] in
theorem GaloisThetaCover.IsCompatibleMap.exists_bounded_isogeny (u : Y.IsCompatibleMap Y' U) (hNoeth : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ periodMap Y.cover.Ω x))
      (form : F.IsSymplecticFrame Y.cover.Ω N T E)
    (hIsForm2 : F'.IsSymplecticFrame Y'.cover.Ω N' T' E') (hE : IsPolarizationForm F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.IsHomogeneousRelationMap Y' (4 ^ H) (Y.correspondenceGraph2 Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, hOmegaPos, hM, second⟩ := F.exists_period_matrix_of_pos_form (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt,
        transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by
        norm_num))))).add_posSemidef small)
  refine u.exists_packed_graph_closure (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) hOmegaPos (fun v =>
    ?_) (fun v hWitness => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, inv_mulVec_mulVec hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.integral_of_map_eq_zero map hWitness
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, hIsForm2.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec,
      dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose,
        smul_eq_mul]
    ring

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open Matrix

theorem ThetaCertificate2.PresentsVariety2.isomorphic_of_equivariant_period_equiv {K : AlgebraicIntermediateField2} {g k m : ℕ} {c : ThetaCertificate2 g k m}
    {A B : AbelianVariety5 K}
    (h : c.PresentsVariety2 A) (h' : c.PresentsVariety2 B) : AreIsomorphic A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  isomorphic_of_same_coordinates a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem isomorphic_of_linked_certificates : ChartInputsImplyIsomorphism := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' hTorsion21 hLink3 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := hTorsion21.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_realization2 hTorsion21 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_realization2 hLink3 he
  obtain ⟨U, u, u'⟩ := (link.certificate_correspondence_image v hTorsion21.dvd t t').exists_compatible_linearEquiv (by
    convert link.symm.certificate_correspondence_image v' hTorsion21.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ =>
      ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.of_isomorphic (s.isomorphic_of_equivariant_period_equiv s' u u')).of_isomorphic (a.isomorphic_of_equivariant_period_equiv a₀)).isomorphic_of_equivariant_period_equiv b

theorem PolarizationComparisonBound.comparison_bound_of_power_bound {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : PolarizationComparisonBound β H) :
    IsogenyChartInputBound β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg additional_joint_input_proof hg good v v' hTorsion21 hLink3 a b iso
  obtain ⟨e, -, -, he, -⟩ := hTorsion21.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_realization2 hTorsion21 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_realization2 hLink3 he
  obtain ⟨χ, hχ⟩ := exists_cyclotomicCharacter K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.exists_polarization_of_uniformization Y.cover hN map
  obtain ⟨T', E', hIsForm2, hEPrime⟩ := F'.exists_polarization_of_uniformization Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, hNormBound8⟩ :=
    h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), additional_joint_input_proof⟩ (fun w D lt =>
      (a₀.isomorphic_of_equivariant_period_equiv a).inertiaFixesTorsion_of_isomorphic (good.2 w D lt)) B₀ F' χ E E' hχ hE hEPrime
    (s.galois_action_preserves_form_up_to_mul map form hχ) (s'.galois_action_preserves_form_up_to_mul map' hIsForm2 hχ)
    (((b.of_isomorphic iso).of_isomorphic (a₀.isomorphic_of_equivariant_period_equiv a)).isomorphic_of_equivariant_period_equiv b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (symplecticIndex g) (symplecticIndex g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (symplecticIndex g) (symplecticIndex g) S}
    (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p,
      ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.isCompatibleLift_of_intertwining s' hN hN' map map' form hIsForm2 linear conjugate hU
  have u' := s'.isCompatibleLift_of_intertwining s hN' hN map' map hIsForm2 form (swap linear) (fun γ =>
    (swap (conjugate γ).symm).symm) hU'
  refine ThetaCertificate2.valuationLogChartInputs_of_compatible_lifts v v' (((dvd_mul_right q q).mul_right _).trans hTorsion21.dvd) t t' u
    u'
    (u.exists_bounded_isogeny hN map form hIsForm2 hE hEPrime.alternating hU small)
    (u'.exists_bounded_isogeny hN' map' hIsForm2 form hEPrime hE.alternating hU' ?_)
  convert hNormBound8.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear,
    transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul,
      Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end Reduction24

end
