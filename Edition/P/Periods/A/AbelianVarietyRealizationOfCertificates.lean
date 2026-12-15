/- Reading edition
Constructs an action on complex points and uses projectively stable coordinates to realize
a standard certificate satisfying additional vanishing and root-of-unity conditions.
-/

import P.Periods.T.ThetaCertificatesForPeriodRepresentations
import P.Periods.I.InertiaThetaBoundsAndLatticeSpanning
import P.Periods.P.PeriodMatricesAndThetaTableCriterion

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : GaloisThetaCover g q m C Γ} {Y' : GaloisThetaCover g q m' C' Γ}

noncomputable def GaloisThetaSystem2.ofSurjective2 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω) (q₀ : q ≠ 0)
    (j : RealCoordinatePair (Fin g) →+ C)
    (hSurj28 : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l,
      a = integerToRealPair l) (exponent : ∀ l, j (q • integerToRealPair l) = 0) :
    GaloisThetaSystem2 g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  isPeriodMatrix := h
  ne_zero := q₀
  surjective := hSurj28
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨theta7 Ω, h.theta_is_theta_form, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • integerToRealPair l = integerToRealPair (16 • l) from (map_nsmul (integralPairHom g) 16 l).symm]
      refine (h.theta_lattice_translation _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem exists_scalar_iff_cross_mul_eq {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem eval_smul_of_isHomogeneous13 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ)
    (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem exists_homogeneous_of_weighted_sum (w : (Fin d → Fin m) → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ =>
    IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _,
      fun x => by simp⟩

theorem exists_monomial_expansion3 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) :
    ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := BoxCounting.exists_monomial_expansion5 _ Q h
  exact ⟨w, fun x => by simp⟩

theorem certificate_denominator_ne_zero (k₀ : k ≠ 0) : certificateDenominator g k ≠ 0 := by
  unfold certificateDenominator relationDegree2
  positivity

namespace GaloisThetaCover

theorem coord_ne_zero6 (a : RealCoordinatePair (Fin g)) : Y.coord11 a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.isCover.exists_importedModel
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem map_eq_iff_proportional {a b : RealCoordinatePair (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.coord11 a i = c * Y.coord11 b i := by
  obtain ⟨f, Λ, h⟩ := Y.isCover.exists_importedModel
  obtain ⟨P, hP⟩ := Y.cover.isPeriodMatrix.exists_period_map_equiv
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i =>
    ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem action_map_eq_iff {σ : Γ} {a b : RealCoordinatePair (Fin g)} :
    Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.coord11 a i) = c * Y.coord11 b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => coord_ne_zero6 a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (map_eq_iff_proportional.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def certificatePointToReal (l : TableIndex g k) : RealCoordinatePair (Fin g) :=
  (16 : ℝ)⁻¹ • scaledLatticePoint (certificateDenominator g k) (integerRepresentatives l)

theorem MatchesCertificate.coord11 {e : AlgebraicClosureRat →+* ℂ} {c : ThetaCertificate2 g k m} (h : Y.MatchesCertificate e c) (l i) :
    Y.coord11 (certificatePointToReal l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (nsmul_inv_smul2 (n := 16) (by decide) _)).trans (h i l)

theorem map_certificate_point (k₀ : k ≠ 0) (hq : q ∣ k) {l : TableIndex g k} {x t}
    (h : integerRepresentatives l = x + (16 * k * certificateDenominator g k) • t) :
    Y.cover.map (certificatePointToReal l) = Y.cover.map (((16 * certificateDenominator g k : ℕ) : ℝ)⁻¹ • integerToRealPair
      x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (certificateDenominator g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (certificate_denominator_ne_zero k₀)
  have e : certificatePointToReal l = ((16 * certificateDenominator g (q * r) : ℕ) : ℝ)⁻¹ • integerToRealPair x +
    r • q • integerToRealPair t := by
    rw [certificatePointToReal, scaledLatticePoint, h, lattice_cast_add,
      show integerToRealPair (_ • t) = _ • integerToRealPair t from map_nsmul (integralPairHom g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem exists_certificate_index_of_torsion (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * certificateDenominator g k) • P = 0) :
    ∃ l : TableIndex g k, Y.cover.map (certificatePointToReal l) = P := by
  have M₀ := certificate_denominator_ne_zero (g := g) k₀
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := exists_residue_translation (m := 16 * k * certificateDenominator g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show integerRepresentatives (0 : TableIndex g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (map_certificate_point k₀ hq (x := x) (t := -t) (by
    rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end GaloisThetaCover

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaAlgebraization ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

open CategoryTheory in
private theorem exists_stabilizer_action_on_points {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ) :
    ∃ φ : pointwiseFixingSubgroup2 (e '' K) →* Module.End ℤ (Points4 A (e.comp (algebraMap K AlgebraicClosureRat))),
      ∀ σ P, (φ σ P).toSchemeHom = specMap4 (σ.1 : ℂ →+* ℂ) ≫ P.toSchemeHom :=
  ⟨{ toFun σ :=
    (Points4.mapPoints A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z =>
    σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => Points2.ext (A := Abelian2.toVariety4 A) (by
       change specMap3 (RingHom.id ℂ) ≫ P.toSchemeHom = _
       simp [specMap3]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => Points2.ext (A := Abelian2.toVariety4 A) (by
       change specMap3 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.toSchemeHom =
         specMap3 (σ.1 : ℂ →+* ℂ) ≫ specMap3 (τ.1 : ℂ →+* ℂ) ≫ P.toSchemeHom
       simp [specMap3]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem exists_variety_of_stable_coordinates (K : AlgebraicIntermediateField2) [NumberField K] {e : AlgebraicClosureRat →+* ℂ}
    {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : ProjectiveLatticeUniformization e Λ f) (hFixed67 : ∀ σ : pointwiseFixingSubgroup2
      (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : AbelianVariety5 K) (F : AnalyticUniformization2 A e g) (c : importedCharts A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, RepresentsPoint3 e y (f z) → ∃ P,
        Points4.mapPoints A e rfl P = F.exp (T z)) ∧
        (∀ (P : GeometricPoints2 A) y z, Points4.mapPoints A e rfl P = F.exp (T z) →
          (c.HasChartCoordinates P.toSchemeHom y ↔ RepresentsPoint3 e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z',
          (F.exp (T z')).toSchemeHom = specMap4 σ ≫ (F.exp (T z)).toSchemeHom →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.exists_abelianVariety_realization K fun σ hσ => by
    let τ : pointwiseFixingSubgroup2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine exists_additive_theta_conjugation tor (hFixed67 τ).2 (fun w => ?_) (hFixed67 τ).1
    obtain ⟨z, a, q⟩ := (hFixed67 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (conjugate_scalar_ne_zero tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dimension6 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.dimension_eq_complex_finrank tor).trans (by simp)
  obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.exists_linear_equiv_from_exp tor (w := F.exp) ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.hSegment, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.geometric_point_iff_algebraic_coords z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).coordinates_iff_unit_smul.1 (ProjectiveCoordinateCover.HasProjectiveCoords.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      ProjectiveCoordinateCover.HasProjectiveCoords.descend4 c (algebraMap K AlgebraicClosureRat) e (P := (u z).toOverHom)
      ((hu.co z).coordinates_iff_unit_smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      geometric_point_embedding_injective B e ((Points2.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := ProjectiveCoordinateCover.HasProjectiveCoords.map c σ (hu.co z)
    obtain ⟨a, ha⟩ :=
      (hu.co z').coordinates_iff_unit_smul.1 (show c.HasProjectiveCoords (u z').toSchemeHom _ from (congrArg
      (c.HasProjectiveCoords · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem ThetaCertificate2.IsValidCertificate3.exists_realization2 {K : AlgebraicIntermediateField2} [NumberField K] {g k m n q R : ℕ}
    {c : ThetaCertificate2 g k m} {ζ : AlgebraicClosureRat}
    (v : c.IsValidCertificate3 K n) (hTorsion21 : c.TableCompatibility3 ζ q R) {e : AlgebraicClosureRat →+* ℂ}
      (he : e ζ = expPiI (1 / (certificateDenominator g k : ℂ) ^ 2)) :
    ∃ (A : AbelianVariety5 K) (F : AnalyticUniformization2 A e g) (Y : GaloisThetaCover g q m _ _),
      c.PresentsVariety2 A ∧ F.IsAdapted6 Y ∧ Y.MatchesCertificate e c := by
  have k₀ := v.ne_zero
  have M₀ : certificateDenominator g k ≠ 0 := by
    unfold certificateDenominator relationDegree2
    positivity
  obtain ⟨Ω, κ, hPeriod, hPeriodMod, table⟩ :=
    hTorsion21.table.exists_period_presentation M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : scaledLatticePoint (certificateDenominator g k)
    (integerRepresentatives (0 : BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k))) = 0 :=
    (congrArg _ lattice_cast_zero).trans (smul_zero _)
  have hy (b) : Reduction24.thetaNullValue 8 Ω b = κ * e (c.thetaNullValue b) := by
    obtain ⟨b', q⟩ := exists_scaled_division_index (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, theta_coord_eq_translate hPeriod, twisted_translate, real_symplectic_zero_right,
      zero_add, torsion_point_eq_inv_smul_lattice b', q,
      show integerToRealPair ((2 * k) • integerRepresentatives b) = (2 * k) • integerToRealPair
        (integerRepresentatives b) from map_nsmul (integralPairHom g) _ _, Reduction24.thetaNullValue,
        torsion_point_eq_inv_smul_lattice]
    simp only [Complex.ofReal_zero, mul_zero, exp_pi_i_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotientPeriodRepresentation hPeriod k₀ (L := c.classLattice2) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_algebraic_theta_basis hPeriodMod M₀ (dvd_mul_right _ _) (fun b => by
    rw [show Reduction24.thetaNullValue 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ hPeriodMod]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.hSpanning4.trans (by
      simp only [c.isSymplecticOrthogonal_iff k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.exists_importedModel
  have cone := @h.span_relations_iff2 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := hPeriod.exists_period_map_equiv
  have hOrigin : RepresentsPoint3 e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : pointwiseFixingSubgroup2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, interp, coord, conj⟩ := exists_variety_of_stable_coordinates K tor
    fun σ => ⟨hOrigin.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.hLattice15.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.hLattice15.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have hSurj28 : Function.Surjective j := F.exponential.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans hTorsion21.dvd
  have exponent (l) : j (q • integerToRealPair l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := exists_residue_translation (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) k) = 0 from rfl, zero_add, zero_add,
      natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, hTorsion21.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (integralPairHom g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := GaloisThetaSystem2.ofSurjective2 hPeriod (left_ne_zero_of_mul (hr ▸ k₀)) j hSurj28 (fun a ha =>
    X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.IsThetaForm3 G ↔ X.IsThetaForm3 G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := exists_stabilizer_action_on_points A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i =>
    (theta.2 (s.isTheta i)).isLatticeTheta_conjugate_self σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.hSpanning4)
      (lattice_theta_spanning _ _ _ _ X _ (theta.1 (GaloisThetaSystem2.is_lattice_theta_translate_value b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 hOrigin, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ :=
      conj σ.1 (P a) (P a') ((congrArg Points4.toSchemeHom q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (periodMap Ω a) = _ from hb, show f (periodMap Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have forms2 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.forms2, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := hSurj28 (Points4.mapPoints A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (forms2 y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (forms2 y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : RepresentsPoint3 e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (interp _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end Reduction24

end
