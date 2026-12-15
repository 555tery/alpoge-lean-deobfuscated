/- Reading edition
Combines theta reduction, lattice spanning and bounded torsion values to construct a
certificate whose table represents scaled theta coordinates at specified rational points.
-/

import P.Periods.B.BoundedRelationDescentAndCertificates
import P.Periods.A.AbelianVarietyRealizationOfCertificates

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module NumberField Height MvPolynomial

variable {K : AlgebraicIntermediateField2} [NumberField K] {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g k m n B : ℕ}
    {F : AnalyticUniformization2 A e g}
  {X : GaloisThetaSystem2 g k (Points4 A (e.comp (algebraMap K AlgebraicClosureRat))) (pointwiseFixingSubgroup2 (e '' K))} {ω c : ℂ}

theorem exists_certificate_of_torsion_bounds (frames : HasGaloisTorsionLaws) (linear : GaloisIntertwinerLifts)
    (thetaReduction2 : GoodReductionThetaCriterion)
    (latticeSpanning : LatticeThetaSpanning) (cover : F.CoversSystem X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (hPointwise27 : ∀ z ∈ K, InertiaFixesTorsionAbove n z) (good : HasBoundedReduction g n A) (c₀ : c ≠ 0)
      (h : X.IsAdmissible16 (presentationTorsionLevel g k) B ω)
    (low : ∀ b, X.HasBoundedTorsionValues (presentationTorsionLevel g k) B (c • X.translatedTheta b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (presentationTorsionLevel g k • x) = 0 → σ (c * X.translatedTheta b x) = c * X.translatedTheta b x)
    (hD : degreeHeightBound2 b n k B + n * B * (2 * presentationTorsionLevel b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : ThetaCertificate2 g k m, C.IsValidCertificate3 K n ∧
      C.Small2 ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.PresentsVariety2 A ∧ (∀ a, X.map (integerToRealPair (integerRepresentatives a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, thetaCoordinate2 (16 * k) X.Ω (scaledLatticePoint (certificateDenominator g k) (integerRepresentatives l)) a = c⁻¹ * e
          (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : presentationTorsionLevel g k ≠ 0 := by
    unfold presentationTorsionLevel relationDegree2
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    GaloisThetaSystem2.exists_bounded_invariant_system M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_importedModel
  obtain ⟨A', ch, iso, origin, points⟩ :=
    chart_points_iff_theta frames linear cover s model fun i => (hψ i).hTorsionAlgebraic
  have zero : X.map (presentationTorsionLevel g k • 0) = 0 := by simp
  choose o ho using fun i =>
    mem_range_of_fixed_by_fixingSubgroup (K := K) e ((hψ i).low 0 zero).isAlgebraic2 fun σ => by
    simpa using s.isLatticeTheta_conjugate_self σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := theta_dimension_bound_mono (N := 16 * k) (by omega) hg
  have T₀ : certificateDenominator g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (presentationTorsionLevel g k • scaledLatticePoint (certificateDenominator g k) l) = 0 := by
    rw [scaledLatticePoint, show presentationTorsionLevel g k = k * certificateDenominator g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (certificateDenominator g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, hLowBound, mem⟩ := exists_bounded_stabilizer_field e h.low.isAlgebraic2 h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.exists_field_extension_containing_theta (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).isAlgebraic2 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).isAlgebraic2 fun σ q =>
    ((s.isLatticeTheta_conjugate_self σ i).eval_eq_of_fixed_torsion M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.exists_bounded_height_relation_basis M₀ dvd_rfl h hψ
  have t0 : scaledLatticePoint (ν := Fin g) (certificateDenominator g k) 0 = 0 := by ext <;> simp [scaledLatticePoint, integerToRealPair]
  have bound_of_combined_polynomial_families (a : BoundedCoordinatePair (Fin g) 8) (a') (q : integerRepresentatives a' = (2 * k) • integerRepresentatives a) :
    e (w 0 a') = c * thetaNullValue 8 X.Ω a := by
    have : boundedToRealPair a' = boundedToRealPair a := by
      rw [torsion_point_eq_inv_smul_lattice, torsion_point_eq_inv_smul_lattice, q,
        ← natCast_zsmul, lattice_cast_zsmul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, theta_coord_eq_translate X.isPeriodMatrix, twisted_translate, symplecticPairing3, exp_pi_i_zero,
      thetaNullValue, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : BoundedCoordinatePair (Fin g) 8 =>
    (⟨_, bound_of_combined_polynomial_families a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [integerRepresentatives])⟩ : ∃ y, e y = c * thetaNullValue 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k) =>
    scaledLatticePoint (certificateDenominator g k) (integerRepresentatives l)
  have col (a) (d : IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair a)) :
    (e ∘ fun l => w (integerRepresentatives l) a) = c • R (X.translatedTheta a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [theta_coord_eq_translate X.isPeriodMatrix, GaloisThetaSystem2.translatedTheta, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (integerRepresentatives l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (relationDegree2 g (16 * k)) → Fin m) → AlgebraicClosureRat) (z : Fin m → AlgebraicClosureRat) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : RepresentsPoint3 e y (thetaNullValue 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k)) (a : BoundedCoordinatePair (Fin g) k)
    (ha : X.map (integerToRealPair (integerRepresentatives a)) = 0) (t)
      (q : integerRepresentatives l = (4 * certificateDenominator g k) • (integerRepresentatives a + k • t)) (i j)
        (γ : absoluteFixingGroup2 K)
      (p : ∀ P : GeometricPoints2 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (integerRepresentatives l) / v j (integerRepresentatives l)) = v i (integerRepresentatives l) / v j
        (integerRepresentatives l) := by
    have z (i) := cover.fixedPoints2 (s.isLatticeTheta_conjugate_self · i) (x := integerToRealPair (integerRepresentatives a + k • t)) (by
      rw [lattice_cast_add, ← natCast_zsmul, lattice_cast_zsmul, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (integerRepresentatives l)).trans (congrArg _ (by
        rw [q, scaledLatticePoint, ← natCast_zsmul, lattice_cast_zsmul, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (integerToRealPair (integerRepresentatives a)) = 0}, fun l => w (integerRepresentatives l), y,
    fun i l => v i (integerRepresentatives l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [integerToRealPair, integerRepresentatives])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.isPeriodMatrix, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((thetaReduction2 K A e g F _ k n y hn k₀ cover.exp_ker_compatible rep).1 good).1, fun l a ha t q i j =>
        bounded_of_fixed_by_torsion_stabilizer hn hPointwise27 good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine mem_span_of_embedding_mem_span e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (latticeSpanning _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.mem_kernel_iff_pairing_dvd a).1 d, rfl⟩, col a d⟩))
    · rw [GaloisThetaSystem2.translatedTheta, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine mem_span_of_embedding_mem_span e (col a ((X.mem_kernel_iff_pairing_dvd a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.hSpanning4 a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := PeriodicThetaForm.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).toSection2) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.eq_zero_of_vanishing_on_torsion X.isPeriodMatrix (.mul_right (by decide) _) T₀ (by
      simp [certificateDenominator]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (bound_of_combined_polynomial_families a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have hDegreeBound : (m ^ relationDegree2 g (16 * k)) ^ 2 *
      (nestedBound3 B (relationDegree2 g (16 * k) * nestedBound3 B B) + 1) *
        finrank ℚ K ≤ degreeHeightBound2 b n k B := by
      rw [degreeHeightBound2, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold nestedBound3
        gcongr
    have small : m ≤ degreeHeightBound2 b n k B ∧ n ≤ degreeHeightBound2 b n k B ∧
      nestedBound3 B B ≤ degreeHeightBound2 b n k B := by
      have := Nat.le_mul_of_pos_right (nestedBound3 B B) (two_pos.trans_le hn)
      unfold degreeHeightBound2
      omega
    have hDegreeLe : certificateDenominator g k ≤ presentationTorsionLevel b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (hLowBound.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDegreeLe _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans hDegreeBound)))
    have hB : degreeHeightBound2 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : HasBoundedHeight2 D (e z)) := exists_int_poly_of_bounded_height (algebraMap L AlgebraicClosureRat) ⟨z, p⟩ deg
      ((HasBoundedHeight2.logHeight_le2 (i := e.comp (algebraMap L AlgebraicClosureRat)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ exists_int_poly_of_bounded_height (algebraMap K AlgebraicClosureRat) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((hDegreeBound.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine ThetaCertificate2.PresentsVariety2.of_isomorphic ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_homogeneous_chart_numerator s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.exists_bounded_height_relation M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicClosureRat))
      (fun _ => mem_range_of_fixed_by_fixingSubgroup e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination AlgebraicClosureRat fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix MvPolynomial GaloisThetaCover

variable {K : AlgebraicIntermediateField2} {e : AlgebraicClosureRat →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : GaloisThetaCover g q m C (pointwiseFixingSubgroup2 (e '' K))} {Y' : GaloisThetaCover g q m' C'
    (pointwiseFixingSubgroup2 (e '' K))} {c : ThetaCertificate2 g k m}
  {c' : ThetaCertificate2 g k m'}

private theorem exists_linear_solution_descent2 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R')
    (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j,
      y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((oddChar.linear_implication_base_change_iff φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_mul_indicator_fst_eq {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β]
    (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem exists_bounded_congr_mod {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : BoundedCoordinatePair (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), integerRepresentatives l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := exists_residue_translation (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) s) = 0 from rfl, zero_add, zero_add,
    natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem certificatePoint_eq_smul (l : TableIndex g k) :
    certificatePointToReal l = ((16 * certificateDenominator g k : ℕ) : ℝ)⁻¹ • integerToRealPair (integerRepresentatives l) := by
  rw [certificatePointToReal, scaledLatticePoint, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem exists_doubled_certificatePoint (k₀ : k ≠ 0) (l : TableIndex g k) : ∃ l' : TableIndex g k,
    (∃ t, integerRepresentatives l' = 2 • (integerRepresentatives l + (8 * k * certificateDenominator g k) • t)) ∧
      ∀ {m C} [AddCommGroup C] {Γ}
      (Y : GaloisThetaCover g q m C Γ), q ∣ k →
        Y.cover.map (certificatePointToReal l') = Y.cover.map (2 • certificatePointToReal l) := by
  obtain ⟨l', t, h⟩ := exists_bounded_congr_mod (s := 16 * k * certificateDenominator g k)
    (by have := certificate_denominator_ne_zero (g := g) k₀; positivity) (2 • integerRepresentatives l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [map_certificate_point k₀ hq h, certificatePoint_eq_smul, two_smul, two_smul, lattice_cast_add, smul_add]

variable {U : RealCoordinatePair (Fin g) ≃ₗ[ℝ] RealCoordinatePair (Fin g)}

private theorem GaloisThetaCover.IsCompatibleMap.congr {U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)}
    (h : Y.IsCompatibleMap Y' U) {a b : RealCoordinatePair (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem GaloisThetaCover.IsCompatibleMap.map_nsmul_eq_zero {U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)}
    (h : Y.IsCompatibleMap Y' U) {a : RealCoordinatePair (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def liftedCertificatePointPairs (k : ℕ) (U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)) :
    Set (TableIndex g k × TableIndex g k) :=
  {p | (16 * certificateDenominator g k) • Y.cover.map (certificatePointToReal p.1) = 0 ∧
    Y'.cover.map (U (certificatePointToReal p.1)) = Y'.cover.map (certificatePointToReal p.2)}

private theorem swap_preimage_torsion_graph (h : Y.IsCompatibleMap Y' U) (h' : Y'.IsCompatibleMap Y U.symm) :
    Prod.swap ⁻¹' liftedCertificatePointPairs Y Y' k U = liftedCertificatePointPairs Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.map_nsmul_eq_zero hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.map_nsmul_eq_zero hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem matchesUpToScalar_of_compatible_lift (v : c.IsValidCertificate3 K n) (dvd : q ∣ k) (t : Y.MatchesCertificate e c)
    (t' : Y'.MatchesCertificate e c')
    {U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)} (h : Y.IsCompatibleMap Y' U) (forms2 : ∃ G,
      Y.IsHomogeneousRelationMap Y' d (Y.correspondenceGraph2 Y' U) G) :
    c.RelationWitness2 c' q d (liftedCertificatePointPairs Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := certificate_denominator_ne_zero (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * certificateDenominator g k) • Y.cover.map (certificatePointToReal l) = 0 := by
      rw [← map_nsmul, certificatePoint_eq_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by
        positivity), hx,
        show integerToRealPair (q • x) = q • integerToRealPair x from map_nsmul (integralPairHom g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := exists_certificate_index_of_torsion k₀ dvd (h.map_nsmul_eq_zero z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := forms2
  choose w hw using fun i => exists_monomial_expansion3 (hG i)
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  have origin : ∀ i, Y.coord11 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.coord11, certificatePoint_eq_smul,
      show integerRepresentatives (0 : TableIndex g k) = 0 from rfl,
      lattice_cast_zero, smul_zero]
  obtain ⟨y, hy, y₀⟩ := exists_linear_solution_descent2 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ liftedCertificatePointPairs Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (certificatePointToReal p.1) (certificatePointToReal p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.coord11, t'.coord11] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_mul_indicator_fst_eq _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_mul_indicator_fst_eq _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_mul_indicator_fst_eq _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.coord11 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by
    rwa [sum_mul_indicator_fst_eq _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_mul_indicator_fst_eq _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_mul_indicator_fst_eq _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2,
      sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem affineCompatible_of_action_eq (t : Y.MatchesCertificate e c) {s : RingAut AlgebraicClosureRat}
    {σ : pointwiseFixingSubgroup2 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : TableIndex g k}
    (h : Y.action σ (Y.cover.map (certificatePointToReal l)) = Y.cover.map (certificatePointToReal l')) :
      c.AffineCompatible s l l' := by
  obtain ⟨a, ha⟩ := action_map_eq_iff.1 h
  simp only [t.coord11, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem ThetaCertificate2.valuationLogChartInputs_of_compatible_lifts (v : c.IsValidCertificate3 K n) (v' : c'.IsValidCertificate3 K n') (dvd : q ∣ k)
    (t : Y.MatchesCertificate e c)
    (t' : Y'.MatchesCertificate e c') {U : RealCoordinatePair (Fin g) ≃ₗ[ℝ] RealCoordinatePair (Fin g)} (h : Y.IsCompatibleMap Y' U)
      (h' : Y'.IsCompatibleMap Y U.symm)
    (forms2 : ∃ G, Y.IsHomogeneousRelationMap Y' d (Y.correspondenceGraph2 Y' U) G) (hMatchSymm : ∃ G,
      Y'.IsHomogeneousRelationMap Y d (Y'.correspondenceGraph2 Y U.symm) G) :
    c.HasCorrespondence2 c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := certificate_denominator_ne_zero (g := g) k₀
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  refine ⟨liftedCertificatePointPairs Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_,
    matchesUpToScalar_of_compatible_lift v dvd t t' h forms2, ?_⟩
  · have z : certificatePointToReal (0 : TableIndex g k) = 0 := by
      rw [certificatePoint_eq_smul, show integerRepresentatives (0 : TableIndex g k) = 0 from rfl, lattice_cast_zero,
        smul_zero]
    simp [liftedCertificatePointPairs, z]
  · obtain ⟨l, h₁, h₂⟩ := exists_doubled_certificatePoint (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := exists_doubled_certificatePoint (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := exists_complex_aut_extending_field_aut e s.1
    let τ : pointwiseFixingSubgroup2 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * certificateDenominator g k) • Y.action τ (Y.cover.map (certificatePointToReal p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := exists_certificate_index_of_torsion k₀ dvd z
    obtain ⟨l', hl'⟩ := exists_certificate_index_of_torsion k₀ dvd (h.map_nsmul_eq_zero (hl ▸ z))
    have act := h.action τ (16 * certificateDenominator g k) _ _ (by
      positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, affineCompatible_of_action_eq t hσ hl.symm,
      affineCompatible_of_action_eq t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [swap_preimage_torsion_graph h h']
    exact matchesUpToScalar_of_compatible_lift v' dvd t' t h' hMatchSymm

end Reduction24

end
