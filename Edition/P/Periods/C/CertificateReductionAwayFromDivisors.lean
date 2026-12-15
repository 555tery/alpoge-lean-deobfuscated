/- Reading edition
Expresses certificate conditions through p-adic norm comparisons and inertia invariance,
then relates them to the local reduction criterion at places where 2x is a unit.
-/

import P.Periods.T.ThetaCertificatesForPeriodRepresentations
import P.Periods.I.InertiaThetaBoundsAndLatticeSpanning

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix NumberField IntermediateField

def IsNormDominatedAwayFrom (δ u : AlgebraicClosureRat) (v : Set AlgebraicClosureRat) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def IsInertiaFixedAwayFrom (K : AlgebraicIntermediateField2) (δ z : AlgebraicClosureRat) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p) (γ : absoluteFixingGroup2 K),
  ‖ι δ‖ = 1 → IsResiduePowerAction2 ι 1 γ.1 → γ.1 z = z

structure ThetaCertificate2.HasGoodReductionAwayFrom {g k m : ℕ} (c : ThetaCertificate2 g k m) (K : AlgebraicIntermediateField2) (δ : AlgebraicClosureRat) :
    Prop where
  dist_reduction_is_little_o : ∀ a b : BoundedCoordinatePair (Fin g) 8, IsNormDominatedAwayFrom δ (c.thetaNullValue a) (c.thetaNullValue '' {b' | ∃ t,
    integerRepresentatives b' = integerRepresentatives b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    integerRepresentatives l = (4 * certificateDenominator g k) • (integerRepresentatives a + k • t) →
    ∀ i j, IsInertiaFixedAwayFrom K δ (c.value i l / c.value j l)

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

def ThetaNullsPadicDominated {p g : ℕ} [Fact p.Prime] (ι : RationalAlgebraicClosure →+* PadicAlgCl p) (y : BoundedCoordinatePair (Fin g) 8 →
    RationalAlgebraicClosure) : Prop :=
  ∀ a b : BoundedCoordinatePair (Fin g) 8, ∃ b' t, integerRepresentatives b' = integerRepresentatives b + 2 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

private theorem approximates_iff_max_in_each_class {p g : ℕ} [Fact p.Prime] {ι : RationalAlgebraicClosure →+* PadicAlgCl p}
    {y : BoundedCoordinatePair (Fin g) 8 → RationalAlgebraicClosure} : ThetaNullsPadicDominated ι y ↔
    ∀ b : BoundedCoordinatePair (Fin g) 8, ∃ b',
      (∃ l, 4 • (boundedToRealPair b' - boundedToRealPair b) = integerToRealPair l) ∧ y b' ≠ 0 ∧ ∀ a,
      ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have controlled_approx_of_same_point (b b' : BoundedCoordinatePair (Fin g) 8) (t) :
    integerRepresentatives b' = integerRepresentatives b + 2 • t ↔
    4 • (boundedToRealPair b' - boundedToRealPair b) = integerToRealPair t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (controlled_approx_of_same_point b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (controlled_approx_of_same_point b c t).2 q, z, le a⟩

theorem AnalyticUniformization2.inertiaFixesTorsion_iff {K : AlgebraicIntermediateField} [NumberField K] {A : AbelianVariety5 K}
    {e : RationalAlgebraicClosure →+* ℂ} {g k : ℕ}
    (F : AnalyticUniformization2 A e g) {Ω} {y : BoundedCoordinatePair (Fin g) 8 →
      RationalAlgebraicClosure} (k₀ : k ≠ 0) (cover : IsCommensuratePeriodLattice F.exp.ker Ω k)
    (rep : RepresentsPoint3 e y (thetaNullValue 8 Ω)) {w : Place4 K} (odd : ¬ dividesInteger w 2) :
    InertiaFixesTorsion2 A w ↔ ∀ E : PadicEmbeddingAtPlace w, ThetaNullsPadicDominated E.e y ∧ ∀ s : absoluteFixingGroup2 K,
      IsResiduePowerAction2 E.e 1 s.1 →
      ∀ P : GeometricPoints2 A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, hNonzero55, hy⟩ := rep
  simp only [approximates_iff_max_in_each_class]
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨P, hP⟩ := s.exists_period_map_equiv
  let j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 (Abelian2.toVariety4 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ periodMap Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    Abelian2.exists_model_of_period_uniformization (A := Abelian2.toVariety4 A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact mem_lattice_iff_eq_int_pair.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (Abelian2.period_map_integer_eq_from_cols _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := mem_lattice_iff_eq_int_pair.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (Abelian2.period_map_integer_eq_from_cols _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩, N₀, hj⟩ hε
  have point (c : BoundedCoordinatePair (Fin g) 8) :
    rationalToRealPair (boundedToRationalPair c) = boundedToRealPair c := by
      ext <;> simp [boundedToRealPair, rationalToRealPair, boundedToRationalPair]
  have value (c) : κ * e (y c) = X.c * e (X.θ (boundedToRationalPair c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.thetaRelation.hFourier (boundedToRationalPair c) :)
  have c₀ : X.c ≠ 0 := (exists_nonzero_half_theta_translate X.thetaRelation 0).elim fun _ => left_ne_zero_of_mul
  have controlled_approx_of_same_point (c c' : BoundedCoordinatePair (Fin g) 8) :
    4 • (boundedToRationalPair c' - boundedToRationalPair c) ∈ integerLattice2 _ ↔ ∃ l,
    4 • (boundedToRealPair c' - boundedToRealPair c) = integerToRealPair l := by
    rw [mem_lattice_iff_real_int_pair,
      show rationalToRealPair (4 • (boundedToRationalPair c' - boundedToRationalPair c)) = 4 • (boundedToRealPair
      c' - boundedToRealPair c) by
        ext <;> simp [boundedToRealPair, rationalToRealPair, boundedToRationalPair]]
  have coordWeight (E : PadicEmbeddingAtPlace w) (m : ℕ) : dividesInteger w m ↔ E.p ∣ m :=
    (PadicEmbeddingAbove.factor_membership_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : PadicEmbeddingAtPlace w) :=
    fixes_prime_to_p_iff_four_and_theta (ι := E.e) b (fun q => odd ((coordWeight E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c =>
    ((h E).1 c).imp fun c' q =>
    ⟨(controlled_approx_of_same_point c c').2 q.1, padic_max_of_proportional _ hNonzero55 value q.2⟩⟩ γ f m R fun d => o ((coordWeight E m).2 d)⟩
  obtain ⟨four, maxCoordIndex⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((coordWeight E m).1 d)
  exact ⟨fun c => (maxCoordIndex c).imp fun c' q =>
    ⟨(controlled_approx_of_same_point c c').1 q.1, padic_max_of_proportional E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g k m n : ℕ} {K : AlgebraicIntermediateField2}

def ThetaCertificate2.FixesValueRatios (c : ThetaCertificate2 g k m) (γ : RingAut AlgebraicClosureRat) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, integerRepresentatives l = (4 * certificateDenominator g k) • (integerRepresentatives a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem ThetaCertificate2.IsValidCertificate3.exists_abelianVariety [NumberField K] {c : ThetaCertificate2 g k m} (v : c.IsValidCertificate3 K n) :
    ∃ A : AbelianVariety5 K, dimension6 A = g ∧ c.PresentsVariety2 A ∧ ∀ w, ¬ dividesInteger w 2 →
      (InertiaFixesTorsion2 A w ↔
      ∀ E : PadicEmbeddingAtPlace w, ThetaNullsPadicDominated E.e c.thetaNullValue ∧ ∀ s : absoluteFixingGroup2 K, IsResiduePowerAction2 E.e 1 s.1 →
        c.FixesValueRatios s.1) := by
  obtain ⟨e, Ω, κ, hOmegaPos, hNonzero55, table⟩ := v.isThetaValueTable
  have k₀ := v.ne_zero
  have M₀ : certificateDenominator g k ≠ 0 := by
    unfold certificateDenominator relationDegree2
    positivity
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : scaledLatticePoint (certificateDenominator g k)
    (integerRepresentatives (0 : BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k))) = 0 :=
    (congrArg _ lattice_cast_zero).trans (smul_zero _)
  have hy (b) : Reduction24.thetaNullValue 8 Ω b = κ * e (c.thetaNullValue b) := by
    obtain ⟨b', q⟩ := exists_scaled_division_index (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, theta_coord_eq_translate hOmegaPos, twisted_translate, real_symplectic_zero_right,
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
  let X := quotientPeriodRepresentation hOmegaPos k₀ (L := c.classLattice2) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_algebraic_theta_basis hNonzero55 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show Reduction24.thetaNullValue 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ hNonzero55]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.hSpanning4.trans (by
      simp only [c.isSymplecticOrthogonal_iff k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.exists_importedModel
  have cone := @h.span_relations_iff2 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := hOmegaPos.exists_period_map_equiv
  have hLiftPoint (l) {a} (q : 16 • a = scaledLatticePoint (certificateDenominator g k) (integerRepresentatives l)) :
    RepresentsPoint3 e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have homogeneous_vanish_degenerate : RepresentsPoint3 e c.origin (f 0) := by
    simpa only [origin, map_zero] using hLiftPoint 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : pointwiseFixingSubgroup2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, interp, coord, is_galois_of_algebraic_alg_closed⟩ := exists_abelian_variety_of_theta K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨homogeneous_vanish_degenerate.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.hLattice15.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.hLattice15.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (Points4.mapPoints A (i := algebraMap K AlgebraicClosureRat) e rfl) :=
    map_points_injective_of_fields (Abelian2.toVariety4 A) e rfl
  have rep (Q : GeometricPoints2 A) : ∃ a, Points4.mapPoints A e rfl Q = F.exp (T (P a)) :=
    ((F.exponential.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have hInvLogQuarter (l x) (hl : integerRepresentatives l = (4 * certificateDenominator g k) • x) : ∃ R : GeometricPoints2 A,
      Points4.mapPoints A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • integralPairHom g x))) ∧
        ∀ γ : absoluteFixingGroup2 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (certificateDenominator g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := hLiftPoint l (a := (4 : ℝ)⁻¹ • integralPairHom g x) (by
      rw [scaledLatticePoint, hl, show integerToRealPair (_ • x) = _ • integralPairHom g x from map_nsmul (integralPairHom g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (interp _ _ y).imp fun R hR => ⟨hR, fun γ => is_galois_of_algebraic_alg_closed R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 homogeneous_vanish_degenerate, fun y => ?_⟩, fun w odd =>
    (F.inertiaFixesTorsion_iff k₀ ⟨hOmegaPos, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ,
      hNonzero55, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun mem_galois_subgroup_spec Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have forms2 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.forms2, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (forms2 y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (forms2 y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : RepresentsPoint3 e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (interp _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact mem_periodLattice_iff2.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := mem_periodLattice_iff2.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := hInvLogQuarter l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : RealCoordinatePair (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.classLattice2, ∃ R : GeometricPoints2 A,
        Points4.mapPoints A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • integralPairHom g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ :=
          exists_residue_translation (m := 4 * k) (integerRepresentatives a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) (4 * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ :=
          exists_scaled_division_index (s := 4 * certificateDenominator g k) (t := 16 * k * certificateDenominator g k) (by
            positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := hInvLogQuarter l _ hl
        refine ⟨R, ?_, (iff γ).2 (mem_galois_subgroup_spec l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • integralPairHom g u = k • integralPairHom g u by module,
            (ker _).2 ((mem (k • integralPairHom g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem AreIsomorphic.inertiaFixesTorsion_of_isomorphic {A B : AbelianVariety5 K} (i : AreIsomorphic A B) {w : Place4 K}
    (h : InertiaFixesTorsion2 B w) : InertiaFixesTorsion2 A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg Points4.toOverHom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change specOverMap3 _ (fixing_aut_comp_algebra_map γ) ≫ (φ P).toOverHom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem ThetaCertificate2.IsValidCertificate3.inertiaFixesTorsion_iff [NumberField K] {c : ThetaCertificate2 g k m} (v : c.IsValidCertificate3 K n)
    {A : AbelianVariety5 K}
    (d : c.PresentsVariety2 A) (w : Place4 K) (h : ¬ dividesInteger w 2) : InertiaFixesTorsion2 A w ↔
      ∀ E : PadicEmbeddingAtPlace w, ThetaNullsPadicDominated E.e c.thetaNullValue ∧ ∀ s : absoluteFixingGroup2 K, IsResiduePowerAction2 E.e 1 s.1 →
        c.FixesValueRatios s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.exists_abelianVariety
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(isomorphic_of_same_coordinates b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).inertiaFixesTorsion_of_isomorphic,
    (isomorphic_of_same_coordinates a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).inertiaFixesTorsion_of_isomorphic⟩ (good w h)

end Reduction24

end

section

open ArithBounds ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.Embedding6
namespace Reduction24

open NumberField IntermediateField

section
variable {K : AlgebraicIntermediateField2} [NumberField K] {g k m n : ℕ} {c : ThetaCertificate2 g k m}
    {A : AbelianVariety5 K}

omit [NumberField K] in
theorem norm_eq_one_iff_not_mem_prime {w : Place4 K} (E : PadicEmbeddingAtPlace w) (x : 𝓞 K) :
    ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge,
    le_antisymm (IndexSet.norm_integer_le_one2 (E.e.comp (algebraMap K AlgebraicClosureRat)) x)⟩

theorem ThetaCertificate2.IsValidCertificate3.certificate_iff_goodReduction (v : c.IsValidCertificate3 K n) (d : c.PresentsVariety2 A) (x : 𝓞 K) :
    c.HasGoodReductionAwayFrom K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w),
      ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → InertiaFixesTorsion2 A w := by
  have odd {w : Place4 K} (E : PadicEmbeddingAtPlace w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) :
    ¬ dividesInteger w 2 := fun o =>
    (norm_eq_one_iff_not_mem_prime E _).1 h (w.asIdeal.mul_mem_right x (by simpa [dividesInteger] using o))
  refine ⟨fun h w E u => (v.inertiaFixesTorsion_iff d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (norm_eq_one_iff_not_mem_prime E' _).2 ((norm_eq_one_iff_not_mem_prime E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.dist_reduction_is_little_o a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : PadicEmbeddingAtPlace (IndexSet.primeOfPadicEmbedding (ι.comp (algebraMap K AlgebraicClosureRat))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (v.inertiaFixesTorsion_iff d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

end Reduction24

end
