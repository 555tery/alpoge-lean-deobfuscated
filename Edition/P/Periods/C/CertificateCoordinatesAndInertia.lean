/- Reading edition
Splits an inertia condition into tests at 2x and 3x and relates standard certificate
coordinates to Galois fixation of torsion.
-/

import P.Periods.I.InertiaFromThreePowerTorsion

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.Embedding6
namespace Reduction24

open NumberField IntermediateField

section
variable {K : AlgebraicIntermediateField2} [NumberField K] {g k m n : ℕ} {c : ThetaCertificate2 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem inertia_at_units_iff_two_and_three {A : AbelianVariety5 K} (x : 𝓞 K) :
    (∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), ‖E.e (x : K)‖ = 1 → InertiaFixesTorsion2 A w) ↔
    (∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 →
      InertiaFixesTorsion2 A w) ∧
      ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        InertiaFixesTorsion2 A w := by
  simp only [norm_eq_one_iff_not_mem_prime]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by
      simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

end

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix NumberField

variable {g k m n : ℕ} {K : AlgebraicIntermediateField2}

private theorem up_injective3 :
    Function.Injective (integerRepresentatives : BoundedCoordinatePair (Fin g) m → _) :=
  fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

private theorem exists_up_eq_of_smul_eq_up2 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    {a : BoundedCoordinatePair (Fin g) t}
    {x} (e : integerRepresentatives a = s • x) :
    ∃ b : BoundedCoordinatePair (Fin g) r, integerRepresentatives b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) :
    ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v hWitness using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext hWitness)⟩

theorem ThetaCertificate2.IsValidCertificate3.exists_realization_with_theta_values [NumberField K] {c : ThetaCertificate2 g k m} (v : c.IsValidCertificate3 K n) :
    ∃ (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ) (F : AnalyticUniformization2 A e g) (Ω : _) (κ : ℂ),
      c.PresentsVariety2 A ∧
      IsCommensuratePeriodLattice F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, integerRepresentatives l = 0 → ∀ b,
        theta7 Ω (boundedToRealPair b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * certificateDenominator g k → ∀ γ : absoluteFixingGroup2 K,
        (∀ P : GeometricPoints2 A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, integerRepresentatives l = s • (integerRepresentatives a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, hOmegaPos, hNonzero55, table⟩ := v.isThetaValueTable
  have k₀ := v.ne_zero
  have M₀ : certificateDenominator g k ≠ 0 := by
    unfold certificateDenominator relationDegree2
    positivity
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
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
  have hThetaEval4 (b) : theta7 Ω (boundedToRealPair b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, theta_coord_eq_translate hOmegaPos, twisted_translate, real_symplectic_zero_right, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, exp_pi_i_zero, one_mul]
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
  have hInvLogQuarter {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * certificateDenominator g k) (l x)
    (hl : integerRepresentatives l = s • x) : ∃ R : GeometricPoints2 A,
      Points4.mapPoints A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • integralPairHom g x))) ∧
        ∀ γ : absoluteFixingGroup2 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (certificateDenominator g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := hLiftPoint l (a := (r : ℝ)⁻¹ • integralPairHom g x) (by
      rw [scaledLatticePoint, hl, show integerToRealPair (_ • x) = _ • integralPairHom g x from map_nsmul (integralPairHom g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (interp _ _ y).imp fun R hR => ⟨hR, fun γ => is_galois_of_algebraic_alg_closed R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : RealCoordinatePair (Fin g)) :
    r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 homogeneous_vanish_degenerate, fun y => ?_⟩,
    ⟨hOmegaPos, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, hNonzero55,
    fun l hl => up_injective3 (hl.trans rfl : integerRepresentatives l = integerRepresentatives 0) ▸ hThetaEval4,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun hTable2 Q hQ => ?_⟩⟩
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
  · obtain ⟨R, hR, iff⟩ := hInvLogQuarter r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.classLattice2, ∃ R : GeometricPoints2 A,
        Points4.mapPoints A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • integralPairHom g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ :=
          exists_residue_translation (m := r * k) (integerRepresentatives a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) (r * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ := exists_scaled_division_index (s := s) (t := 16 * k * certificateDenominator g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := hInvLogQuarter r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (hTable2 l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem ThetaCertificate2.IsValidCertificate3.realizes_iff_goodReduction {K : AlgebraicIntermediateField2} [NumberField K] {g k m n : ℕ}
    {c : ThetaCertificate2 g k m} (v : c.IsValidCertificate3 K n)
    (nine : 9 ∣ k) (hLattice15 : ∀ B : AbelianVariety5 K, dimension6 B = g → c.PresentsVariety2 B →
      HasThetaPresentation B) {A : AbelianVariety5 K} (d : c.PresentsVariety2 A)
    (x : 𝓞 K) : c.CertificateRationality K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        InertiaFixesTorsion2 A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, hNonzero55, table, hTable2⟩ := v.exists_realization_with_theta_values
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have hCongr5 : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * certificateDenominator g (9 * k)) := ⟨by simp [certificateDenominator, relationDegree2, k₀]⟩
  choose u hu using exists_scaled_division_index (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : RepresentsPoint3 e (fun b => c.table 0 (u b)) (Reduction24.thetaNullValue 9 Ω) :=
    ⟨κ, hNonzero55, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (theta7 Ω) ?_) (table 0 rfl (u b))
    rw [torsion_point_eq_inv_smul_lattice (u b), hu,
      show integerToRealPair ((16 * k) • integerRepresentatives b) = (16 * k) • integerToRealPair
      (integerRepresentatives b) from map_nsmul (integralPairHom g) _ _, torsion_point_eq_inv_smul_lattice]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : InertiaFixesTorsion2 A w ↔ InertiaFixesTorsion2 B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(isomorphic_of_same_coordinates b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).inertiaFixesTorsion_of_isomorphic,
      (isomorphic_of_same_coordinates a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).inertiaFixesTorsion_of_isomorphic⟩
  have good {w : Place4 K} (E : PadicEmbeddingAtPlace w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) :=
    (iso w).trans
    (F.inertiaFixesTorsion_iff2 k₀ cover rep (hLattice15 B F.dim_eq d') fun o =>
      (norm_eq_one_iff_not_mem_prime E _).1 h (w.asIdeal.mul_mem_right x (by simpa [dividesInteger] using o)))
  have three := hTable2 3 (16 * certificateDenominator g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * relationDegree2 g (16 * (9 * k))), by
      rw [certificateDenominator]; ring⟩)
  have lift {a : BoundedCoordinatePair (Fin g) (16 * (9 * k))} {t} (h : integerRepresentatives a = (16 * k) • t) :
    ∃ b, u b = a ∧ integerRepresentatives b = t :=
    (exists_up_eq_of_smul_eq_up2 (r := 9) s₀ (by ring) h).imp fun b q => ⟨up_injective3 (by
      rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (norm_eq_one_iff_not_mem_prime E' _).2 ((norm_eq_one_iff_not_mem_prime E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j =>
      h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ :=
      h.dist_reduction_is_little_o 0 rfl (u a) (u b) ⟨_, hCongr5 ▸ hu a⟩ ⟨_, hCongr5 ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ :=
      lift (t := integerRepresentatives b + 3 • t) (by
        rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : PadicEmbeddingAtPlace (IndexSet.primeOfPadicEmbedding (ι.comp (algebraMap K AlgebraicClosureRat))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := up_injective3 hl
  obtain ⟨a, rfl, -⟩ := lift (hCongr5 ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (hCongr5 ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end Reduction24

end
