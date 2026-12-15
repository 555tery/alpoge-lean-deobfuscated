/- Reading edition
Combines compatible arithmetic theta systems, rescaling, and affine covers to transfer
torsion fixedness and construct charts on an isomorphic abelian variety.
-/

import P.Periods.G.GaloisRepresentationOnThetaSections
import P.Periods.I.ImportedModelExistence
import P.Periods.G.GoodReductionStatementsOverAlgebraicClosure
import P.Periods.P.PolarizationExistenceAndCovers

section

open ArithBounds.AbelianVariety2 ArithBounds.ThetaUniformization ArithBounds.CoordinateBoundParameters
namespace Reduction24.GaloisThetaSystem2

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : GaloisThetaSystem2 g k C Γ)

private theorem isLatticeSection_of_theta2 {F : RealCoordinatePair (Fin g) → ℂ} (h : X.IsThetaForm3 F) :
    IsPeriodicThetaForm X.Ω (X.map.comp (ratPairToRealHom g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, remaining_condition⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, complexify_vector_smul, period_map_smul,
      smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (remaining_condition _ hl) (16 • a), twisted_translate, twisted_translate, smul_add,
    symplectic_pairing_nsmul_left, symplectic_pairing_nsmul_right]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure IsRefinement (Y : GaloisThetaSystem g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (rationalToRealPair a) = 0
  hActionIff : ∀ σ (a a' : RationalCoordinatePair (Fin g)), Y.action σ a = a' ↔
    X.action σ (X.map (rationalToRealPair a)) = X.map (rationalToRealPair a')

theorem exists_rat_preimage_of_is_rat {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, rationalToRealPair a = x :=
  exists_rat_pair_of_nsmul_mem n₀ (mem_lattice_iff_eq_int_pair.2 (X.integral _ h))

theorem exists_compatible_system : ∃ Y, X.IsRefinement Y := by
  let π := X.map.comp (ratPairToRealHom g)
  have up (l) (hl : l ∈ integerLattice2 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := mem_lattice_iff_real_int_pair.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) :
    ∃ n : ℕ, n ≠ 0 ∧ X.map (n • rationalToRealPair a) = 0 ∧ X.map (n • rationalToRealPair b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_lattice a
    obtain ⟨n, n₀, hn⟩ := exists_nsmul_mem_lattice b
    have e {c} {m : ℕ} (h : m • c ∈ integerLattice2 (Fin g)) :
      X.map ((k * m) • rationalToRealPair c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], map_nsmul_eq_zero_of_dvd (e hm) (dvd_mul_right _ _),
      map_nsmul_eq_zero_of_dvd (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.exists_rat_preimage_of_is_rat n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ :=
    Abelian2.exists_quotient_action ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action)
    (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : RationalCoordinatePair (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have move_agreeOn {σ n a a'} (h : MapsDivided (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • rationalToRealPair a)) = X.map ((n : ℝ)⁻¹ • rationalToRealPair a') := by
    simpa [π, ratPairToRealHom, rat_to_real_smul] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.isPeriodMatrix, X.ne_zero, fun a h =>
    mem_lattice_iff_real_int_pair.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := move_agreeOn h
    replace h' := move_agreeOn h'
    rw [← nsmul_inv_smul2 n₀ (rationalToRealPair a), ← mul_smul] at ha
    rw [← nsmul_inv_smul2 n₀ (rationalToRealPair b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← symplectic_real_pair_cast,
      ← symplectic_real_pair_cast, ← nsmul_inv_smul2 n₀ (rationalToRealPair a),
      ← nsmul_inv_smul2 n₀ (rationalToRealPair b), ← nsmul_inv_smul2 n₀ (rationalToRealPair a'),
        ← nsmul_inv_smul2 n₀ (rationalToRealPair b')]
    generalize (_ : ℝ) • rationalToRealPair a = x, (_ : ℝ) • rationalToRealPair b = y,
      (_ : ℝ) • rationalToRealPair a' = x', (_ : ℝ) • rationalToRealPair b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) :
      X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := GaloisThetaSystem2.pairing_integral_of_mem_kernel (show X.map (U x - x') = 0 by
      rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((torsion_iff_of_action (hU y hb).1 _).2 hb)
    obtain ⟨v, hWitness⟩ := GaloisThetaSystem2.pairing_integral_of_mem_kernel ((torsion_iff_of_action h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, symplectic_add_left] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, symplectic_add_right, symplectic_pairing_nsmul_left,
      symplectic_pairing_nsmul_right] at e hu hWitness ⊢
    refine ((congrArg (fun t => σ.1 (expPiI t)) (by
      push_cast; ring)).trans e).trans (exp_pi_i_eq_of_add_two_int (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu,
      ← hWitness]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.exists_galois_theta_translate σ 0
    refine ⟨16, by
      norm_num, _, fun z => ?_, _, X.isLatticeSection_of_theta2 (is_lattice_theta_translate_value 0), X.isLatticeSection_of_theta2 hF, fun a =>
        ?_⟩
    · obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (X.isPeriodMatrix.theta_coordinates_ne_zero (m := 2) (by decide) (by decide) 0)
      have e : boundedToRealPair (0 : BoundedCoordinatePair (Fin g) (16 * k)) = 0 := by
        ext <;> simp [boundedToRealPair]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • boundedToRealPair b)
      rw [nsmul_inv_smul2 (by norm_num), translatedTheta, e, ite_eq_left (show IsInDualLattice _ _ from fun l _ =>
        ⟨0, by
        simp [symplecticPairing3]⟩),
        twisted_translate_zero] at this
      exact hb (by simp [thetaCoordinates, twisted_translate, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, nsmul_inv_smul2 N₀] using c N _ _ N₀ (by
      rwa [sq, mul_smul, nsmul_inv_smul2 N₀]) (move_agreeOn h)

noncomputable def scale_transfer_props {t : ℕ} (t₀ : t ≠ 0) : GaloisThetaSystem2 g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  isPeriodMatrix := X.isPeriodMatrix
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (nsmul_inv_smul2 t₀ a)⟩
  integral a h :=
    X.integral a (by
      rw [← nsmul_inv_smul2 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (nsmul_inv_smul2 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← nsmul_inv_smul2 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U =>
      Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)),
        (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : GaloisThetaSystem g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.IsRefinement Y)
include h

theorem IsRefinement.isLatticeSection_scale_iff {F : RealCoordinatePair (Fin g) → ℂ} :
    IsPeriodicThetaForm Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.scale_transfer_props t₀).IsThetaForm3 F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : twisted_translate ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      twisted_translate 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [twisted_translate, twisted_translate, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      symplectic_smul_left, symplectic_smul_right]
    congr 2
    push_cast
    ring
  rw [IsPeriodicThetaForm, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using isThetaForm_comp_smul (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (nsmul_inv_smul2 t₀ _))).trans ((h.mem_iff l).1 hl)))
        _)⟩
  · have := isThetaForm_comp_smul k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a =>
      congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.exists_rat_preimage_of_is_rat one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : rationalToRealPair b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← nsmul_inv_smul2 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem IsRefinement.thetaBasis_scale {ι : Type} {ψ : ι → RealCoordinatePair (Fin g) → ℂ}
    (form : ∀ i, IsPeriodicThetaForm Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (hSpanning4 : ∀ F, IsPeriodicThetaForm Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, GaloisCompatible σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.scale_transfer_props t₀).IsAdapted6 fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.isLatticeSection_scale_iff t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (torsion_iff_of_action e _).2 ha
    obtain ⟨x, hx⟩ := X.exists_rat_preimage_of_is_rat (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.exists_rat_preimage_of_is_rat (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : RealCoordinatePair (Fin g)} {x} (hx : rationalToRealPair x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = rationalToRealPair (n • x) := by
      rw [rat_to_real_nsmul, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, rat_to_real_nsmul, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : MapsDivided (Y.action σ) n (n • x) (n • x') := by
      rw [MapsDivided, smul_comm, smul_comm _ n, nsmul_inv_nat_cast_smul n₀, nsmul_inv_nat_cast_smul n₀, h.hActionIff, hx,
        hx']
      exact e
    obtain ⟨y, hy⟩ := Y.exists_galois_label_image σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.exists_eq_add_nsmul (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.rat_symp_integral_of_mem_lattice hl (move.smul_mem_of_mem_integral_lattice n₀ mem)
    beta_reduce
    rw [value hx, value hx', GaloisThetaSystem.galois_apply_eval (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (rationalToRealPair (n • x')), twisted_translate, rat_to_real_add,
        symp_rat_to_real, rat_symp_nsmul_left, ← rat_symp_nsmul_right, hz,
      exp_pi_i_eq_of_add_two_int (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), exp_pi_i_zero, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (hSpanning4 _ ((h.isLatticeSection_scale_iff t₀).2 (is_lattice_theta_translate_value b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.scale_transfer_props t₀).translatedTheta b) ▸ this

end Reduction24.GaloisThetaSystem2

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open CategoryTheory AlgebraicGeometry Matrix

variable {K : AlgebraicIntermediateField2} [NumberField K] {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g k : ℕ}
    {ι : Type} {F : AnalyticUniformization2 A e g}
  {X : GaloisThetaSystem2 g k (Points4 A (e.comp (algebraMap K AlgebraicClosureRat))) (pointwiseFixingSubgroup2 (e '' K))}

theorem AnalyticUniformization2.CoversSystem.action_fixed_of_torsion_fixed (cover : F.CoversSystem X) {σ : pointwiseFixingSubgroup2 (e '' K)}
    {s : absoluteFixingGroup2 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : GeometricPoints2 A, n • P = 0 →
      s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, Points4.mapPoints A e rfl P = y :=
    complex_torsion_lifts_to_geometric (A := Abelian2.toVariety4 A)
      (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl n₀ hy
  refine Points4.ext ?_
  conv_rhs => rw [← h P (map_points_injective_of_fields (Abelian2.toVariety4 A) e rfl
    ((map_nsmul (Points4.mapPoints A e rfl) n P).trans
      (hy.trans (map_zero (Points4.mapPoints A e rfl)).symm)))]
  rw [cover.2]
  change specMap4 (σ.1 : ℂ →+* ℂ) ≫ specMap4 e ≫ P.toSchemeHom = specMap4 e ≫ specMap4
    (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ P.toSchemeHom
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMap4 · ≫ P.toSchemeHom) (RingHom.ext hs)

theorem AnalyticUniformization2.CoversSystem.exists_abelianVariety_realization [Fintype ι] (cover : F.CoversSystem X) {ψ : ι →
    RealCoordinatePair (Fin g) → ℂ}
    (s : X.IsAdapted6 ψ) :
      ∃ (B : AbelianVariety5 K) (c : importedCharts B.X ι) (u : RealCoordinatePair (Fin g) →+ Points4 B
      (e.comp (algebraMap K AlgebraicClosureRat))),
      AreIsomorphic A B ∧ Function.Surjective u ∧ ∀ a,
        c.HasChartCoordinates (u a).toSchemeHom (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.exists_importedModel
  have hAlgebraic (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ :=
      pow_mem_subfield_of_fixed_by_auts 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.isLatticeTheta_conjugate_self
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).eval_eq_of_fixed_torsion n₀ (fun y =>
        cover.action_fixed_of_torsion_fixed (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) hAlgebraic
  obtain ⟨B, c, u, hu⟩ := tor.exists_abelianVariety_realization K fun σ hσ =>
    h.exists_theta_conjugation s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dimension6 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.dimension_eq_complex_finrank tor).trans (by simp)
  obtain ⟨F'⟩ := ((exists_period_data_and_finite_fixers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.exists_linear_equiv_from_exp tor (w := F'.exp) ⟨F'.exponential.1, F'.exponential.2, F'.exponential.3, F'.exponential.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (periodMap X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.hSegment, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom,
      galois_descent_of_period_matrices.isomorphic_of_equivariant_period_equiv F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := exists_complex_aut_lifting_aut e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.galois_point_iff_theta_conjugate (g := γ) hσ (hQ'.trans ha') _).2 (h.quadratic_packing_normal_form s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (Points4.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specMap4 (σ : ℂ →+* ℂ) ≫ specMap4 e ≫ Q.toSchemeHom = specMap4 e ≫ specMap4
      (γ.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ Q.toSchemeHom
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specMap4 · ≫ Q.toSchemeHom) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).coordinates_iff_unit_smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem exists_lattice_action_and_charts : ArithmeticThetaSystemExists := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := exists_affinePairCover A e
  obtain ⟨Y, law⟩ := X.exists_compatible_system
  have fix {σ : pointwiseFixingSubgroup2 (e '' K)} {s : absoluteFixingGroup2 K} (hs : ∀ z,
    σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : GeometricPoints2 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) :
        Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.hActionIff σ a a).2 (cover.action_fixed_of_torsion_fixed hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← rat_to_real_nsmul, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ =>
    (exists_finite_fixer_of_finite_set (finite_geometric_torsion2 geometric_division_and_torsion
      (Abelian2.toVariety4 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_fixing_group_elem_of_complex_aut e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : absoluteFixingGroup2 K :=
      ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow
        (Int.natCast_dvd_natCast.1
        ((PadicEmbeddingAbove.factor_membership_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form hSpanning4 fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, hUSpec, co⟩ :=
    AnalyticUniformization2.CoversSystem.exists_abelianVariety_realization (F := F) (X := X.scale_transfer_props t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [period_map_smul, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.thetaBasis_scale t₀ form hSpanning4 fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, hUSpec.comp fun a => ⟨_, nsmul_inv_smul2 t₀ a⟩,
    fun a => ?_⟩
  change c.HasChartCoordinates (u (t • a)).toSchemeHom _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), nsmul_inv_smul2 s₀] using co (t • a)

end Reduction24

end
