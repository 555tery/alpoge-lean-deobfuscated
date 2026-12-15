/- Reading edition
Uses congruences for integral bilinear forms to construct rational linear lifts preserving
theta and pairing data for automorphisms fixing eight-torsion and a specified eighth root
of unity.
-/

import Mathlib.Algebra.Category.Grp.AB
import P.ExplicitBounds.T.ThetaUniformizationAndGaloisAction
import P.ExplicitBounds.G.GaloisActionsOnThetaTorsion

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {A B C : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ} {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}

private theorem exists_integral_bilinear_lift {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R}
    (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by
        rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem exists_cyclotomic_exponent_mod_four {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ}
    (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, expPiI ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
        ζ ^ z := by
  have n0 : 8 * m ≠ 0 := by omega
  have : NeZero (8 * m) := ⟨n0⟩
  have c0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0
  have p := Complex.isPrimitiveRoot_exp _ n0
  have q : Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ (2 * m) = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I
    push_cast
    field_simp
    ring
  have r : ∀ z : ℤ, expPiI ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 *
    (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [expPiI, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  generalize Complex.exp _ = ζ at p q r
  obtain ⟨χ, -, hχ⟩ := p.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, p.pow_eq_one, map_one])
  have k : ∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → ((8 * m : ℕ) : ℤ) ∣ y - χ * x := fun x y e => by
    rw [← p.zpow_eq_one_iff_dvd, zpow_sub₀ (p.ne_zero n0), ← e, map_zpow₀, ← hχ, _root_.zpow_mul,
      zpow_natCast, div_self (zpow_ne_zero _ (pow_ne_zero _ (p.ne_zero n0)))]
  obtain ⟨t, ht⟩ := k (2 * m : ℕ) (2 * m : ℕ) (by rw [zpow_natCast, q, i])
  have : (χ : ℤ) = 1 + 4 * -t := mul_left_cancel₀ (a := 2 * (m : ℤ)) (by omega) (by
    push_cast at ht
    linear_combination -ht)
  exact ⟨ζ, -t, fun x y e => Dvd.dvd.trans ⟨8, by push_cast; ring⟩ (this ▸ k x y e), r⟩

private theorem exists_bilinear_update_mod_two_pow {L : Type} [AddCommGroup L] {β : ℕ →
    L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L}
    {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := exists_integral_bilinear_lift (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

private theorem exists_lattice_correction_mod_eight {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : RealCoordinatePair (Fin g) →+ G} {φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ G}
      (h : Torsion7.ThetaAction Ω j φ)
    (σ : pointwiseFixingSubgroup (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (hScaleFix : ∀ x : RealCoordinatePair (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, Torsion7.IsActionLift j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have hFixK2 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (Torsion7.exists_action_lift_and_preimage h hFixK2 (c • x.1)).2
    have := f (m • a) (by
      rw [← mul_smul]; exact (Torsion7.action_lift_nsmul_zero_iff hFixK2 ha _).2 ((hScaleFix _).symm ▸
        x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, hScaleFix, add_sub_cancel, smul_comm, hScaleFix]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

theorem pairing_control_of_fix_eight_torsion [NumberField K] {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : RealCoordinatePair (Fin g) →+ G} {φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ G}
      (h : Torsion7.ThetaAction Ω j φ)
    (σ : pointwiseFixingSubgroup (e '' K)) (f : ∀ a, j (8 • a) = 0 →
      φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    Torsion7.RespectsTorsionPairing j φ (scaledSymplecticForm g) σ.1 := by
  have hFixK2 : ∀ s : pointwiseFixingSubgroup (e '' K), ∀ z ∈ K, s.1 (e z) = e z :=
    fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => Torsion7.exists_integral_form_and_theta_lifts h (hFixK2 (σ ^ n))
  have pr := fun n => Torsion7.respects_pairing_of_linear_lifts (hFixK2 _) (a1 n) fun m m0 =>
    let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := Torsion7.exists_finset_fixing_scaled_pairing h
  obtain ⟨γ, hγ⟩ := exists_fixing_group_elem_of_complex_aut e (hFixK2 σ)
  obtain ⟨k, hK6, hk⟩ := exists_nonzero_pow_fixes_finset S γ.1
  have scale2 : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have hPairing14 := Torsion7.torsion_pairing_form_unique h (hFixK2 _) (pr 0) (hS (γ ^ 0) (fun _ _ =>
    rfl) _ (scale2 0))
  have scaledBoxBudget := Torsion7.torsion_pairing_form_unique h (hFixK2 _) (pr k) (hS (γ ^ k) hk _ (scale2 k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (standardPairBasis g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (standardPairBasis g)))
        (h.ker.1.trans (lattice_le_of_basis_mem
        (G := (Submodule.span ℤ (Set.range (standardPairBasis g))).toAddSubgroup) fun i =>
          Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => exists_integral_bilinear_lift (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := periodic_orbit_first_step_eq β hK6 (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [scaledBoxBudget, ← hPairing14]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, hOneLeZ2, topGram⟩ := exists_cyclotomic_exponent_mod_four i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at topGram
    have hScaleFix : ∀ x : RealCoordinatePair (Fin g), (8 * m) • c • x = x :=
      hc ▸ Torsion7.nsmul_inv_nat_smul n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (hScaleFix _).symm ▸ x.2
    obtain ⟨W, hW⟩ := exists_lattice_correction_mod_eight h σ f hScaleFix
    refine exists_bilinear_update_mod_two_pow (W := W) (t := t) (hm ▸ fun n x y => hOneLeZ2 _ _ ?_)
    obtain ⟨a, ha⟩ :=
      (Torsion7.exists_action_lift_and_preimage h (hFixK2 (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ :=
      (Torsion7.exists_action_lift_and_preimage h (hFixK2 (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (Torsion7.action_lift_nsmul_zero_iff (hFixK2 _) ha _).2 (d0 _)
    have hPairing14 := (Torsion7.action_lift_nsmul_zero_iff (hFixK2 _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 hPairing14 ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 :=
      e2 _ _ _ _ _ n0 a0 hPairing14 (Torsion7.action_lift_mul ha (hW x))
      (Torsion7.action_lift_mul hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← topGram, ← topGram]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, bilinForm_ext_scaled_basis (A := B 1) (A' :=
    B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (standard_pair_basis_mem_lattice r)⟩
    ⟨_, hm _ (standard_pair_basis_mem_lattice s)⟩).trans (by rw [key, ← hβ]), hPairing14] at this

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {A B C : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}

variable (ε A) in
def FixesEightTorsionAndRoot (γ : absoluteFixingGroup K) : Prop :=
  (∀ P : AlgebraicPoints2 A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def HasThetaAndPairingLifts (γ : absoluteFixingGroup K) : Prop :=
  ∃ F, IsThetaForm X.Ω 1 F ∧
  (∀ l, π l = 0 → twisted_translate 1 (rationalToRealPair (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (rationalToRealPair (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (rationalSymplecticPairing a b)) = ε (rationalSymplecticPairing (U a) (U b))

open CategoryTheory in
theorem IsCompatibleTorsionModel.theta_and_pairing_lifts_of_fix_eight [NumberField K] (h : IsCompatibleTorsionModel A X π)
    {γ : absoluteFixingGroup K} (f : FixesEightTorsionAndRoot A ε γ) : HasThetaAndPairingLifts X π γ := by
  obtain ⟨j, t, hπ⟩ := h.hAnalytic2
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Points2.mapPoints A (i := algebraMap K RationalAlgebraicClosure) e rfl
  replace hπ : ∀ a, io (π a) = j (rationalToRealPair a) := hπ
  have inj : Function.Injective io := map_points_injective_of_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : ComplexPoints2 A e} (q : n • y = 0) : ∃ P, io P = y :=
    complex_torsion_lifts_to_geometric
      (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl z q
  have fx (σ : pointwiseFixingSubgroup (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ (ComplexPoints2 A e) :=
    { toFun σ := (complexPointAutAction A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => Points2.ext (by
        change specMap3 (RingHom.id ℂ) ≫ P.toSchemeHom = _
        simp [specMap3])
      map_mul' σ τ := LinearMap.ext fun P => Points2.ext (by
        change specMap3 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.toSchemeHom =
          specMap3 (σ.1 : ℂ →+* ℂ) ≫ specMap3 (τ.1 : ℂ →+* ℂ) ≫ P.toSchemeHom
        simp [specMap3]) }
  have exists_gl_conj_of_reindex (σ : pointwiseFixingSubgroup (e '' K)) (ν : absoluteFixingGroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := Points2.ext (by
    change specMap3 (σ.1 : ℂ →+* ℂ) ≫ specMap3 e ≫ _ =
      specMap3 e ≫ specMap3 (ν.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure) ≫ _
    rw [← Category.assoc, ← Category.assoc, specMap_comp4, specMap_comp4]
    congr 2
    exact RingHom.ext q)
  have ga : Torsion7.ThetaAction X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_fixer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_fixing_group_elem_of_complex_aut e (fx σ)
      rw [exists_gl_conj_of_reindex σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.local_theta_compatibility (fx σ)⟩
  obtain ⟨σ, hσ⟩ := exists_complex_aut_extending_field_aut e γ.1
  have hFixK2 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := pairing_control_of_fix_eight_torsion ga ⟨σ, Torsion7.mem_fixing_group_of_fixes_image hFixK2⟩
    (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, exists_gl_conj_of_reindex _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.thetaRelation.ex, expPiI, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := Torsion7.exists_integral_form_and_theta_lifts ga hFixK2
  obtain rfl :=
    Torsion7.torsion_pairing_form_unique ga hFixK2
    (Torsion7.respects_pairing_of_linear_lifts hFixK2 a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N hPos13 => ?_⟩
  · rw [cast_rat_pair_nsmul, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : RealCoordinatePair (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • rationalToRealPair a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← cast_rat_pair_nsmul, ← hπ, ha, map_zero]
  have hTorsMul : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := exists_rational_lattice_restriction (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (hTorsMul _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, rationalToRealPair (((m : ℚ)⁻¹ • U₁) a) = U (rationalToRealPair a) := fun a => by
    rw [LinearMap.smul_apply, real_pair_cast_rat_smul, v₁, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.thetaRelation.sg.theta_ne_zero
    (X.thetaRelation.sg.theta_is_theta_form.continuous2.ext_on dense_torsion_pairs
      continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := exists_rational_pair_of_torsion hx
      exact (X.thetaRelation.hFourier a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (rationalToRealPair a) (hTorsMul _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← cast_rat_pair_nsmul, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (exists_gl_conj_of_reindex _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.thetaRelation.hFourier, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [scaledSymplecticForm, LinearMap.mk₂_apply] at this
    simp only [map_smul, symplectic_smul_left, symplectic_smul_right] at this
    rw [← hσ, X.thetaRelation.ex, X.thetaRelation.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
      ← real_symplectic_cast_rat,
      ← real_symplectic_cast_rat, v, v]
    convert this using 3 <;> push_cast <;> ring

end ArithBounds.AbelianVariety2.Abelian2

end

end
