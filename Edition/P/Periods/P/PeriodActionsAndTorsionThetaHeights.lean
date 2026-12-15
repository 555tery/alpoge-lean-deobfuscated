/- Reading edition
Constructs compatible Galois actions on period representations and derives field, height,
and algebraicity bounds for normalized theta translates at torsion points.
-/

import P.ExplicitBounds.E.ExplicitNumberFieldTowerDiscriminantBound
import P.Periods.P.PeriodHeightsAndThetaModelRealization
import P.Periods.P.PolarizedPeriodsAndGaloisPairings
import P.Periods.T.ThetaHeightBoundsAndLatticeRealization

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ}

open CategoryTheory in
theorem exists_galois_rep_on_sections [NumberField K] {A : AbelianVariety4 K}
    {j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 A e} (t : Abelian2.IsPeriodUniformization A Ω j) :
    ∃ φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ (Abelian2.ComplexPoints2 A e),
      Torsion7.ThetaAction Ω j φ ∧
      (∀ σ P, (φ σ P).toSchemeHom = specMap3 (σ.1 : ℂ →+* ℂ) ≫ P.toSchemeHom) ∧
        ∀ (σ : RingAut ℂ) (γ : absoluteFixingGroup K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → Torsion7.RespectsTorsionPairing j φ B σ →
          TransformsWeilPairing j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Points2.mapPoints A (i := algebraMap K RationalAlgebraicClosure) e rfl
  have inj : Function.Injective io := map_points_injective_of_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : Abelian2.ComplexPoints2 A e} (q : n • y = 0) : ∃ P, io P = y :=
    complex_torsion_lifts_to_geometric
      (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl z q
  have fx (σ : pointwiseFixingSubgroup (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : pointwiseFixingSubgroup (e '' K) →* Module.End ℤ (Abelian2.ComplexPoints2 A e) :=
    { toFun σ := (Abelian2.complexPointAutAction A (fx σ)).toIntLinearMap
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
  have ga : Torsion7.ThetaAction Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_fixer_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_fixing_group_elem_of_complex_aut e (fx σ)
      rw [exists_gl_conj_of_reindex σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.local_theta_compatibility (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have hFixK2 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨Torsion7.mem_fixing_group_of_fixes_image hFixK2, by
        rw [← ha, ← ha']; exact exists_gl_conj_of_reindex _ γ hσ P⟩ ⟨Torsion7.mem_fixing_group_of_fixes_image hFixK2, by
          rw [← hb, ← hb']; exact exists_gl_conj_of_reindex _ γ hσ Q⟩

theorem eq_sixteen_smul_of_congruences {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ ProfiniteIntegers2} {c : ProfiniteIntegers2}
    {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : ScalesPolarization r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ,
      R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine ProfiniteIntegers2.map_intCast_injective (((isUnit_transpose _).2 hr).mul_left_cancel
    (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → ProfiniteIntegers2) = 16 • E.map (↑) from map_nsmul
    (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem galois_theta_transformation {A : AbelianVariety5 K} {F : AnalyticUniformization2 A e g} {χ E}
    (hχ : IsCyclotomicCharacter χ)
    (inv : ∀ s, ScalesPolarization (F.law s) (χ s) E E) {j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2
      (Abelian2.toVariety4 A) e} {φ} (ga : Torsion7.ThetaAction Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : absoluteFixingGroup K) B, (∀ z, σ (e z) = e (γ.1 z)) →
      Torsion7.RespectsTorsionPairing j φ B σ →
      TransformsWeilPairing j γ σ fun a b => B a b) {T : (symplecticIndex g → ℝ) →ₗ[ℝ] RealCoordinatePair (Fin g)}
        (hSurj28 : Function.Surjective T)
    (hjT : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : symplecticIndex g → ℤ,
      j (T fun i => m i) = 0)
    (hsym : ∀ x y, symplecticPairing3 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : pointwiseFixingSubgroup (e '' K)) :
    ∃ G, IsThetaForm Ω 1 G ∧ (∀ l, j l = 0 → twisted_translate 1 (16 • l) G = G) ∧ ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        φ σ (j a) = j (U a) ∧
        σ.1 (theta7 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (expPiI (16 * symplecticPairing3 a b)) = expPiI (16 * symplecticPairing3
            (U a) (U b)) := by
  have hFixK2 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := exists_fixing_group_elem_of_complex_aut e hFixK2
  obtain ⟨B, G, int, holomorphic, law⟩ := Torsion7.exists_integral_form_and_theta_lifts ga hFixK2
  have pair := key σ.1 s B hσ (Torsion7.respects_pairing_of_linear_lifts hFixK2 int fun n n0 =>
    (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
      toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : symplecticIndex g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have target_matches : of D = 16 • E := eq_sixteen_smul_of_congruences ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (pairing_conj_of_cyclotomic (s := ⟨s.1, s.2⟩) hχ hσ hjT hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * symplecticPairing3 a b := by
    obtain ⟨x, rfl⟩ := hSurj28 a
    obtain ⟨y, rfl⟩ := hSurj28 b
    rw [hD, hsym, target_matches, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (holomorphic eq).1, (holomorphic eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem AnalyticUniformization2.exists_affinePairCover2 [NumberField K] {A : AbelianVariety5 K} (F : AnalyticUniformization2 A e g)
    {χ E k}
    (hχ : IsCyclotomicCharacter χ) (hE : IsPolarizationForm F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, ScalesPolarization (F.law s) (χ s) E E) : ∃ X : GaloisThetaSystem2 g k _ _, F.CoversSystem X := by
  obtain ⟨Ω, N, C, hOmegaPos, hN, hP, hC⟩ := exists_normalized_period_matrix2 F.riemann_form hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have jacDet : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := hOmegaPos.exists_period_map_equiv
  let T : (symplecticIndex g → ℝ) →ₗ[ℝ] RealCoordinatePair (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ periodMap Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, periodMap]
    congr 3 <;> exact funext fun i => by simp [T, complexifyVector, mulVec, dotProduct]
  have hM4 (m : symplecticIndex g → ℤ) :
    T (fun i => m i) = integerToRealPair ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, integerToRealPair, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 (Abelian2.toVariety4 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ periodMap Ω a) := by rw [← hper]; rfl
  have hjT (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : symplecticIndex g → ℤ) : j (T fun i => m i) = 0 := (hjT _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : Abelian2.IsPeriodUniformization (Abelian2.toVariety4 A) Ω j := ⟨F.dim_eq, hOmegaPos, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_lattice_iff_eq_int_pair.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (hM4 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 jacDet, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_lattice_iff_eq_int_pair.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [hM4, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show integerToRealPair _ = C.det • integerToRealPair l by
        ext <;> simp [integerToRealPair], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩, hN, hj⟩
  have hsym (x y) : symplecticPairing3 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, symplecticPairing3, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have hSurj28 : Function.Surjective T :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 jacDet)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := exists_galois_rep_on_sections t
  have exp (l) : j (k • integerToRealPair l) = 0 := by
    obtain ⟨E', hEPrime⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero jacDet).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, hEPrime, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [hM4, mulVec_mulVec, q, smul_mulVec, one_mulVec,
      show integerToRealPair _ = k • integerToRealPair l by ext <;> simp [integerToRealPair]] at this
  have polynomial_action := galois_theta_transformation hχ inv ga key hSurj28 hjT zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, hOmegaPos, k₀, t.surjective, fun a z => mem_lattice_iff_eq_int_pair.1 (t.ker.1 z), exp,
    polynomial_action⟩, ⟨N, hN, hj⟩, mor⟩

end Reduction24

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.Embedding6 ArithBounds.NumberFieldHeights3
    ArithBounds.CoordinateBoundParameters ArithBounds.TorsionTower
namespace Reduction24

open Matrix Module NumberField Height

theorem exists_bounded_field_separator {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ}
    (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, HasBoundedHeight2 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x,
        σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := exists_small_primitive_element2 hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl,
    (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((ArithmeticCore.GoodReduction2.ht_le_log_of_integral_of_embeddings int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_,
      fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem exists_restriction_to_alg_closure (e : RationalAlgebraicClosure →+* ℂ) (σ : RingAut ℂ) :
    ∃ γ : RingAut RationalAlgebraicClosure, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ RationalAlgebraicClosure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ RationalAlgebraicClosure := IsAlgClosure.normal ℚ RationalAlgebraicClosure
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal RationalAlgebraicClosure).toRingEquiv, τ.restrictNormal_commutes RationalAlgebraicClosure⟩

variable {K : AlgebraicIntermediateField} {A : AbelianVariety5 K} {e : RationalAlgebraicClosure →+* ℂ} {g k N M : ℕ}

theorem AnalyticUniformization2.exists_torsion_point_preimage (F : AnalyticUniformization2 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : GeometricPoints2 A, N • P = 0 ∧ Points4.mapPoints A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.exponential.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_,
    (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.hGaloisAction 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : symplecticIndex g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem AnalyticUniformization2.torsion_field_bounds [NumberField K] (F : AnalyticUniformization2 A e g) {X : GaloisThetaSystem2 g k _ _}
    (c : F.CoversSystem X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), n < E.p → InertiaFixesTorsion2 A w) :
    ∃ (L : AlgebraicIntermediateField) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (TorsionTower.discrExponentBound D * (n * n.factorial + n + 1)) ∧
        ∀ σ : pointwiseFixingSubgroup2 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := finite_geometric_torsion2 geometric_division_and_torsion
    (Abelian2.toVariety4 A) N₀
  obtain ⟨L, _, -, deg, fix⟩ :=
    TorsionTower.exists_torsion_field_of_bounded_degree (DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K)
    (AlgebraicPoints2 (Abelian2.toVariety4 A))) fin
    ((geometric_division_and_torsion _ (Abelian2.toVariety4 A) _ N₀).2.le.trans
      (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (exists_finite_fixer_of_finite_set fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := exists_small_prime_places K n
  refine ⟨L, ‹_›, deg, natAbs_le_three_pow_of_log_bound hK size (log_discr_tower_le deg S fun w hw hf γ i =>
    (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.exists_torsion_point_preimage N₀ hy
  obtain ⟨γ, hγ⟩ := exists_restriction_to_alg_closure e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : absoluteFixingGroup2 K) • P =
    P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine Points4.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (specMap4 e) P.toSchemeHom) =
    CategoryTheory.CategoryStruct.comp (specMap4 e)
      (CategoryTheory.CategoryStruct.comp (specMap4 (γ : RationalAlgebraicClosure →+* RationalAlgebraicClosure))
        P.toSchemeHom)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : RationalAlgebraicClosure →+* RationalAlgebraicClosure) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem GaloisThetaSystem2.translate_eq_zero_or_phase_mul_theta {C : Type} [AddCommGroup C] {Γ} (X : GaloisThetaSystem2 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.translatedTheta b x = 0 ∨ ∃ (n : ℤ) (r : BoundedCoordinatePair (Fin g) M),
      X.translatedTheta b x = expPiI (1 / M ^ 2) ^ n * thetaNullValue M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = scaledLatticePoint M l := by
    rw [scaledLatticePoint, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold GaloisThetaSystem2.translatedTheta
  split_ifs
  · exact .inr (theta_coord_eq_translate X.isPeriodMatrix _ b ▸ exists_theta_torsion_eq_thetaNull X.isPeriodMatrix M₀ d l b)
  · exact .inl rfl

theorem GaloisThetaSystem2.exists_normalized_translate_height_le {C : Type} [AddCommGroup C] {Γ} (X : GaloisThetaSystem2 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (thetaNullValue M X.Ω b₀)⁻¹ * X.translatedTheta a x = z.i y ∧
      logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, kappa, hκ⟩ := z.hMatches
  rw [eq] at hκ
  rcases X.translate_eq_zero_or_phase_mul_theta M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← expPiI_intCast_mul,
      exp_pi_i_eq_of_add_two_int (t := 0) 1 (by push_cast; field_simp; ring), exp_pi_i_zero])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ kappa, mul_left_comm,
      inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (mul_height_ratio_le _ _ _)

theorem GaloisThetaSystem2.normalized_translate_isAlgebraic {C : Type} [AddCommGroup C] {Γ} (X : GaloisThetaSystem2 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {c ε θ} (thetaRelation : ComplexThetaRealization e X.Ω c ε θ) {b₀} (n₀ : thetaNullValue M X.Ω b₀ ≠ 0) (a) {m : ℕ}
      (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((thetaNullValue M X.Ω b₀)⁻¹ • X.translatedTheta a) x) := by
  have alg (y : RationalAlgebraicClosure) : IsAlgebraic ℚ (e y) :=
    ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have hFourier (j : ℕ) (r : BoundedCoordinatePair (Fin g) j) : thetaNullValue j X.Ω r = c * e (θ (boundedToRationalPair r)) :=
    .trans (congrArg (theta7 X.Ω) (by
      ext <;> simp [boundedToRealPair, rationalToRealPair,
        boundedToRationalPair])) (thetaRelation.hFourier (boundedToRationalPair r))
  have root (j : ℕ) : expPiI (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) :=
    ((thetaRelation.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.translate_eq_zero_or_phase_mul_theta (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [hFourier] at n₀
  rw [v, hFourier M, hFourier (M * m), root, mul_left_comm, inv_mul_eq_div,
    mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

end Reduction24

end
