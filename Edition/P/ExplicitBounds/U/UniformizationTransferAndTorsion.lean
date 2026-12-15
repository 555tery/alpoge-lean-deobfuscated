/- Reading edition
Combines Jacobian chart derivatives with normalized exponentials to establish lattice
kernels, transfer uniformizations between embeddings, and derive geometric divisibility
and torsion cardinalities.
-/

import P.ExplicitBounds.U.UniformizationAndGeometricTorsion

section

section
open Module
namespace ArithBounds.AbelianVariety2.Abelian2

private theorem geom_sum_double {R : Type} [Ring R] (T : R) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), T ^ i = (1 + T) * ∑ i ∈ Finset.range k, (T ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      mul_add, ← pow_mul, add_mul 1 T (T ^ _), one_mul, pow_succ' T (2 * k), add_assoc]

private theorem geom_sum_and_pow_mod_two2 {R : Type} [Ring R] (S : R) (k : ℕ) :
    ∃ U V : R, ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = k + 2 * U ∧ (1 + 4 * S) ^ k = 1 + 2 * V := by
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨U, V, a, b⟩ := ih
    refine ⟨U + V, V + 2 * S + 4 * (V * S), ?_, ?_⟩
    · rw [Finset.sum_range_succ, a, b]
      push_cast
      noncomm_ring
    · rw [pow_succ, b]
      noncomm_ring

theorem geom_sum_two_power_factor {R : Type} [Ring R] {k : ℕ} (hK6 : k ≠ 0) :
    ∃ v : ℕ, ∀ S : R, ∃ U : R,
    ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = 2 ^ v • (1 + 2 * U) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · obtain ⟨v, h⟩ := ih m (by omega) (by omega)
      refine ⟨v + 1, fun S => ?_⟩
      obtain ⟨U, e⟩ := h (2 * S + 4 * (S * S))
      refine ⟨S + U + 2 * (S * U), ?_⟩
      rw [geom_sum_double, show (1 + 4 * S) ^ 2 = 1 + 4 * (2 * S + 4 * (S * S)) by noncomm_ring, e,
        mul_smul_comm, pow_succ, mul_smul]
      congr 1
      noncomm_ring
    · refine ⟨0, fun S => ?_⟩
      obtain ⟨U, -, a, -⟩ := geom_sum_and_pow_mod_two2 S (2 * m + 1)
      refine ⟨m + U, ?_⟩
      rw [a, pow_zero, one_smul]
      push_cast
      noncomm_ring

theorem periodic_orbit_first_step_eq {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] (B : ℕ →
    Λ) {k : ℕ} (hK6 : k ≠ 0)
    (h : B k = B 0) (T : ∀ j : ℕ, ∃ S : Λ →+ Λ, ∀ i < k, ∃ z,
      B (i + 1) = B i + 4 • S (B i) + 2 ^ j • z) :
    B 1 = B 0 := by
  obtain ⟨v, hWitness⟩ := geom_sum_two_power_factor (R := Module.End ℤ Λ) hK6
  have c {a b : Λ} {m : ℕ} (e : 2 ^ m • a = 2 ^ m • b) : a = b :=
    smul_right_injective Λ (pow_ne_zero m (two_ne_zero' ℤ)) (by
      simpa only [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat] using e)
  have coordWeight (U : Module.End ℤ Λ) (m : ℕ) :
    ∀ D z : Λ, D + 2 • U D = 2 ^ m • z → ∃ w, D = 2 ^ m • w := by
    induction m with
    | zero => exact fun D _ _ => ⟨D, by simp⟩
    | succ m ih =>
      intro D z e
      obtain ⟨D', rfl⟩ : ∃ D', D = 2 • D' :=
        ⟨2 ^ m • z - U D, by rw [smul_sub, ← mul_smul, ← pow_succ', ← e, add_sub_cancel_right]⟩
      obtain ⟨w, rfl⟩ := ih D' z (c (m := 1) (by
        rw [pow_one, smul_add, ← mul_smul 2 (2 ^ m), ← pow_succ', ← e, map_nsmul]))
      exact ⟨w, by rw [← mul_smul, ← pow_succ']⟩
  have key (m : ℕ) : ∃ w, B 1 - B 0 = 2 ^ m • w := by
    obtain ⟨S, hS⟩ := T (v + m)
    obtain ⟨U, hU⟩ := hWitness S.toIntLinearMap
    set A : Module.End ℤ Λ := 1 + 4 * S.toIntLinearMap with hA
    have a (x) : A x = x + 4 • S x := by simp [hA]
    have d (i) (l : i < k) : ∃ z, B (i + 1) - B i = (A ^ i) (B 1 - B 0) + 2 ^ (v + m) • z := by
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨z, e⟩ := ih (by omega)
        obtain ⟨x, ex⟩ := hS i (by omega)
        obtain ⟨y, hScale8⟩ := hS (i + 1) l
        rw [← a] at ex hScale8
        refine ⟨A z + y - x, ?_⟩
        rw [pow_succ', Module.End.mul_apply, smul_sub, smul_add, ← map_nsmul, add_sub, ← add_assoc,
          ← map_add, ← e, map_sub, hScale8]
        nth_rw 2 [ex]
        abel
    choose! z hz using d
    have s := Finset.sum_range_sub B k
    rw [Finset.sum_congr rfl fun i l => hz i (Finset.mem_range.1 l), Finset.sum_add_distrib,
      ← LinearMap.sum_apply, hU, ← Finset.smul_sum, h, sub_self, pow_add, mul_smul] at s
    refine coordWeight U m _ (-∑ i ∈ Finset.range k, z i) (c (m := v) ?_)
    rw [smul_neg, smul_neg, eq_neg_iff_add_eq_zero, ← s, LinearMap.smul_apply]
    simp
  let b := Free.chooseBasis ℤ Λ
  refine sub_eq_zero.1 (b.ext_elem fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨w, e⟩ := key (b.repr (B 1 - B 0) i).natAbs
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := 2 ^ (b.repr (B 1 - B 0) i).natAbs)
    ⟨b.repr w i, ?_⟩ ?_
  · conv_lhs => rw [e]
    simp
  · rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self

end ArithBounds.AbelianVariety2.Abelian2

end

namespace ArithBounds.AbelianVariety2.Abelian2

variable {V B C G ι : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup C]

theorem exists_quotient_action [Monoid G] (w : G →* AddMonoid.End C) (ρ : ι →
    V →+ C) (Λ : AddSubgroup V)
    (k : ∀ a, (∀ i, ρ i a = 0) → a ∈ Λ) (t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a')
    (s : ∀ γ, ∀ a ∈ Λ, ∃ a' ∈ Λ, ∀ i, w γ (ρ i a) = ρ i a') :
    ∃ Φ : G →* AddMonoid.End (V ⧸ Λ), ∀ γ (a a' : V), (∀ i, w γ (ρ i a) = ρ i a') → Φ γ a = a' := by
  have q : ∀ a b : V, (∀ i, ρ i a = ρ i b) → (a : V ⧸ Λ) = b := fun a b h =>
    QuotientAddGroup.eq_iff_sub_mem.2 (k _ fun i => by rw [map_sub, h, sub_self])
  choose F hF using t
  let f : G → V →+ V ⧸ Λ := fun γ => AddMonoidHom.mk' (fun a => (F γ a : V ⧸ Λ)) fun a b =>
    (q _ (F γ a + F γ b) fun i => by simp only [map_add, ← hF]).trans (QuotientAddGroup.mk_add ..)
  let φ : G → AddMonoid.End (V ⧸ Λ) := fun γ => QuotientAddGroup.lift Λ (f γ) fun a ha => by
    obtain ⟨a', m, e⟩ := s γ a ha
    exact (q (F γ a) a' fun i => by rw [← hF, e]).trans ((QuotientAddGroup.eq_zero_iff _).2 m)
  have h : ∀ γ (a a' : V), (∀ i, w γ (ρ i a) = ρ i a') → φ γ a = a' := fun γ a a' e =>
    q (F γ a) a' fun i => by rw [← hF, e]
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun γ γ' => AddMonoidHom.ext fun y => ?_⟩, h⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact h 1 a a fun i => by rw [map_one]; rfl
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    change φ (γ * γ') a = φ γ (φ γ' a)
    rw [h γ' a _ (hF γ' a), h γ _ _ (hF γ _)]
    exact h _ _ _ fun i => by rw [← hF, ← hF, map_mul]; rfl

theorem eq_zero_of_odd_and_two_power_smul {c j : ℕ} (hc : c.Coprime 2) {x : C} (p : c • x = 0)
    (q : 2 ^ j • x = 0) : x = 0 := by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right j)
  rw [← one_smul ℤ x, ← e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, p, q]
  simp

theorem vanish_on_two_primary_image (π : V →+ B) (D : B →+ C) {n c k : ℕ} (hc : c.Coprime 2)
    (d : n ∣ c * 2 ^ k)
    (v : ∀ a : V, ∃ b, a = 2 ^ k • b) (h : ∀ (j : ℕ) a, 2 ^ j • π a = 0 → n • D (π a) = 0) (j : ℕ)
    (a : V) (p : 2 ^ j • π a = 0) : D (π a) = 0 := by
  obtain ⟨b, rfl⟩ := v a
  obtain ⟨d, e⟩ := d
  refine eq_zero_of_odd_and_two_power_smul (j := j) hc ?_ (by rw [← map_nsmul, p, map_zero])
  rw [map_nsmul, map_nsmul, smul_smul, e, mul_comm, mul_smul, h (j + k) b (by
    rw [pow_add, mul_smul, ← map_nsmul π (2 ^ k), p]), smul_zero]

end ArithBounds.AbelianVariety2.Abelian2

section
open ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M L : AlgebraicIntermediateField} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety4 K}
  {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ → RationalAlgebraicClosure} {g l : ℕ} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ}

theorem exists_torsion_kernel_index_bound {G C : Type} [Group G] [AddCommGroup C]
    (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne',
    k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q =>
        Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

end ArithBounds.AbelianVariety2.Abelian2

end

end

end

section

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open Filter Topology CategoryTheory AlgebraicGeometry ArithBounds.AbelianVariety2.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : AlgebraicIntermediateField} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {A : AbelianVariety4 F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure IsHolomorphicAtOrigin (u : E → Points2 A σ) : Prop where
  zero : u 0 = 0
  hTranslate6 : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z =>
      evalSection2 (u z).toSchemeHom V s) 0

theorem normalized_holomorphic_at_origin {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ Points2 A σ}
    (h : IsNormalizedComplexUniformization t u) : IsHolomorphicAtOrigin u :=
  ⟨u.map_zero, fun W s hs => have := (h.hTranslate6 W s).1.mem_nhds hs
    ⟨this, (h.hTranslate6 W s).2.differentiableAt this⟩⟩

theorem IsHolomorphicAtOrigin.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E →
    Points2 A σ}
    (h : IsHolomorphicAtOrigin u) (L : E' →L[ℂ] E) : IsHolomorphicAtOrigin fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.hTranslate6 W s hs).1,
      DifferentiableAt.comp (g := fun z => evalSection2 (u z).toSchemeHom W s) 0
        (L.map_zero ▸ (h.hTranslate6 W s hs).2)
        L.differentiableAt⟩⟩

section
variable (C : StandardEtaleChart A n)

noncomputable def StandardEtaleChart.coordinate10 (l : Fin n) : C.S :=
  algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def StandardEtaleChart.coordinateSection (l : Fin n) : Γ(A.X.left, C.U) :=
  (C.sec (C.coordinate10 l)).choose

theorem StandardEtaleChart.coordinate_section_value {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    evalSection2 (Affine.specMap5 w ≫ Complex.underlyingSchemeHom C.θ) C.U (C.coordinateSection l) = w
      (C.coordinate10 l) :=
  ((section_value_comp_specMap C.le w).2 _).trans (congrArg w (C.sec (C.coordinate10 l)).choose_spec)

theorem StandardEtaleChart.one_eq_origin_comp_chart {R : Type} [CommRing R] [Algebra F R] :
    (1 : Complex.specOverField F R ⟶ A.X) = Complex.specOverMap2 ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [Complex.spec_over_map_comp, Category.assoc, ← C.one, MonObj.comp_one]

theorem StandardEtaleChart.zero_point_eq_origin_comp_chart (σ : F →+* ℂ) :
    (0 : Points2 A σ).toSchemeHom = Affine.specMap5 (σ.comp C.o.toRingHom) ≫ Complex.underlyingSchemeHom
    C.θ :=
  letI := σ.toAlgebra
  congrArg Complex.underlyingSchemeHom C.one_eq_origin_comp_chart

theorem StandardEtaleChart.zero_mem_iff_chart_origin_mem2 :
    ⊤ ≤ (0 : Points2 A σ).toSchemeHom ⁻¹ᵁ V ↔
    ⊤ ≤ (Affine.specMap5 C.o.toRingHom ≫ Complex.underlyingSchemeHom C.θ) ⁻¹ᵁ V := by
  rw [C.zero_point_eq_origin_comp_chart]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := section_value_locally_fraction _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [Affine.spec_map_comp, Category.assoc] using (section_value_comp_specMap h σ).1

theorem StandardEtaleChart.exists_differentiable_chart_lift_at_zero {u : E → Points2 A σ} (h : IsHolomorphicAtOrigin u) :
    ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0,
      (u x).toSchemeHom = Affine.specMap5 (Z x) ≫ Complex.underlyingSchemeHom C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ C.U →
        (u x).toSchemeHom = Affine.specMap5 w ≫ Complex.underlyingSchemeHom C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).toSchemeHom ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ :=
        Affine.factor_through_affine_open (Complex.underlyingSchemeHom C.θ) (u x).toSchemeHom (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := Complex.exists_alg_hom_factorization C.θ (P := (u x).toOverHom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ C.U :=
    h.zero ▸ C.zero_point_eq_origin_comp_chart σ ▸ (section_value_comp_specMap C.le _).1
  have h3 := (h.hTranslate6 _ 0 h0).1.mono h2
  refine ⟨Z, Affine.ring_hom_eq_of_chart_comp_eq (Complex.underlyingSchemeHom C.θ)
    ((h2 0 h0).symm.trans (h.zero ▸ C.zero_point_eq_origin_comp_chart σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.hTranslate6 _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (section_value_comp_specMap C.le _).2])

theorem StandardEtaleChart.exists_section_derivative_matrix {I : Type} [Fintype I]
    (h0 : ⊤ ≤ (Affine.specMap5 C.o.toRingHom ≫ Complex.underlyingSchemeHom C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → Points2 A σ), IsHolomorphicAtOrigin u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => evalSection2 (u z).toSchemeHom C.U (C.coordinateSection l)) L 0 ∧
        HasFDerivAt (fun z i => evalSection2 (u z).toSchemeHom V (t i)) M 0 ∧ ∀ v,
          M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => section_fderiv_linear_combination (fun a =>
    etale_differential_expansion (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, hOneLeZ2, hMulVec8, three_term_ratio_bound⟩ := C.exists_differentiable_chart_lift_at_zero h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((hMulVec8 (C.coordinate10 l)).hasFDerivAt).congr_of_eventuallyEq
    (three_term_ratio_bound.mono fun x hx => by simp only [hx, StandardEtaleChart.coordinate_section_value]), hasFDerivAt_pi.2 fun i =>
    ((section_value_differentiableAt_zero _ hMulVec8 (by
      simpa only [z0, Affine.spec_map_comp,
        Category.assoc] using (section_value_comp_specMap h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (three_term_ratio_bound.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 hOneLeZ2 hMulVec8, mulVec, dotProduct, StandardEtaleChart.coordinate10]

theorem StandardEtaleChart.exists_uniformization (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ Points2 A σ, IsNormalizedComplexUniformization C.coordinateSection u ∧
    DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ Points2 A σ)
      (L : E →L[ℂ] Fin n → ℂ), IsHolomorphicAtOrigin w → HasFDerivAt (fun z l =>
        evalSection2 (w z).toSchemeHom C.U (C.coordinateSection l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, hPt⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = Complex.specOverMap2 o ≫ C.θ := hPt ▸ C.one_eq_origin_comp_chart
  obtain ⟨e₀, a1, a2, a3⟩ := exists_etale_coordinate_chart (n := n) o
  have prodB : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1 : e₀.symm 0 = o := by rw [← prodB, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ : ∃ e : OpenPartialHomeomorph (Complex.specOverField F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (Complex.specOverMap2 w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = Complex.specOverMap2 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (Complex.is_open_embedding_affine_chart C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (Complex.is_open_embedding_affine_chart C.θ), fun _ =>
        rfl⟩
  have hAnalytic2 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : Complex.specOverField F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      Complex.specOverMap2 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (Complex.specOverMap2 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hDataZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      Complex.local_chart_fraction_formula C.θ h (congrArg Complex.underlyingSchemeHom (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((hDataZ (g (C.coordinate10 l))).div ((hDataZ f).pow (k (C.coordinate10 l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.coordinate10 l)))).congr ?_
    filter_upwards [(hDataZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsAnalyticGroupChart e := ⟨e1, by rw [ho, e2, prodB], by
    simp only [e3, Complex.mul_eq_product_map_comp]
    refine hAnalytic2 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← Complex.mul_eq_product_map_comp, Prod.fst_zero, Prod.snd_zero, b1, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := Complex.compact_space_of_proper2 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := Complex.exists_analytic_abelian_variety_chart A
  obtain ⟨u, u1, hLeMul3, hLeU, ⟨k, k1_2, hApplied8, hLower8⟩, u4⟩ := exists_exponential_with_lattice hc hd
  have chainDim : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [hApplied8]; exact (a3 a).differentiableAt)
      hLower8.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ Complex.underlyingSchemeHom (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ Complex.underlyingSchemeHom (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => evalSection2 (Complex.underlyingSchemeHom (u x).toMul) W s) z :=
          fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := Complex.exists_affine_chart_at_field_point (u z).toMul
    have ev_one_of_mem_open : ∀ᶠ x in 𝓝 0, Complex.underlyingSchemeHom (u (z + x)).toMul = Affine.specMap5
      (productMap w (e₀.symm (k x))).toRingHom ≫
        Complex.underlyingSchemeHom ((Complex.specOverMap2 includeLeft ≫ κ) *
          (Complex.specOverMap2 includeRight ≫ C.θ)) := k1_2.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3, Complex.mul_eq_product_map_comp]; rfl
    obtain ⟨hFirstProduct, hSecondProduct⟩ :=
      section_value_differentiableAt_zero (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (chainDim b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← ev_one_of_mem_open.self_of_nhds, add_zero]; exact hz) s
    have tendsto_complex_line_zero : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tendsto_complex_line_zero.eventually (ev_one_of_mem_open.and hFirstProduct)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ hSecondProduct)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tendsto_complex_line_zero.eventually ev_one_of_mem_open).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (evalSection2 · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, hLeMul3, hLeU,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : Points2 A σ => ⊤ ≤ P.toSchemeHom ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.zero_point_eq_origin_comp_chart σ ▸ (section_value_comp_specMap C.le _).1)
  · refine (hLower8.add_const fun l => o (C.coordinate10 l)).congr_of_eventuallyEq ?_
    filter_upwards [k1_2, (hApplied8 ▸ hLower8.continuousAt.tendsto :).eventually
      (prodB ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [e3] at h1
    refine (congrArg (fun P => evalSection2 (Complex.underlyingSchemeHom P) C.U (C.coordinateSection l))
      h1).trans ((C.coordinate_section_value _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, hOneLeZ2, hMulVec8, three_term_ratio_bound⟩ := C.exists_differentiable_chart_lift_at_zero hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, hOneLeZ2 x⟩
    have derivativeFourthPowerValue : ∀ᶠ x in 𝓝 0, (w x).toOverHom = Complex.specOverMap2 (Z' x) ≫ C.θ :=
      three_term_ratio_bound.mono fun x hx => Over.OverMorphism.ext hx
    have hZAux3 : Z' 0 = o := hPt ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (derivativeFourthPowerValue.mono fun x hx => hx.symm) ?_
      rw [ho, ← hZAux3]
      exact ((Complex.continuous_affine_point_map2 C.θ).tendsto _).comp
        (Complex.tendsto_alg_hom_iff.2 fun a => (hMulVec8 a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.coordinate10 l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [three_term_ratio_bound, derivativeFourthPowerValue] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, StandardEtaleChart.coordinate_section_value]
      rfl

end

theorem det_unit_and_inverse_of_right_inverse {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem normalized_uniformization_properties {t : Fin (dimension2 A) →
    Γ(A.X.left, V)} {u : (Fin (dimension2 A) → ℂ) →+ Points2 A σ}
    (h : IsNormalizedComplexUniformization t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (dimension2 A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (dimension2 A) → ℂ) →+ Points2 A τ, IsNormalizedComplexUniformization t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ Points2 A σ)
      (M : E →L[ℂ] Fin (dimension2 A) → ℂ), IsHolomorphicAtOrigin w → HasFDerivAt (fun z i =>
        evalSection2 (w z).toSchemeHom V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := exists_jacobian_chart_of_dimension A
  have h0 := C.zero_mem_iff_chart_origin_mem2.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.exists_section_derivative_matrix h0 t
  obtain ⟨L, M, l1, routing_lower_bound, routing_index_count_le_two_pow_T⟩ := hc σ _ u (normalized_holomorphic_at_origin h)
  obtain rfl := h.deriv.unique routing_lower_bound
  obtain ⟨c1, c2⟩ := det_unit_and_inverse_of_right_inverse routing_index_count_le_two_pow_T
  obtain ⟨u₀, -, hApplied8, hLower8, hFirstTerm⟩ := C.exists_uniformization σ
  have e := hFirstTerm _ u L (normalized_holomorphic_at_origin h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((routing_index_count_le_two_pow_T _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (routing_index_count_le_two_pow_T _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (hLower8.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (routing_index_count_le_two_pow_T v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.exists_uniformization τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, rho_inv_mul_rho, hBound2_2⟩ := hc τ _ _ ((normalized_holomorphic_at_origin v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l =>
      evalSection2 (v z).toSchemeHom C.U (C.coordinateSection l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.hTranslate6 W s).1.preimage N.continuous,
        (v1.hTranslate6 W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.zero_mem_iff_chart_origin_mem2.2 h0, rho_inv_mul_rho.congr_fderiv (ContinuousLinearMap.ext
        fun x => ?_)⟩
    rw [hBound2_2, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, rho_inv_mul_rho, hBound2_2⟩ := hc σ _ w hw
    rw [hFirstTerm E w L' hw m1, e, hM.unique rho_inv_mul_rho, c2, hBound2_2, (inv σ _).1]

end ArithBounds.AbelianVariety2

end

namespace ArithBounds.AbelianVariety2

open Filter Topology CategoryTheory AlgebraicGeometry Limits ArithBounds.AbelianVariety2.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem uniformization_chart_exists : UniformizationChartExists := fun _ X => by
  obtain ⟨C⟩ := exists_jacobian_chart_of_dimension X
  exact ⟨⟨C.U, C.coordinateSection, fun σ => (C.exists_uniformization σ).imp fun _ h => h.1⟩⟩

theorem uniformization_kernel_is_lattice : UniformizationKernelIsLattice :=
  fun _ _ _ _ _ _ h => (normalized_uniformization_properties h).1

end ArithBounds.AbelianVariety2

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField
variable {K : AlgebraicIntermediateField} [NumberField K]

theorem geometric_division_and_torsion : GeometricDivisionAndTorsion := by
  exact geometric_torsion_of_uniformization2 uniformization_chart_exists uniformization_kernel_is_lattice

end ArithBounds.AbelianVariety2

end

namespace ArithBounds.AbelianVariety2

open Filter Topology CategoryTheory AlgebraicGeometry Limits ArithBounds.AbelianVariety2.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem uniformization_embedding_transfer : UniformizationEmbeddingTransfer :=
  fun _ _ _ _ _ τ _ h => (normalized_uniformization_properties h).2.1 τ

end ArithBounds.AbelianVariety2

end
