/- Reading edition
Combines complex uniformization and lattice hypotheses with specialization over finitely
generated algebras to establish divisibility and torsion cardinalities over algebraically
closed fields.
-/

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.GroupTheory.IndexNSmul
import P.ExplicitBounds.A.AlgebraicClosureOfRationalsGaloisFacts

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry NumberField
variable {K F M : AlgebraicIntermediateField}

theorem map_point_to_scheme_hom {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : AbelianVariety4 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : Points2 A i) :
    (Points2.mapPoints A ψ h P).toSchemeHom = specMap3 ψ ≫ P.toSchemeHom := rfl

theorem map_points_injective_of_fields {K R R' : Type} [Field K] [Field R] [Field R'] (A : AbelianVariety4 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (Points2.mapPoints A ψ h) := by
  intro P Q e
  have : Flat (specMap3 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMap3 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMap3 ψ)
  exact Points2.ext ((cancel_epi (specMap3 ψ)).mp (congrArg Points2.toSchemeHom e))

theorem complex_torsion_lifts_to_geometric (h : TorsionCardinalityFormula) {A : AbelianVariety4 K} {σ : K →+* ℂ}
    {e : RationalAlgebraicClosure →+* ℂ}
    (he : e.comp (algebraMap K RationalAlgebraicClosure) = σ) {n : ℕ} (hn : n ≠ 0) {P : Points2 A σ}
      (hP : n • P = 0) :
    ∃ Q : AlgebraicPoints2 A, Points2.mapPoints A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := AlgebraicPoints2 A) n).ker →
    (nsmulAddMonoidHom (α := Points2 A σ) n).ker :=
    fun Q => ⟨Points2.mapPoints A e he Q.1, by
      show n • Points2.mapPoints A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A RationalAlgebraicClosure (algebraMap K RationalAlgebraicClosure) n hn
  have : Finite (nsmulAddMonoidHom (α := Points2 A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (map_points_injective_of_fields A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem nonempty_complex_embedding : Nonempty (RationalAlgebraicClosure →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[ℚ] ℂ)⟩

theorem mem_of_fixed_by_all [NumberField K] {z : RationalAlgebraicClosure} (h : ∀ g : absoluteFixingGroup K,
    g.1 z = z) : z ∈ K := by
  have := isGalois_rational_algebraic_closure K
  have h1 : z ∈ (⊥ : IntermediateField K RationalAlgebraicClosure) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry NumberField
section
section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem exists_specialization_of_fg {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem exists_specialization_ne_zero {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ :=
    exists_specialization_of_fg (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have hEval65 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← hEval65, map_mul]
  exact mul_eq_zero_of_left e _

theorem exists_scalar_of_finite_values {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := exists_specialization_ne_zero h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : AlgebraicIntermediateField} {X : AbelianVariety4 K}

theorem map_points_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R}
    {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : Points2 X i) :
    Points2.mapPoints X ψ h' (Points2.mapPoints X φ h P) = Points2.mapPoints X χ h'' P := by
  apply Points2.ext
  rw [map_point_to_scheme_hom, map_point_to_scheme_hom, map_point_to_scheme_hom, ← Category.assoc,
    specMap_comp4, e]

theorem map_points_id {R : Type} [CommRing R] {i : K →+* R} (h) (P : Points2 X i) :
    Points2.mapPoints X (RingHom.id R) h P = P := by
  apply Points2.ext
  rw [map_point_to_scheme_hom]
  simp [specMap3]

theorem map_points_injective_of_injective {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (Points2.mapPoints X φ h) := by
  intro P Q e
  have : IsDominant (specMap3 φ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact Points2.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((point_comp_structure_map2 P).trans (point_comp_structure_map2 Q).symm) (specMap3 φ)
      (congrArg Points2.toSchemeHom e))

variable {Ω : Type} [Field Ω] [Algebra RationalAlgebraicClosure Ω]

noncomputable abbrev baseMapViaAlgebraicClosure (K : AlgebraicIntermediateField) (R : Type) [CommRing R]
    [Algebra RationalAlgebraicClosure R] : K →+* R :=
  (algebraMap RationalAlgebraicClosure R).comp (algebraMap K RationalAlgebraicClosure)

theorem algHom_comp_base_embedding {R S : Type} [CommRing R] [CommRing S] [Algebra RationalAlgebraicClosure R]
    [Algebra RationalAlgebraicClosure S]
    (s : R →ₐ[RationalAlgebraicClosure] S) : (s : R →+* S).comp (baseMapViaAlgebraicClosure K R) = baseMapViaAlgebraicClosure K S :=
  RingHom.ext fun _ => s.commutes _

theorem exists_fg_model_with_descent (Q : Points2 X (baseMapViaAlgebraicClosure K Ω)) :
    ∃ (S : Subalgebra RationalAlgebraicClosure Ω) (_ : S.FG) (Q' : Points2 X (baseMapViaAlgebraicClosure K S)),
    Points2.mapPoints X (S.val : S →+* Ω) (algHom_comp_base_embedding _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[RationalAlgebraicClosure] RationalAlgebraicClosure =>
      Points2.mapPoints X (s : S →+* RationalAlgebraicClosure) (algHom_comp_base_embedding s) Q').Finite →
      ∃ P : AlgebraicPoints2 X, Points2.mapPoints X (algebraMap RationalAlgebraicClosure Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.toSchemeHom x))
  have hr : Set.range Q.toSchemeHom ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.toSchemeHom hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.toSchemeHom := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (baseMapViaAlgebraicClosure K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact point_comp_structure_map2 Q
  have hab' : ∀ y : K, a (b y) = algebraMap RationalAlgebraicClosure Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin RationalAlgebraicClosure (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : Points2 X i, P.toSchemeHom = specMap3 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (specMap3 c ≫ j) ?_), rfl⟩
    change (specMap3 c ≫ j) ≫ X.X.hom = specMap3 i
    rw [Category.assoc, ← hb, ← hc, ← specMap_comp4]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := baseMapViaAlgebraicClosure K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', Points2.ext ?_, fun hf => ?_⟩
  · rw [map_point_to_scheme_hom, hQ', ← Category.assoc, specMap_comp4, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[RationalAlgebraicClosure] RationalAlgebraicClosure,
      (Points2.mapPoints X (s : S →+* RationalAlgebraicClosure) (algHom_comp_base_embedding s) Q').toSchemeHom =
        specMap3 ((s : S →+* RationalAlgebraicClosure).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [map_point_to_scheme_hom, hQ', ← Category.assoc, specMap_comp4]
    have k : ∀ z, ∃ c, algebraMap RationalAlgebraicClosure S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine exists_scalar_of_finite_values ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[RationalAlgebraicClosure] RationalAlgebraicClosure =>
          Points2.mapPoints X (s : S →+* RationalAlgebraicClosure) (algHom_comp_base_embedding s) Q')
        fun s : S →ₐ[RationalAlgebraicClosure] RationalAlgebraicClosure => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg Points2.toSchemeHom h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of RationalAlgebraicClosure => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := exists_specialization_of_fg (S := S) ⟨_, rfl⟩
    refine ⟨Points2.mapPoints X (s : S →+* RationalAlgebraicClosure) (algHom_comp_base_embedding s) Q',
      Points2.ext ?_⟩
    rw [map_point_to_scheme_hom]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, specMap_comp4, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap RationalAlgebraicClosure Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem geometric_division_of_extension {n : ℕ} {P : AlgebraicPoints2 X}
    {Q : Points2 X (baseMapViaAlgebraicClosure K Ω)}
    (h : n • Q = Points2.mapPoints X (algebraMap RationalAlgebraicClosure Ω) rfl P) :
      ∃ Q₀ : AlgebraicPoints2 X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := exists_fg_model_with_descent Q
  obtain ⟨s⟩ := exists_specialization_of_fg hS
  have k : n • Q' = Points2.mapPoints X (algebraMap RationalAlgebraicClosure S) rfl P := by
    apply map_points_injective_of_injective (φ := (S.val : S →+* Ω)) Subtype.val_injective
      (algHom_comp_base_embedding _)
    rw [map_nsmul, e, h, map_points_comp _ _ _ _ (χ := algebraMap RationalAlgebraicClosure Ω) rfl]
  refine ⟨Points2.mapPoints X (s : S →+* RationalAlgebraicClosure) (algHom_comp_base_embedding s) Q', ?_⟩
  have := congrArg (Points2.mapPoints X (s : S →+* RationalAlgebraicClosure) (algHom_comp_base_embedding s)) k
  rw [map_nsmul] at this
  exact this.trans ((map_points_comp _ (s : S →+* RationalAlgebraicClosure) _ _ (χ := RingHom.id RationalAlgebraicClosure)
    (RingHom.ext s.commutes)
    rfl P).trans (map_points_id _ P))

theorem torsion_card_eq_of_finite {n : ℕ}
    (hf : Finite (nsmulAddMonoidHom (α := AlgebraicPoints2 X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := AlgebraicPoints2 X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := Points2 X (baseMapViaAlgebraicClosure K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P =>
    ⟨Points2.mapPoints X (algebraMap RationalAlgebraicClosure Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (map_points_injective_of_fields X _ rfl (congrArg Subtype.val e)),
      fun Q => ?_⟩
  · show n • Points2.mapPoints X (algebraMap RationalAlgebraicClosure Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := exists_fg_model_with_descent Q.1
    have k : n • Q' = 0 := by
      apply map_points_injective_of_injective (φ := (S.val : S →+* Ω)) Subtype.val_injective
        (algHom_comp_base_embedding _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ :=
      h ((Set.toFinite ((nsmulAddMonoidHom (α := AlgebraicPoints2 X) n).ker : Set
      (AlgebraicPoints2 X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (Points2.mapPoints X (s : S →+* RationalAlgebraicClosure) (algHom_comp_base_embedding s))
          n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, map_points_injective_of_fields X (algebraMap RationalAlgebraicClosure Ω) rfl ?_⟩, Subtype.ext hP⟩
    show Points2.mapPoints X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem division_and_torsion_of_lattice {I G : Type} [Fintype I] [AddCommGroup G] {u : (I →
    ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end

theorem geometric_torsion_of_uniformization2 (h₁ : UniformizationChartExists) (h₂ : UniformizationKernelIsLattice) :
    GeometricDivisionAndTorsion := by
  intro K X n hn
  obtain ⟨e⟩ := nonempty_complex_embedding
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (baseMapViaAlgebraicClosure K ℂ)
  obtain ⟨hEval65, k2⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := division_and_torsion_of_lattice hu.surj hEval65 k2 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := Points2 X (baseMapViaAlgebraicClosure K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (torsion_card_eq_of_finite ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (Points2.mapPoints X (algebraMap RationalAlgebraicClosure ℂ) rfl P)
    exact geometric_division_of_extension hQ
  · refine Finite.of_injective
      (β := (nsmulAddMonoidHom (α := Points2 X (baseMapViaAlgebraicClosure K ℂ)) n).ker)
      (fun P => ⟨Points2.mapPoints X (algebraMap RationalAlgebraicClosure ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (map_points_injective_of_fields X _ rfl (congrArg Subtype.val e))
    show n • Points2.mapPoints X (algebraMap RationalAlgebraicClosure ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem algebraically_closed_torsion_of_geom (h : GeometricDivisionAndTorsion) : TorsionCardinalityFormula := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K RationalAlgebraicClosure := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : RationalAlgebraicClosure →+* Ω, e.comp (algebraMap K RationalAlgebraicClosure) = i := by
    let _ := i.toAlgebra
    let e : RationalAlgebraicClosure →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (torsion_card_eq_of_finite (Ω := Ω) (Nat.finite_of_card_ne_zero
    (k ▸ pow_ne_zero _ hn))).symm.trans k

end ArithBounds.AbelianVariety2

end
