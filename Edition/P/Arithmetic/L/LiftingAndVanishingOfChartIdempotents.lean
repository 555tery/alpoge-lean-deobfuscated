/- Reading edition
Lifts compatible chart idempotents modulo ideal powers and uses graded gluing to propagate
vanishing at a chosen residue point across all charts.
-/

module
public import P.Arithmetic.G.GradedPiecesAndChartLocalizations
public import P.Arithmetic.A.ArtinReesAndFiniteQuotients

@[expose] public section

noncomputable section

namespace ArithmeticCore.VarietyChartAndMorphismExistence

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem exists_idempotent_lift_mod_pow {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) (x : A)
    (hx : x * x - x ∈ I.map (algebraMap B A)) :
    ∃ x' : A, x' - x ∈ I.map (algebraMap B A) ∧ x' * x' - x' ∈ (I ^ n).map (algebraMap B A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, by simp, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  have hle : (I ^ n).map (algebraMap B A) ≤ I.map (algebraMap B A) :=
    Ideal.map_mono (Ideal.pow_le_self hn.ne')
  have hKerNilpotent : ∀ z ∈ RingHom.ker (Ideal.Quotient.factor hle), IsNilpotent z := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow hz n
  obtain ⟨e', hLiftIdempotent, hLiftEq⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ hKerNilpotent
    (Ideal.Quotient.mk (I.map (algebraMap B A)) x) ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.factor_mk _ _⟩
    (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x', ?_, ?_⟩
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hLiftEq
  · rwa [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at hLiftIdempotent

theorem idempotent_lift_unique_mod_pow {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) {x x' : A}
    (hx : x * x - x ∈ (I ^ n).map (algebraMap B A)) (hx' : x' * x' - x' ∈ (I ^ n).map (algebraMap B A))
    (h : x - x' ∈ I.map (algebraMap B A)) : x - x' ∈ (I ^ n).map (algebraMap B A) := by
  rw [← Ideal.Quotient.eq]
  refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ ?_ ⟨n, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx'
  · rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow h n

theorem lift_compatible_chart_idempotents {y : ι → K} (𝔪 : Ideal B) (n : ℕ) (e : ι → K) (he : ∀ c, e c ∈ chart2 B y c)
    (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (chart2 B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (chart2 B y c ⊔ chart2 B y c').toSubmodule) :
    ∃ e' : ι → K, (∀ c, e' c ∈ chart2 B y c) ∧ (∀ c, e' c - e c ∈ 𝔪 • (chart2 B y c).toSubmodule) ∧
      (∀ c, e' c * e' c - e' c ∈ 𝔪 ^ n • (chart2 B y c).toSubmodule) ∧
      ∀ c c', e' c - e' c' ∈ 𝔪 ^ n • (chart2 B y c ⊔ chart2 B y c').toSubmodule := by
  have key : ∀ c, ∃ x : chart2 B y c, ((x : K) - e c ∈ 𝔪 • (chart2 B y c).toSubmodule) ∧
      (x : K) * x - x ∈ 𝔪 ^ n • (chart2 B y c).toSubmodule := by
    intro c
    obtain ⟨x, h1, h2⟩ := exists_idempotent_lift_mod_pow 𝔪 n (⟨e c, he c⟩ : chart2 B y c)
      ((mem_ideal_smul_iff_mem_map _ _ _).mp (hi c))
    exact ⟨x, (mem_ideal_smul_iff_mem_map _ _ (x - ⟨e c, he c⟩)).mpr h1,
      (mem_ideal_smul_iff_mem_map _ _ (x * x - x)).mpr h2⟩
  choose x hx1 hx2 using key
  refine ⟨fun c => x c, fun c => (x c).2, hx1, hx2, fun c c' => ?_⟩
  have mono : ∀ (I : Ideal B) {D D' : Subalgebra B K}, D ≤ D' →
      I • D.toSubmodule ≤ I • D'.toSubmodule := fun I _ _ h => Submodule.smul_mono le_rfl fun _ hz => h hz
  have hl : chart2 B y c ≤ chart2 B y c ⊔ chart2 B y c' := le_sup_left
  have hr : chart2 B y c' ≤ chart2 B y c ⊔ chart2 B y c' := le_sup_right
  let u : ↥(chart2 B y c ⊔ chart2 B y c') := ⟨x c, hl (x c).2⟩
  let u' : ↥(chart2 B y c ⊔ chart2 B y c') := ⟨x c', hr (x c').2⟩
  have h3 : (x c : K) - x c' = ((x c : K) - e c) - ((x c' : K) - e c') + (e c - e c') := by ring
  have h4 : (u : K) - u' ∈ 𝔪 • (chart2 B y c ⊔ chart2 B y c').toSubmodule := by
    show (x c : K) - x c' ∈ _
    rw [h3]
    exact add_mem (sub_mem (mono _ hl (hx1 c)) (mono _ hr (hx1 c'))) (hc c c')
  exact (mem_ideal_smul_iff_mem_map _ _ (u - u')).mpr (idempotent_lift_unique_mod_pow 𝔪 n
    ((mem_ideal_smul_iff_mem_map _ _ (u * u - u)).mp (mono _ hl (hx2 c)))
    ((mem_ideal_smul_iff_mem_map _ _ (u' * u' - u')).mp (mono _ hr (hx2 c')))
    ((mem_ideal_smul_iff_mem_map _ _ (u - u')).mp h4))

theorem graded_piece_le_adjoin {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ gradedPiece B y m) :
    s ∈ Algebra.adjoin B (Set.range y) := by
  obtain ⟨G, -, rfl⟩ := mem_graded_piece_iff_homogeneous.mp hs
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, rfl⟩

theorem div_pow_mem_ideal_chart {y : ι → K} {m : ℕ} (I : Ideal B) {s : K} (hs : s ∈ I • gradedPiece B y m) (c : ι) :
    s / y c ^ m ∈ I • (chart2 B y c).toSubmodule := by
  refine Submodule.smul_induction_on hs (fun r hr t ht => ?_) (fun a b ha hb => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (div_coord_pow_mem_chart_of_mem_graded_piece ht c)
  · rw [add_div]
    exact add_mem ha hb

theorem mul_mem_ideal_smul_subalgebra (A : Subalgebra B K) (I : Ideal B) {t x : K} (ht : t ∈ A)
    (hx : x ∈ I • A.toSubmodule) : t * x ∈ I • A.toSubmodule := by
  have hxA : x ∈ A := Submodule.smul_le_right hx
  exact (mem_ideal_smul_iff_mem_map A I (⟨t, ht⟩ * ⟨x, hxA⟩)).mpr
    (Ideal.mul_mem_left _ _ ((mem_ideal_smul_iff_mem_map A I ⟨x, hxA⟩).mp hx))

theorem alg_hom_mem_mapped_ideal {A L : Type*} [CommRing A] [CommRing L] [Algebra B A] [Algebra B L]
    (φ : A →ₐ[B] L) (I : Ideal B) {x : A} (hx : x ∈ I.map (algebraMap B A)) :
    φ x ∈ I.map (algebraMap B L) := by
  have := Ideal.mem_map_of_mem (φ : A →+* L) hx
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this

theorem eq_zero_of_mem_map_of_vanish {A : Type*} [CommRing A] [Algebra B A] {I : Ideal B}
    (hI : ∀ r ∈ I, algebraMap B A r = 0) {z : A} (hz : z ∈ I.map (algebraMap B A)) : z = 0 := by
  have hle : I.map (algebraMap B A) ≤ ⊥ := Ideal.map_le_iff_le_comap.mpr fun r hr => by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hI r hr
  exact Ideal.mem_bot.mp (hle hz)

theorem chart_idempotents_vanish_of_point [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B)
    [𝔪.IsMaximal] {m : ℕ} (hs : ∀ n, ChartGluingSurjectiveMod B y (𝔪 ^ n) m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : chart2 B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, coord_div_coord_mem_chart y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    (e : ι → K) (he : ∀ c, e c ∈ chart2 B y c) (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (chart2 B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (chart2 B y c ⊔ chart2 B y c').toSubmodule) (he₀ : ψ ⟨e c₀, he c₀⟩ = 0) (c : ι) :
    e c ∈ 𝔪 • (chart2 B y c).toSubmodule := by
  classical
  let generatedAlgebra := Algebra.adjoin B (Set.range y)
  have : Nontrivial B := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  have : Algebra.FiniteType B generatedAlgebra :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing generatedAlgebra := Algebra.FiniteType.isNoetherianRing B generatedAlgebra
  let G : Submodule B generatedAlgebra := (gradedPiece B y m).comap generatedAlgebra.val.toLinearMap
  have hMapGEq : G.map generatedAlgebra.val.toLinearMap = gradedPiece B y m :=
    le_antisymm (Submodule.map_comap_le _ _) fun t ht => ⟨⟨t, graded_piece_le_adjoin ht⟩, ht, rfl⟩
  have hGFG : G.FG := Submodule.fg_of_fg_map_injective generatedAlgebra.val.toLinearMap Subtype.val_injective
    (hMapGEq ▸ graded_piece_fg y m)
  obtain ⟨ν, Q, hQLower, hQCondition, hQAvoidance⟩ := ArithmeticCore.HeightUnderFieldExtension.exists_ideal_avoiding_submodule s G hGFG
  have : Module.Finite B (generatedAlgebra ⧸ Q) := ArithmeticCore.HeightUnderFieldExtension.finite_quotient_of_ker_pow_le s hQLower
  let φ : G →ₗ[B] generatedAlgebra ⧸ Q := (Ideal.Quotient.mkₐ B Q).toLinearMap ∘ₗ G.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hQAvoidance _ x.2 (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨n₀, hn₀⟩ := ArithmeticCore.HeightUnderFieldExtension.artinRees_injective_preimage φ hφ 𝔪
  obtain ⟨n, hn⟩ : ∃ n, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : n ≠ 0 := by omega
  obtain ⟨e', hEPrimeLeOne, hEPrimeIdempotent, hEPrimeCompatible, hEPrimeLeSPowFour⟩ := lift_compatible_chart_idempotents 𝔪 n e he hi hc
  obtain ⟨b, hb, hbt⟩ := hs n (fun c' => e' c' * (y c / y c') ^ m)
    (fun c' => Subalgebra.mul_mem _ (hEPrimeLeOne c') (Subalgebra.pow_mem _ (coord_div_coord_mem_chart y c c') m))
    (fun c₁ c₂ => by
      have h1 := hy c₁
      have h2 := hy c₂
      have hk : (y c₂ / y c₁) ^ m * (y c / y c₂) ^ m = (y c / y c₁) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
      have heq : e' c₁ * (y c / y c₁) ^ m - (y c₂ / y c₁) ^ m * (e' c₂ * (y c / y c₂) ^ m) =
          (y c / y c₁) ^ m * (e' c₁ - e' c₂) := by
        linear_combination (-e' c₂) * hk
      rw [heq]
      exact mul_mem_ideal_smul_subalgebra _ _
        ((le_sup_left : chart2 B y c₁ ≤ _) (Subalgebra.pow_mem _ (coord_div_coord_mem_chart y c c₁) m)) (hEPrimeLeSPowFour c₁ c₂))
  let gammaLower : Ideal generatedAlgebra := Q ⊔ (𝔪 ^ n).map (algebraMap B generatedAlgebra)
  have hQuotCompZero : ∀ a ∈ gammaLower, ((Ideal.Quotient.mkₐ B 𝔪).comp s) a = 0 := by
    intro a ha
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    have hsx : s x ∈ 𝔪 := by
      have := alg_hom_mem_mapped_ideal s (𝔪 ^ n) hx
      rw [Algebra.algebraMap_self, Ideal.map_id] at this
      exact Ideal.pow_le_self hn1 this
    rw [AlgHom.comp_apply, map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (by rw [RingHom.mem_ker.mp (hQCondition hq)]; exact Ideal.zero_mem _) hsx
  let σ : generatedAlgebra ⧸ gammaLower →ₐ[B] B ⧸ 𝔪 := Ideal.Quotient.liftₐ gammaLower ((Ideal.Quotient.mkₐ B 𝔪).comp s) hQuotCompZero
  have hσ : ∀ a, σ (Ideal.Quotient.mk gammaLower a) = Ideal.Quotient.mk 𝔪 (s a) := fun a => rfl
  have hnil : ∀ z, σ z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem] at hz
    have ha : a ∈ RingHom.ker s ⊔ 𝔪.map (algebraMap B generatedAlgebra) := by
      have : a = (a - algebraMap B generatedAlgebra (s a)) + algebraMap B generatedAlgebra (s a) := by ring
      rw [this]
      refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hz)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine ⟨ν + n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine (sup_le_sup hQLower (Ideal.map_pow _ _ _).ge) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ha _))
  have hMappedPowerZero : ∀ z ∈ (𝔪 ^ n).map (algebraMap B (generatedAlgebra ⧸ gammaLower)), z = 0 := fun z hz =>
    eq_zero_of_mem_map_of_vanish (fun r hr => by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)) hz
  let y₀ : generatedAlgebra := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  have hyUnit : IsUnit (generatedAlgebra.val y₀) := (hy c₀).isUnit
  have hResidueNeZero : Ideal.Quotient.mk 𝔪 (s y₀) ≠ 0 := fun h => h₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hQuotientUnit : IsUnit (Ideal.Quotient.mkₐ B gammaLower y₀) := by
    obtain ⟨v, hInvEq⟩ := Ideal.Quotient.exists_inv hResidueNeZero
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : IsNilpotent (1 - Ideal.Quotient.mk gammaLower y₀ * algebraMap B (generatedAlgebra ⧸ gammaLower) w) := by
      refine hnil _ ?_
      rw [map_sub, map_one, map_mul, hσ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hInvEq, sub_self]
    have h2 : IsUnit (Ideal.Quotient.mk gammaLower y₀ * algebraMap B (generatedAlgebra ⧸ gammaLower) w) := by
      have := h1.isUnit_sub_one.neg
      rwa [neg_sub, sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  let S := Localization.Away y₀
  let liftToField : S →ₐ[B] K := IsLocalization.Away.liftAlgHom y₀ hyUnit
  have hLiftAlgebraMap : ∀ a : generatedAlgebra, liftToField (algebraMap generatedAlgebra S a) = a := fun a => IsLocalization.Away.lift_eq y₀ hyUnit a
  have hfK : Function.Injective liftToField := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers y₀) (liftToField : S →+* K)).mpr
      fun a a' => ⟨fun h => by rw [h], fun h => ?_⟩
    change liftToField (algebraMap generatedAlgebra S a) = liftToField (algebraMap generatedAlgebra S a') at h
    rw [hLiftAlgebraMap, hLiftAlgebraMap] at h
    rw [Subtype.ext h]
  have hLiftInvSelf : liftToField (IsLocalization.Away.invSelf y₀) = (y c₀)⁻¹ := by
    have := congrArg liftToField (IsLocalization.Away.mul_invSelf (S := S) y₀)
    rw [map_mul, map_one, hLiftAlgebraMap] at this
    exact eq_inv_of_mul_eq_one_right this
  have hle : chart2 B y c₀ ≤ liftToField.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap generatedAlgebra S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀, ?_⟩
    change liftToField (algebraMap generatedAlgebra S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀) =
      y a / y c₀
    rw [map_mul, hLiftAlgebraMap, hLiftInvSelf, div_eq_mul_inv])
  let liftToQuotient : S →ₐ[B] generatedAlgebra ⧸ gammaLower := IsLocalization.Away.liftAlgHom y₀ hQuotientUnit
  have hRestrictAlgebraMap : ∀ a : generatedAlgebra, liftToQuotient (algebraMap generatedAlgebra S a) = Ideal.Quotient.mk gammaLower a := fun a =>
    IsLocalization.Away.lift_eq y₀ hQuotientUnit a
  let ρ : chart2 B y c₀ →ₐ[B] generatedAlgebra ⧸ gammaLower :=
    liftToQuotient.comp ((AlgEquiv.ofInjective liftToField hfK).symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hρ : ∀ (t : chart2 B y c₀) (a : generatedAlgebra) (k : ℕ), (t : K) * y c₀ ^ k = a →
      ρ t * Ideal.Quotient.mk gammaLower y₀ ^ k = Ideal.Quotient.mk gammaLower a := by
    intro t a k h
    have hfz : liftToField ((AlgEquiv.ofInjective liftToField hfK).symm (Subalgebra.inclusion hle t)) = t := by
      have := congrArg Subtype.val
        ((AlgEquiv.ofInjective liftToField hfK).apply_symm_apply (Subalgebra.inclusion hle t))
      rwa [AlgEquiv.ofInjective_apply] at this
    have h2 : (AlgEquiv.ofInjective liftToField hfK).symm (Subalgebra.inclusion hle t) * algebraMap generatedAlgebra S y₀ ^ k =
        algebraMap generatedAlgebra S a := hfK (by rw [map_mul, map_pow, hLiftAlgebraMap, hLiftAlgebraMap, hfz]; exact h)
    have h3 := congrArg liftToQuotient h2
    rw [map_mul, map_pow, hRestrictAlgebraMap, hRestrictAlgebraMap] at h3
    exact h3
  have hP2 : ∀ t : chart2 B y c₀, σ (ρ t) = ψ t := by
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := hρ ⟨y a / y c₀, coord_div_coord_mem_chart y a c₀⟩ ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ 1
        (by rw [pow_one]; exact div_mul_cancel₀ _ (hy c₀))
      have h2 := congrArg σ h1
      rw [map_mul, map_pow, pow_one, hσ, hσ] at h2
      exact mul_right_cancel₀ hResidueNeZero (h2.trans (hψ a).symm)
    | algebraMap r =>
      show σ (ρ (algebraMap B _ r)) = ψ (algebraMap B _ r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add x x' hx hx' ihx ihy2 =>
      show σ (ρ (⟨x, hx⟩ + ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ + ⟨x', hx'⟩)
      rw [map_add, map_add, map_add, ihx, ihy2]
    | mul x x' hx hx' ihx ihy2 =>
      show σ (ρ (⟨x, hx⟩ * ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ * ⟨x', hx'⟩)
      rw [map_mul, map_mul, map_mul, ihx, ihy2]
  let E : chart2 B y c₀ := ⟨e' c₀, hEPrimeLeOne c₀⟩
  have hE : ρ E = 0 := by
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ (hnil _ ?_)
    · rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact hMappedPowerZero _ (alg_hom_mem_mapped_ideal ρ _ ((mem_ideal_smul_iff_mem_map _ _ (E * E - E)).mp (hEPrimeCompatible c₀)))
    · have h1 : ψ E = ψ ⟨e c₀, he c₀⟩ + ψ (E - ⟨e c₀, he c₀⟩) := by
        rw [← map_add]
        congr 1
        abel
      rw [hP2, h1, he₀, zero_add]
      exact eq_zero_of_mem_map_of_vanish (fun r hr => by
          rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hr)
        (alg_hom_mem_mapped_ideal ψ 𝔪 ((mem_ideal_smul_iff_mem_map _ _ (E - ⟨e c₀, he c₀⟩)).mp (hEPrimeIdempotent c₀)))
  have hbLevel : b ∈ generatedAlgebra := graded_piece_le_adjoin hb
  let T : chart2 B y c₀ := ⟨b / y c₀ ^ m, div_coord_pow_mem_chart_of_mem_graded_piece hb c₀⟩
  let scaledRatioPow : chart2 B y c₀ := E * ⟨(y c / y c₀) ^ m, Subalgebra.pow_mem _ (coord_div_coord_mem_chart y c c₀) m⟩
  have hT : ρ T = 0 := by
    have h1 : T - scaledRatioPow ∈ (𝔪 ^ n).map (algebraMap B (chart2 B y c₀)) :=
      (mem_ideal_smul_iff_mem_map _ _ (T - scaledRatioPow)).mp (hbt c₀)
    have h2 := hMappedPowerZero _ (alg_hom_mem_mapped_ideal ρ _ h1)
    rwa [map_sub, map_mul, hE, zero_mul, sub_zero] at h2
  have hbL : Ideal.Quotient.mk gammaLower ⟨b, hbLevel⟩ = 0 := by
    rw [← hρ T ⟨b, hbLevel⟩ m (div_mul_cancel₀ _ (pow_ne_zero _ (hy c₀))), hT, zero_mul]
  have hbIdeal : (⟨b, hbLevel⟩ : generatedAlgebra) ∈ gammaLower := Ideal.Quotient.eq_zero_iff_mem.mp hbL
  have hbG : (⟨b, hbLevel⟩ : generatedAlgebra) ∈ G := hb
  have hImageMemPowerSmul : φ ⟨⟨b, hbLevel⟩, hbG⟩ ∈ 𝔪 ^ n₀ • (⊤ : Submodule B (generatedAlgebra ⧸ Q)) := by
    obtain ⟨q, hq, x, hx, hDecomposition⟩ := Submodule.mem_sup.mp hbIdeal
    have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule B generatedAlgebra) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h1 : φ ⟨⟨b, hbLevel⟩, hbG⟩ = (Ideal.Quotient.mkₐ B Q).toLinearMap x := by
      change Ideal.Quotient.mk Q (⟨b, hbLevel⟩ : generatedAlgebra) = Ideal.Quotient.mk Q x
      rw [← hDecomposition, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
    rw [h1]
    have h2 := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B Q).toLinearMap) hx'
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top h2
  have hBMemIdealSmul : b ∈ 𝔪 • gradedPiece B y m := by
    have h1 := Submodule.mem_map_of_mem (f := generatedAlgebra.val.toLinearMap ∘ₗ G.subtype) (hn₀ _ hImageMemPowerSmul)
    rw [Submodule.map_smul''] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htc : e' c * (y c / y c) ^ m = e' c := by rw [div_self (hy c), one_pow, mul_one]
  have hbc : b / y c ^ m - e' c ∈ 𝔪 • (chart2 B y c).toSubmodule := by
    have h1 := hbt c
    simp only [htc] at h1
    exact Submodule.smul_mono (Ideal.pow_le_self hn1) le_rfl h1
  have heq : e c = b / y c ^ m - (b / y c ^ m - e' c) - (e' c - e c) := by ring
  rw [heq]
  exact sub_mem (sub_mem (div_pow_mem_ideal_chart 𝔪 hBMemIdealSmul c) hbc) (hEPrimeIdempotent c)

end ArithmeticCore.VarietyChartAndMorphismExistence
