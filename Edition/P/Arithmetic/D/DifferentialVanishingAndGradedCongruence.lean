/- Reading edition
Uses smooth chart idempotents and graded gluing to show that differential vanishing modulo
a maximal ideal forces a graded element to be congruent to a scalar multiple of a
coordinate power.
-/

module
public import P.Arithmetic.L.LiftingAndVanishingOfChartIdempotents
public import P.Arithmetic.L.LocalDomainsForEtaleAndSmoothAlgebras
public import P.Arithmetic.I.IdempotentAnnihilatorsInNoetherianRings
public import P.Arithmetic.K.KaehlerFlatFunctionsAtRationalPoints

@[expose] public section

noncomputable section

namespace ArithmeticCore.VarietyChartAndMorphismExistence

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem exists_chart_residue_map {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B) [𝔪.IsMaximal]
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) : ∃ ψ : chart2 B y c₀ →ₐ[B] B ⧸ 𝔪,
      ∀ a, ψ ⟨y a / y c₀, coord_div_coord_mem_chart y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
        Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩) := by
  classical
  let := Ideal.Quotient.field 𝔪
  let u : Algebra.adjoin B (Set.range y) := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  let adjoinGen : ι → Algebra.adjoin B (Set.range y) := fun a => ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  have hθ : ∀ x : Submonoid.powers u, IsUnit ((Algebra.adjoin B (Set.range y)).val (x : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c₀]
  have hχ : ∀ x : Submonoid.powers u, IsUnit (((Ideal.Quotient.mkₐ B 𝔪).comp s) (x : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    refine IsUnit.pow _ (isUnit_iff_ne_zero.mpr ?_)
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  let θ : Localization.Away u →ₐ[B] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →ₐ[B] B ⧸ 𝔪 := IsLocalization.liftAlgHom hχ
  have hThetaMk : ∀ (a : Algebra.adjoin B (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin B (Set.range y)) : K) := by
    intro a v
    have hVCastNeZero : ((v : Algebra.adjoin B (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff hVCastNeZero]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin B (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) x
    rw [hThetaMk, div_eq_zero_iff] at hx
    rcases hx with hx | hx
    · have : a = 0 := Subtype.ext hx
      simp [this]
    · exact absurd hx (hθ v).ne_zero
  have hThetaGenRatio : ∀ a, θ (IsLocalization.mk' (Localization.Away u) (adjoinGen a) u₁) = y a / y c₀ := fun a => by
    rw [hThetaMk]
  have hle : chart2 B y c₀ ≤ θ.range := by
    rw [chart2, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨_, hThetaGenRatio a⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)), fun a => ?_⟩
  have he : e.symm (Subalgebra.inclusion hle ⟨y a / y c₀, coord_div_coord_mem_chart y a c₀⟩) =
      IsLocalization.mk' (Localization.Away u) (adjoinGen a) u₁ := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp only [Subalgebra.coe_inclusion, AlgEquiv.ofInjective_apply, e]
    rw [hThetaGenRatio]
  show χ (e.symm (Subalgebra.inclusion hle ⟨y a / y c₀, coord_div_coord_mem_chart y a c₀⟩)) * _ = _
  rw [he]
  have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
    (g := (((Ideal.Quotient.mkₐ B 𝔪).comp s : _ →ₐ[B] B ⧸ 𝔪) : _ →+* B ⧸ 𝔪)) hχ (adjoinGen a)
    (χ (IsLocalization.mk' (Localization.Away u) (adjoinGen a) u₁)) u₁).1 rfl
  simpa [mul_comm] using this.symm

theorem exists_fiber_annihilator_idempotent {A : Type*} [CommRing A] [Algebra B A] [IsNoetherianRing B]
    [Algebra.FiniteType B A] [Algebra.Smooth B A] (𝔪 : Ideal B) [𝔪.IsMaximal] (f : A) :
    ∃ e : A, e * e - e ∈ 𝔪.map (algebraMap B A) ∧
      (∀ a, a * f ∈ 𝔪.map (algebraMap B A) ↔ a * e - a ∈ 𝔪.map (algebraMap B A)) ∧
      ∀ ψ : A →ₐ[B] B ⧸ 𝔪, (∀ n : ℕ, f ∈ RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B A)) → ψ e = 1 := by
  let := Ideal.Quotient.field 𝔪
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing B A
  have : Algebra.Smooth (B ⧸ 𝔪) (A ⧸ 𝔪.map (algebraMap B A)) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪).symm
  obtain ⟨ē, hResidueSpec, hSmulIff⟩ := ArithmeticCore.HeightUnderFieldExtension.exists_idempotent_annihilator
    (fun q _ => ArithmeticCore.HeightUnderFieldExtension.isDomain_localization_of_smooth (k := B ⧸ 𝔪) q)
    (Ideal.Quotient.mk (𝔪.map (algebraMap B A)) f)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective ē
  refine ⟨e, ?_, fun a => ?_, fun ψ hψ => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hResidueSpec.eq, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul,
      sub_eq_zero]
    exact hSmulIff _
  · have hVanish33 : ∀ a ∈ 𝔪.map (algebraMap B A), ψ a = 0 := by
      intro a ha
      have hle : 𝔪.map (algebraMap B A) ≤ RingHom.ker ψ := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact hle ha
    let ψ' : A ⧸ 𝔪.map (algebraMap B A) →+* B ⧸ 𝔪 := Ideal.Quotient.lift _ ψ.toRingHom hVanish33
    have hf : ∀ ν : ℕ, Ideal.Quotient.mk (𝔪.map (algebraMap B A)) f ∈ RingHom.ker ψ' ^ ν := by
      intro ν
      have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (𝔪.map (algebraMap B A))) (hψ ν)
      rw [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_pow] at h1
      refine Ideal.pow_right_mono ?_ ν h1
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simpa [ψ', RingHom.mem_ker] using hx
    have : (RingHom.ker ψ').IsPrime := RingHom.ker_isPrime ψ'
    have := ArithmeticCore.HeightUnderFieldExtension.one_sub_idempotent_mem_of_mem_all_pow (RingHom.ker ψ') hResidueSpec hSmulIff hf
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this.symm

theorem annihilator_idempotent_on_overlap {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B) {m : ℕ} {b : K} {c c' : ι}
    {e e' : K} (hOneLeE4 : e' ∈ chart2 B y c')
    (hSmulIff : ∀ a ∈ chart2 B y c, a * (b / y c ^ m) ∈ 𝔪 • (chart2 B y c).toSubmodule ↔
      a * e - a ∈ 𝔪 • (chart2 B y c).toSubmodule)
    (hz : e' * (b / y c' ^ m) ∈ 𝔪 • (chart2 B y c').toSubmodule) :
    e' * e - e' ∈ 𝔪 • (chart2 B y c ⊔ chart2 B y c').toSubmodule := by
  obtain ⟨t, ht⟩ : ∃ t, t = y c' / y c := ⟨_, rfl⟩
  have htc : t ∈ chart2 B y c := ht ▸ coord_div_coord_mem_chart y c' c
  have hl : chart2 B y c ≤ chart2 B y c ⊔ chart2 B y c' := le_sup_left
  have hr : chart2 B y c' ≤ chart2 B y c ⊔ chart2 B y c' := le_sup_right
  have h1 : e' * (b / y c ^ m) ∈ 𝔪 • (chart2 B y c ⊔ chart2 B y c').toSubmodule := by
    have : e' * (b / y c ^ m) = t ^ m * (e' * (b / y c' ^ m)) := by
      rw [ht, div_pow]
      field_simp [hy c, hy c']
    rw [this]
    exact mul_mem_ideal_smul_subalgebra _ 𝔪 (hl (pow_mem htc m)) (Submodule.smul_mono le_rfl hr hz)
  obtain ⟨N, hN⟩ := exists_ratio_pow_mul_mem_chart hy (hr hOneLeE4)
  rw [← ht] at hN
  have h2 := mul_mem_ideal_smul_subalgebra _ 𝔪 (hl (pow_mem htc N)) h1
  obtain ⟨N', hN'⟩ := exists_ratio_pow_mul_mem_ideal_chart hy 𝔪 h2
  rw [← ht] at hN'
  have h3 := (hSmulIff _ (mul_mem (pow_mem htc N') hN)).1 (by
    rwa [show t ^ N' * (t ^ N * e') * (b / y c ^ m) = t ^ N' * (t ^ N * (e' * (b / y c ^ m))) by ring])
  have h4 : (y c / y c') ^ (N' + N) ∈ chart2 B y c ⊔ chart2 B y c' :=
    hr (pow_mem (coord_div_coord_mem_chart y c c') _)
  have h5 := mul_mem_ideal_smul_subalgebra _ 𝔪 h4 (Submodule.smul_mono le_rfl hl h3)
  have hinv : (y c / y c') ^ (N' + N) * t ^ (N' + N) = 1 := by
    rw [ht, ← mul_pow, div_mul_div_cancel₀ (hy c'), div_self (hy c), one_pow]
  convert h5 using 1
  linear_combination (-(e' * e - e')) * hinv

theorem mem_ideal_piece_of_infinite_vanishing [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hInput34 : ∀ c, Algebra.Smooth B (chart2 B y c)) (𝔪 : Ideal B) [𝔪.IsMaximal] {m : ℕ}
    (hs : ∀ n, ChartGluingSurjectiveMod B y (𝔪 ^ n) m) (hi : ChartRestrictionInjectiveMod B y 𝔪 m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : chart2 B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, coord_div_coord_mem_chart y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    {b : K} (hb : b ∈ gradedPiece B y m)
    (h : ∀ n : ℕ, (⟨b / y c₀ ^ m, div_coord_pow_mem_chart_of_mem_graded_piece hb c₀⟩ : chart2 B y c₀) ∈ RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B _)) :
    b ∈ 𝔪 • gradedPiece B y m := by
  classical
  have hG : ∀ c, ∃ e : chart2 B y c, e * e - e ∈ 𝔪.map (algebraMap B (chart2 B y c)) ∧
      (∀ a, a * ⟨b / y c ^ m, div_coord_pow_mem_chart_of_mem_graded_piece hb c⟩ ∈ 𝔪.map (algebraMap B (chart2 B y c)) ↔
        a * e - a ∈ 𝔪.map (algebraMap B (chart2 B y c))) ∧
      ∀ ψ : chart2 B y c →ₐ[B] B ⧸ 𝔪, (∀ n : ℕ, (⟨b / y c ^ m, div_coord_pow_mem_chart_of_mem_graded_piece hb c⟩ : chart2 B y c) ∈
        RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B (chart2 B y c))) → ψ e = 1 := fun c => by
    have := hInput34 c
    exact exists_fiber_annihilator_idempotent 𝔪 _
  choose e he1 hMemIff16 hSmallE using hG
  have hChartMemIff : ∀ c, ∀ a ∈ chart2 B y c, a * (b / y c ^ m) ∈ 𝔪 • (chart2 B y c).toSubmodule ↔
      a * e c - a ∈ 𝔪 • (chart2 B y c).toSubmodule := by
    intro c a ha
    have := hMemIff16 c ⟨a, ha⟩
    rw [← mem_ideal_smul_iff_mem_map, ← mem_ideal_smul_iff_mem_map] at this
    simpa using this
  have hIdempotentMod : ∀ c, (e c : K) * e c - e c ∈ 𝔪 • (chart2 B y c).toSubmodule := fun c => by
    simpa using (mem_ideal_smul_iff_mem_map _ 𝔪 _).2 (he1 c)
  have hPairProductMod : ∀ c c', (e c' : K) * e c - e c' ∈ 𝔪 • (chart2 B y c ⊔ chart2 B y c').toSubmodule :=
    fun c c' => annihilator_idempotent_on_overlap hy 𝔪 (e c').2 (hChartMemIff c) ((hChartMemIff c' _ (e c').2).2 (hIdempotentMod c'))
  have hE := chart_idempotents_vanish_of_point hy 𝔪 hs s c₀ ψ h₀ hψ (fun c => 1 - (e c : K))
    (fun c => sub_mem (one_mem _) (e c).2)
    (fun c => by
      convert hIdempotentMod c using 1
      ring)
    (fun c c' => by
      have h1 := hPairProductMod c c'
      have h2 := hPairProductMod c' c
      rw [sup_comm] at h2
      convert sub_mem h2 h1 using 1
      ring)
    (by
      have : (⟨1 - (e c₀ : K), sub_mem (one_mem _) (e c₀).2⟩ : chart2 B y c₀) = 1 - e c₀ := rfl
      rw [this, map_sub, map_one, hSmallE c₀ ψ h, sub_self])
  refine hi b hb fun c => ?_
  have := (hChartMemIff c 1 (one_mem _)).2 (by
    convert neg_mem (hE c) using 1
    ring)
  simpa using this

theorem differential_map_eq_zero_of_mem_smul {A : Type*} [CommRing A] [Algebra B A] (𝔪 : Ideal B) {ω : Ω[A⁄B]}
    (hω : ω ∈ 𝔪 • (⊤ : Submodule B Ω[A⁄B])) :
    KaehlerDifferential.map B (B ⧸ 𝔪) A (A ⧸ 𝔪.map (algebraMap B A)) ω = 0 := by
  refine Submodule.smul_induction_on hω (fun x hx ω _ => ?_) (fun ω₁ ω₂ h₁ h₂ => by
    rw [map_add, h₁, h₂, add_zero])
  rw [← algebraMap_smul A x ω, map_smul,
    ← algebraMap_smul (A ⧸ 𝔪.map (algebraMap B A)) (algebraMap B A x),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx), zero_smul]

theorem congr_coord_pow_of_differential_zero [Algebra ℚ B] [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hInput34 : ∀ c, Algebra.Smooth B (chart2 B y c)) (𝔪 : Ideal B) [𝔪.IsMaximal] {m : ℕ}
    (hs : ∀ n, ChartGluingSurjectiveMod B y (𝔪 ^ n) m) (hi : ChartRestrictionInjectiveMod B y 𝔪 m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) {b : K} (hb : b ∈ gradedPiece B y m)
    (h : KaehlerDifferential.D B (chart2 B y c₀) ⟨b / y c₀ ^ m, div_coord_pow_mem_chart_of_mem_graded_piece hb c₀⟩ ∈
      𝔪 • (⊤ : Submodule B Ω[chart2 B y c₀⁄B])) :
    ∃ r : B, b - r • y c₀ ^ m ∈ 𝔪 • gradedPiece B y m := by
  classical
  let := Ideal.Quotient.field 𝔪
  have : CharZero (B ⧸ 𝔪) := algebraRat.charZero _
  obtain ⟨ψ, hψ⟩ := exists_chart_residue_map hy 𝔪 s c₀ h₀
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ ⟨b / y c₀ ^ m, div_coord_pow_mem_chart_of_mem_graded_piece hb c₀⟩)
  refine ⟨r, ?_⟩
  have hb' : b - r • y c₀ ^ m ∈ gradedPiece B y m := sub_mem hb (Submodule.smul_mem _ r (coord_pow_mem_graded_piece y c₀ m))
  refine mem_ideal_piece_of_infinite_vanishing hy hInput34 𝔪 hs hi s c₀ ψ h₀ hψ hb' fun n => ?_
  have : Algebra.Smooth B (chart2 B y c₀) := hInput34 c₀
  have : Algebra.Smooth (B ⧸ 𝔪) (chart2 B y c₀ ⧸ 𝔪.map (algebraMap B (chart2 B y c₀))) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (chart2 B y c₀) 𝔪).symm
  have hVanish33 : ∀ a ∈ 𝔪.map (algebraMap B (chart2 B y c₀)), ψ a = 0 := by
    intro a ha
    have hle : 𝔪.map (algebraMap B (chart2 B y c₀)) ≤ RingHom.ker ψ := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact hle ha
  let ψ' : chart2 B y c₀ ⧸ 𝔪.map (algebraMap B (chart2 B y c₀)) →ₐ[B ⧸ 𝔪] B ⧸ 𝔪 :=
    AlgHom.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (Ideal.Quotient.liftₐ (𝔪.map (algebraMap B (chart2 B y c₀))) ψ hVanish33)
  have hψ' : ∀ a, ψ' (Ideal.Quotient.mk _ a) = ψ a := fun a => rfl
  have hD : KaehlerDifferential.D (B ⧸ 𝔪) (chart2 B y c₀ ⧸ 𝔪.map (algebraMap B (chart2 B y c₀)))
      (Ideal.Quotient.mk _ ⟨b / y c₀ ^ m, div_coord_pow_mem_chart_of_mem_graded_piece hb c₀⟩) = 0 := by
    rw [← differential_map_eq_zero_of_mem_smul 𝔪 h, KaehlerDifferential.map_D]
    rfl
  have hE := ArithmeticCore.HeightUnderFieldExtension.sub_value_mem_ker_pow_of_D_eq_zero ψ' hD n
  rw [hψ', ← hr, Ideal.Quotient.algebraMap_quotient_map_quotient, ← map_sub] at hE
  have hle : RingHom.ker ψ' ^ n ≤ (RingHom.ker ψ ^ n).map (Ideal.Quotient.mk (𝔪.map (algebraMap B (chart2 B y c₀)))) := by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono (fun q hq => ?_) n
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.mem_map_of_mem _ (by rwa [RingHom.mem_ker, ← hψ'])
  have hmem := hle hE
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hmem
  convert hmem using 1
  apply Subtype.ext
  have hc : y c₀ ^ m ≠ 0 := pow_ne_zero _ (hy c₀)
  simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, Algebra.smul_def]
  field_simp

end ArithmeticCore.VarietyChartAndMorphismExistence
