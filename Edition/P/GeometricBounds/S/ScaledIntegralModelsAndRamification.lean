/- Reading edition
Combines weighted integrality, ramified extensions, and lifting of residue powers to
obtain scaled integral filtration models whose reductions avoid the power condition.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open HahnSeries (single)

private theorem map_map7 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : SaturatedFiltration R g)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := by
  rfl

private theorem equivariant_basis_changes_trans4 (hL : ScaledAutoGroupoidProperties) {R : Type} [CommRing R] {g : ℕ} {C C' C'' : SaturatedFiltration R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h₁ : C.EquivariantBasisChanges C' μ Φ) (h₂ : C'.EquivariantBasisChanges C'' ν Ψ) : C.EquivariantBasisChanges C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hL R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  rw [← h₂.2, ← h₁.2, Subalgebra.map_map]
  rfl

private theorem exists_equivariant_basis_changes_map (hS : FiltrationProperties) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C C' : SaturatedFiltration R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (ρ : R →+* R') (hC : C.IsStandard) (hC' : C'.IsStandard) (h : C.EquivariantBasisChanges C' μ Φ) :
    ∃ Φ', (C.map ρ).EquivariantBasisChanges (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', hPhiAux, hcomm⟩ := (((hS.base2 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.hReduce R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h hPhiAux hcomm⟩

private theorem basis_change_family_map (hS : FiltrationProperties) (hSL : NormalizedBasisChangeProperties) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g : ℕ} (hg : 0 < g) (hUpper : IsUnit (small g : K)) {C : SaturatedFiltration K g} {C' : ι → SaturatedFiltration K g} (hC : C.IsStandard)
    (h : C.IsCompleteSectionFamily C') : (C.map ρ).IsCompleteSectionFamily (fun a => (C' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hSolution⟩ := h.1 a
    have hWitness : (C' a).IsStandard := hSolution.1.2.1
    have hm := (hS.hReduce K g (C' a) hWitness).2.2.2.2.2.1 K' ρ
    refine ⟨ρ ∘ b, ((hSL K g C hg hUpper hC).1 _ _ _ hSolution.1).2.2 K' ρ, hm.2.2.1 hSolution.2.1, ?_⟩
    rw [hm.2.1]
    exact hSolution.2.2.map ρ
  · rw [map_map7] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, map_map7]⟩

private theorem exists_nonzero_smul_f_supported_in_range (hS : FiltrationProperties) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (hUpper : IsUnit (small g : O)) {E : SaturatedFiltration K g} (hE : E.IsStandard)
    {z : ℕ → K⸨X⸩} (hz : IsNormalizedGenerators g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowCoeffsIn ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), SupportedIn ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have hSmallUnitRange : IsUnit (small g : (algebraMap O K).range) := by
    simpa using hUpper.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg hSmallUnitRange hE).1 z hz hzw
  by_cases hGapLe : h ∈ E.order_nonpos_and_gap_encard_eq
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h hGapLe, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have hNonneg6 : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), hNonneg6, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (smul_mem_laurent_subalgebra _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.order_nonpos_and_gap_encard_eq := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.coeffSingle h hGapLe m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl

private theorem exists_standard_model_admissible_reduction (hS : FiltrationProperties) (hAuxInput2 : ImportedModel) (hDom : SemistableReduction) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (hUpper : IsUnit (small g : O)) {C : SaturatedFiltration K g} {C' : ι → SaturatedFiltration K g} (hC : C.IsStandard) (hsAux7 : C.IsCompleteSectionFamily C')
    {E : SaturatedFiltration K g} (hE : E.IsStandard) {ν : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : C.EquivariantBasisChanges E ν Φ) {z : ℕ → K⸨X⸩}
    (hz : IsNormalizedGenerators g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowCoeffsIn ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j)) :
    ∃ (a : ι) (D : SaturatedFiltration O g), D.IsStandard ∧ (C' a).IsWeightedScaling ν (D.map (algebraMap O K)) ∧ (D.map (residue O)).IsAdmissibleZeta := by
  have hSmallUnitRange : IsUnit (small g : (algebraMap O K).range) := by
    simpa using hUpper.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg hSmallUnitRange hE).1 z hz hzw
  obtain ⟨D₀, hDAux, hMulEq, -⟩ := hAuxInput2 O K g E hg hE
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => exists_nonzero_smul_f_supported_in_range hS hg hUpper hE hz hzw h hh)
  obtain ⟨a, D', -, hD', hs, -, hex⟩ :=
    hDom O K ι g C C' D₀ ν Φ hg hUpper hC hsAux7 hDAux ⟨hΦ.1, hΦ.2.trans hMulEq.symm⟩
  exact ⟨a, D', hD', hs, hex⟩

private theorem weighted_scaling_unique {R : Type} [CommRing R] {g : ℕ} {C C' C'' : SaturatedFiltration R g} {μ : Rˣ}
    (h' : C.IsWeightedScaling μ C') (h'' : C.IsWeightedScaling μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [SaturatedFiltration.c, add_sub_cancel_right] at a b
  rw [a, b]

private theorem basis_change_of_scale_constraints (hS : FiltrationProperties) {R : Type} [CommRing R] {g : ℕ} {C C' : SaturatedFiltration R g} {μ : Rˣ}
    (hC : C.IsStandard) (h : C.IsWeightedScaling μ C') : ∃ Φ, C.EquivariantBasisChanges C' μ Φ := by
  obtain ⟨C'', Φ, -, hs, hi, -⟩ := (hS.hReduce R g C hC).2.2.2.2.1 μ
  exact ⟨Φ, weighted_scaling_unique hs h ▸ hi⟩

private theorem exists_equivariant_standard_model (hS : FiltrationProperties) (hAuxInput2 : ImportedModel) (hDom : SemistableReduction) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (hUpper : IsUnit (small g : O)) {C : SaturatedFiltration K g} {C' : ι → SaturatedFiltration K g} {μ : Kˣ} (hC : C.IsStandard)
    (hsAux7 : C.IsCompleteSectionFamily C') (a₀ : ι) (ha₀ : ∀ p ∈ scalingBox g, (μ : K) ^ p.2 * (C' a₀).c p.1 p.2 ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : SaturatedFiltration O g) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.IsStandard ∧ (C' a).IsWeightedScaling μ (D.map (algebraMap O K)) ∧
      C.EquivariantBasisChanges (D.map (algebraMap O K)) μ Φ := by
  obtain ⟨b, ⟨-, hWitness, -, Φ₁, hΦ₁, -⟩, hN, -⟩ := hsAux7.1 a₀
  obtain ⟨E, Φ₂, hEAux, hSpecialized, hEIndep, -, -, hEBound2, -⟩ := (hS.hReduce K g (C' a₀) hWitness).2.2.2.2.1 μ
  have hTowerMono := hS.hReduce K g E hEAux
  have hchain : IsNormalizedGenerators g E.ring E.f := by
    refine ⟨(hEBound2 hN).1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, hTowerMono.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      LowCoeffsIn ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (hTowerMono.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have h1 : E.c j (w : ℤ) = _ := hSpecialized.2 j w
      have hmem : ((j, (w : ℤ)) : ℕ × ℤ) ∈ scalingBox g := by
        simp only [scalingBox, Finset.mem_product, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by omega, by exact_mod_cast hw⟩
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  obtain ⟨a, D, hD, hDs, -⟩ := exists_standard_model_admissible_reduction hS hAuxInput2 hDom hg hUpper hC hsAux7 hEAux
    (by simpa using equivariant_basis_changes_trans4 hS.base2 hΦ₁ hEIndep) hchain hzw
  obtain ⟨b', ⟨-, hv', -, Φ₃, hΦ₃, -⟩, -, -⟩ := hsAux7.1 a
  obtain ⟨hChange, hChangeSpec2⟩ := basis_change_of_scale_constraints hS hv' hDs
  exact ⟨a, D, _, hD, hDs, by simpa using equivariant_basis_changes_trans4 hS.base2 hΦ₃ hChangeSpec2⟩

private theorem exists_fraction_ring_map_of_injective {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ rhoMap : K →+* FractionRing O', ∀ o, rhoMap (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem mem_image_maximal_ideal_of_map_mem {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (rhoMap : K →+* K') (hcomm : ∀ o, rhoMap (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : rhoMap x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu

private theorem exists_generators_with_low_coeffs_in_range (hS : FiltrationProperties) (hCells2 : FieldBasisChangeAndExtension) {O O' : Type} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g : ℕ} {D : SaturatedFiltration O g} (hD : D.IsStandard)
    (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} (hΨ : IsLeadingScaledAuto 1 Ψ)
    (hy : IsNormalizedGenerators g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (hMean : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), SupportedIn (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : SaturatedFiltration (FractionRing O') g) (Θ : _ ≃ₐ[FractionRing O'] _),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.IsStandard ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).EquivariantBasisChanges E ν Θ ∧ ∃ z, IsNormalizedGenerators g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          LowCoeffsIn ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j) := by
  classical
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, hPiIrreducible⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have hPiMemMaximal2 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hPiIrreducible
  have hPiNeZero : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hPiIrreducible.ne_zero
  set ν : K'ˣ := (Units.mk0 _ hPiNeZero)⁻¹ with hν
  have hPiMulNu : algebraMap O' K' π * ν = 1 := by simp [hν, hPiNeZero]
  have hL := hS.base2
  obtain ⟨auxMap, hTransform2, hAuxSpec6⟩ := (((hL O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at hTransform2
  obtain ⟨Θ, hΘ, hThetaPow2⟩ := ((hL K').2 ν).1
  have hT : IsLeadingScaledAuto ν (auxMap.trans Θ) := by
    simpa using (((hL K').2 1).2 auxMap hTransform2).2.1 ν Θ hΘ
  have hX := (hS.hReduce O g D hD).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (hCells2 K' g (D.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, hThetaPow2, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  refine ⟨π, ν, E, auxMap.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 hPiIrreducible.not_isUnit, hPiMulNu, hE, hXE,
    fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine smul_mem_laurent_subalgebra _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [hAuxSpec6]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := hMean j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← hPiMemMaximal2]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have hPowBound8 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [hPowBound8, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [hPiMulNu, one_pow, mul_one]
        _ = _ := by ring

private theorem map_coeff2 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : SaturatedFiltration R g) (ρ : R →+* R') (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := by
  rfl

theorem main_bounds_of_weighted_integrality : MainBoundsFromWeightedBound := by
  intro hS hSL hCells2 hFiber hAuxInput2 hDom hFinalInput2 O K ι _ _ _ _ _ _ g C C' μ hg hUpper hC hsAux7 hint hPowLe
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, hApply11⟩ := exists_equivariant_standard_model hS hAuxInput2 hDom hg hUpper hC hsAux7 a₀ ha₀
  by_contra hno
  have hBadCard : (D.map (residue O)).errorSubspace := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, hΨ, hy, hMean⟩ := hFinalInput2 O g D hg hUpper hD hBadCard
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (hFiber O).2 ((4 * g + 2) ^ 2)
  obtain ⟨rhoMap, hcomm⟩ := exists_fraction_ring_map_of_injective (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, hPiMulNu, hE, hDE, z, hz, hzw⟩ := exists_generators_with_low_coeffs_in_range hS hCells2 hD ρ hle hΨ hy hMean
  have hStrictAux : IsUnit (small g : O') := by simpa using hUpper.map ρ
  have hSmallUnit2 : IsUnit (small g : K) := by simpa using hUpper.map (algebraMap O K)
  have hDSpec : (D.map (algebraMap O K)).IsStandard := ((hS.hReduce O g D hD).2.2.2.2.2.1 K (algebraMap O K)).1
  have hStd : (C.map rhoMap).IsStandard := ((hS.hReduce K g C hC).2.2.2.2.2.1 _ rhoMap).1
  obtain ⟨Φ', hPhiAux⟩ := exists_equivariant_basis_changes_map hS rhoMap hC hDSpec hApply11
  have hMapEq12 : (D.map (algebraMap O K)).map rhoMap = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    rw [map_map7]
    congr 1
    exact RingHom.ext hcomm
  rw [hMapEq12] at hPhiAux
  have hCE := equivariant_basis_changes_trans4 hS.base2 hPhiAux hDE
  obtain ⟨a', D₃, -, hDPrimeSpec4, -⟩ := exists_standard_model_admissible_reduction hS hAuxInput2 hDom hg hStrictAux hStd
    (basis_change_family_map hS hSL rhoMap hg hSmallUnit2 hC hsAux7) hE hCE hz hzw
  obtain ⟨p, hp, hpn⟩ := hPowLe a'
  apply hpn
  apply mem_image_maximal_ideal_of_map_mem ρ rhoMap hcomm
  have hw : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p.2 = n := ⟨p.2.toNat, by omega⟩
  have h3 := hDPrimeSpec4.2 p.1 p.2
  rw [map_coeff2, map_coeff2, hn] at h3
  refine ⟨π ^ n * D₃.c p.1 p.2, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hn, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ n * ((rhoMap μ) ^ n * (ν : FractionRing O') ^ n * rhoMap ((C' a').c p.1 n))
      = (algebraMap O' (FractionRing O') π * ν) ^ n * ((rhoMap μ) ^ n * rhoMap ((C' a').c p.1 n)) := by ring
    _ = (rhoMap μ) ^ n * rhoMap ((C' a').c p.1 n) := by rw [hPiMulNu, one_pow, one_mul]

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
