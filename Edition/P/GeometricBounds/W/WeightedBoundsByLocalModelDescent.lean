/- Reading edition
Combines base change and descent for filtration rings with normalization lifts and
discrete valuation ring extensions to establish the weighted tuple bound.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open IsLocalRing HahnSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem filtration_coeff_map (C : SaturatedFiltration R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem map_map8 (C : SaturatedFiltration R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := rfl

private theorem ext_of_gaps_and_coeff_eq {C₁ C₂ : SaturatedFiltration R g} (hg : C₁.order_nonpos_and_gap_encard_eq = C₂.order_nonpos_and_gap_encard_eq) (hc : ∀ j w, C₁.c j w = C₂.c j w) :
    C₁ = C₂ := by
  obtain ⟨S₁, f₁⟩ := C₁
  obtain ⟨S₂, f₂⟩ := C₂
  obtain rfl : S₁ = S₂ := hg
  congr
  funext j
  ext n
  have h := hc j (n + j)
  simpa [SaturatedFiltration.c] using h

private theorem map_uniformizer (ρ : R →+* R') : (single (1 : ℤ) (1 : R)).map ρ = single 1 1 := by
  ext n
  simp only [map_coeff, coeff_single]
  split_ifs <;> simp

private theorem coeff_sum_smul (s : Finset ℕ) (a : ℕ → R) (f : ℕ → R⸨X⸩) (n : ℤ) :
    (∑ l ∈ s, a l • f l).coeff n = ∑ l ∈ s, a l * (f l).coeff n := by
  rw [coeff_sum]
  simp [coeff_smul]

private theorem exists_eventually_neg_coeff_eq_zero (y : R⸨X⸩) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun l hl => coeff_eq_zero_of_lt_order (by omega)⟩

private theorem eq_sum_coeff_smul_f_of_coeff_zero (hS : FiltrationProperties) {C : SaturatedFiltration R g} (hC : C.IsStandard) {y : R⸨X⸩} (hy : y ∈ C.ring)
    {N : ℕ} (hN : ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [((hS.hReduce R g C hC).1 y).1 hy]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff (-(l : ℤ)) • C.f l = 0; rw [hN l (not_lt.1 h), zero_smul])

private theorem mem_ring_of_mem_injective_map (hS : FiltrationProperties) {C : SaturatedFiltration R g} (hC : C.IsStandard) {φ : R →+* R'}
    (hφ : Function.Injective φ) {z : R⸨X⸩} (hz : z.map φ ∈ (C.map φ).ring) : z ∈ C.ring := by
  obtain ⟨N, hN⟩ := exists_eventually_neg_coeff_eq_zero z
  have hMapAux13 := ((hS.hReduce R g C hC).2.2.2.2.2.1 R' φ).1
  have hCompAux5 := eq_sum_coeff_smul_f_of_coeff_zero hS hMapAux13 hz (N := N) fun l hl => by simp [hN l hl]
  have hw : ∑ l ∈ Finset.range N, z.coeff (-(l : ℤ)) • C.f l ∈ C.ring :=
    Subalgebra.sum_mem _ fun l _ => smul_mem_laurent_subalgebra _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  convert hw
  ext n
  apply hφ
  have h := congrArg (fun y : R'⸨X⸩ => y.coeff n) hCompAux5
  simp only [map_coeff, coeff_sum_smul] at h ⊢
  rw [h, map_sum]
  simp [SaturatedFiltration.map]

private theorem map_ring_le_of_ring_le (hS : FiltrationProperties) {C₁ C₂ : SaturatedFiltration R g} (h₂ : C₂.IsStandard) (h : C₁.ring ≤ C₂.ring)
    (ρ : R →+* R') : (C₁.map ρ).ring ≤ (C₂.map ρ).ring :=
  Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact ((hS.hReduce R g C₂ h₂).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h (Algebra.subset_adjoin ⟨j, rfl⟩)))

private theorem equivariant_basis_changes_trans_of_ring_eq (hS : FiltrationProperties) {C₁ C₂ C₂' C₃ : SaturatedFiltration R g} {μ ν κ : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.EquivariantBasisChanges C₂ μ Φ) (h₂ : C₂'.EquivariantBasisChanges C₃ ν Ψ) (hr : C₂.ring = C₂'.ring) (hκ : μ * ν = κ) :
    C₁.EquivariantBasisChanges C₃ κ (Φ.trans Ψ) := by
  refine ⟨hκ ▸ (((hS.base2 R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  have hc : ((Φ.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩).comp Φ := rfl
  rw [hc, ← Subalgebra.map_map, h₁.2, hr, h₂.2]

private theorem equivariant_basis_changes_symm2 (hS : FiltrationProperties) {C₁ C₂ : SaturatedFiltration R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C₁.EquivariantBasisChanges C₂ μ Φ) : C₂.EquivariantBasisChanges C₁ μ⁻¹ Φ.symm := by
  refine ⟨(((hS.base2 R).2 μ).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  convert Subalgebra.map_id C₁.ring
  ext y
  simp

private theorem exists_equivariant_basis_changes_base_change (hS : FiltrationProperties) {C₁ C₂ : SaturatedFiltration R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.IsStandard) (h₂ : C₂.IsStandard) (h : C₁.EquivariantBasisChanges C₂ μ Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (C₁.map ρ).EquivariantBasisChanges (C₂.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', hPhiAux, hy⟩ := (((hS.base2 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.hReduce R g C₁ h₁).2.2.2.2.2.1 R' ρ).2.2.2.2 C₂ μ Φ Φ' h₂ h hPhiAux hy, hy⟩

private theorem gap_coeff_zero_of_lower_vanishing (hS : FiltrationProperties) {C : SaturatedFiltration R g} (hC : C.IsStandard) (he : C.IsAdmissibleZeta) {y : R⸨X⸩}
    (hy : y ∈ C.ring) {i : ℕ} (hi : i ∈ C.order_nonpos_and_gap_encard_eq) (hLow4 : ∀ n < -(i : ℤ), y.coeff n = 0) :
    y.coeff (-(i : ℤ)) = 0 := by
  have hN : ∀ l : ℕ, i + 1 ≤ l → y.coeff (-(l : ℤ)) = 0 := fun l hl => hLow4 _ (by omega)
  rw [eq_sum_coeff_smul_f_of_coeff_zero hS hC hy hN, coeff_sum_smul]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  · have h0 := he l ((l : ℤ) - i) (by omega)
    rw [SaturatedFiltration.c, show (l : ℤ) - i - l = -(i : ℤ) by ring] at h0
    rw [h0, mul_zero]
  · rw [hC.zero _ hi, HahnSeries.coeff_zero, mul_zero]

private theorem admissible_of_same_gap_basis_change {k : Type} [Field k] (hS : FiltrationProperties) {C₁ C₂ : SaturatedFiltration k g} {μ : kˣ}
    {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h₁ : C₁.IsStandard) (h₂ : C₂.IsStandard) (he : C₁.IsAdmissibleZeta) (hData3 : C₂.order_nonpos_and_gap_encard_eq = C₁.order_nonpos_and_gap_encard_eq)
    (h : C₁.EquivariantBasisChanges C₂ μ Φ) : C₂.IsAdmissibleZeta := by
  intro j w hw
  by_contra hNonzero
  have hy0 : C₂.f j ≠ 0 := fun h0 => hNonzero (by rw [SaturatedFiltration.c, h0, HahnSeries.coeff_zero])
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (C₂.f j).order = -(i : ℤ) := by
    have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero hNonzero
    exact ⟨(-(C₂.f j).order).toNat, by omega⟩
  have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero hNonzero
  have hlead : (C₂.f j).coeff (-(i : ℤ)) ≠ 0 := hi ▸ (mt coeff_order_eq_zero.1 hy0)
  by_cases hig : i ∈ C₂.order_nonpos_and_gap_encard_eq
  · have hyr : C₂.f j ∈ C₂.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hyr
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hyr
    change Φ z = C₂.f j at hzy
    have hZNeZero : z ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← hzy, map_zero])
    have hc := h.1 z.order z fun n hn => coeff_eq_zero_of_lt_order hn
    rw [hzy] at hc
    have hne' : (C₂.f j).coeff z.order ≠ 0 := by
      rw [hc.2]
      exact mul_ne_zero (Units.ne_zero _) ((mt coeff_order_eq_zero.1 hZNeZero))
    have hle : (C₂.f j).order ≤ z.order := order_le_of_coeff_ne_zero hne'
    have hControl4 : z.order ≤ (C₂.f j).order := by
      by_contra hlt
      exact (mt coeff_order_eq_zero.1 hy0) (hc.1 _ (not_le.1 hlt))
    have hzi : z.order = -(i : ℤ) := by omega
    refine (mt coeff_order_eq_zero.1 hZNeZero) ?_
    rw [hzi]
    exact gap_coeff_zero_of_lower_vanishing hS h₁ he hz (hData3 ▸ hig) fun n hn => coeff_eq_zero_of_lt_order (hzi ▸ hn)
  · have hj : j ∉ C₂.order_nonpos_and_gap_encard_eq := fun hNotMem3 => hy0 (h₂.zero j hNotMem3)
    have h0 := h₂.coeffSingle j hj i hig
    simp only [show i ≠ j by omega, ↓reduceIte] at h0
    exact hlead h0

private theorem exists_map_eq_of_coeff_mem_range3 {φ : R →+* R'} (hφ : Function.Injective φ) (y : R'⸨X⸩)
    (h : ∀ n, y.coeff n ∈ φ.range) : ∃ u : R⸨X⸩, u.map φ = y := by
  choose c hc using h
  refine ⟨⟨c, y.isPWO_support.mono fun n hn h0 => hn ?_⟩, ?_⟩
  · apply hφ
    rw [hc, h0, map_zero]
  · ext n
    exact hc n

private theorem mem_dvr_of_mem_local_extension {O K O' L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsLocalRing O'] [Field L]
    (ρ : O →+* O') (hρ : (maximalIdeal O).map ρ ≤ maximalIdeal O') (σ : O' →+* L) (hσ : Function.Injective σ)
    (τ : K →+* L) (hτ : ∀ x, τ (algebraMap O K x) = σ (ρ x)) {x : K} {y : O'} (hxy : τ x = σ y) :
    x ∈ (algebraMap O K).range := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, ht⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  by_cases hu : IsUnit t
  · refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : x⁻¹ * algebraMap O K ↑hu.unit⁻¹ = 1 := by
      rw [← ht, ← map_mul, IsUnit.mul_val_inv, map_one]
    apply mul_left_cancel₀ (inv_ne_zero hx)
    rw [h1, inv_mul_cancel₀ hx]
  · exfalso
    have hRhoT : ρ t ∈ maximalIdeal O' := hρ (Ideal.mem_map_of_mem ρ ((mem_maximalIdeal t).2 hu))
    have h1 : σ (ρ t * y) = σ 1 := by
      rw [map_mul, ← hτ, ht, ← hxy, ← map_mul, inv_mul_cancel₀ hx, map_one, map_one]
    exact (mem_maximalIdeal _).1 hRhoT (IsUnit.of_mul_eq_one _ (hσ h1))

theorem weighted_tuple_bound : WeightedBoundFromLocalModels := by
  intro hS hSL hCells2 hH hE hM O K ι _ _ _ _ _ _ g C C' D μ Φ hg hUpper hStd hsAux7 hDSpec hiso
  classical
  have hB2 := hS.hReduce
  have hCMul := hS.base2
  set φ := algebraMap O K with hPhiEq4
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  have hDAux4 := (hB2 O g D hDSpec).2.2.2.2.2.1 K φ
  have hDMap := hDAux4.1
  obtain ⟨D₀, hDZero7, hLiftAux17, hLiftConclusion⟩ := hM O K g (D.map φ) hg hDMap
    (fun j hj => ⟨(D.map φ).f j, Algebra.subset_adjoin ⟨j, rfl⟩,
      (hB2 K g _ hDMap).2.1 j hj.1, fun n => ⟨(D.f j).coeff n, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => ⟨(D.f h).coeff n, by rw [one_smul]; rfl⟩⟩)
  have hDBaseChange := ((hB2 O g D₀ hDZero7).2.2.2.2.2.1 K φ).1
  obtain ⟨O', _, _, _, _, ρ, hRhoIntegrable, hRhoAux4, -⟩ := (hE O).1
  have hDominant2 : ∀ x, x ∈ maximalIdeal O → ρ x ∈ maximalIdeal O' := fun x hx =>
    hRhoAux4 ▸ Ideal.mem_map_of_mem ρ hx
  have hMaxIdealReflect : ∀ x, ρ x ∈ maximalIdeal O' → x ∈ maximalIdeal O := fun x hx =>
    (mem_maximalIdeal x).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map ρ)
  have hDBaseAux := (hB2 O g D₀ hDZero7).2.2.2.2.2.1 O' ρ
  have hStrictAux : IsUnit (small g : O') := by simpa using hUpper.map ρ
  have hResidueAdmissible : ((D₀.map ρ).map (residue O')).IsAdmissibleZeta := by
    intro j w hw
    have h0 := hLiftConclusion j w hw
    rw [filtration_coeff_map, residue_eq_zero_iff] at h0 ⊢
    exact hDominant2 _ h0
  obtain ⟨b, E, ⟨⟨-, hEAux, hTowerLe, Φ₁, hΦ₁, -⟩, hEBound2, hCoeffEq4⟩⟩ := hH O' g (D₀.map ρ) hg hStrictAux hDBaseAux.1 hResidueAdmissible
  let L := FractionRing O'
  let σ := algebraMap O' L
  have hσ : Function.Injective σ := IsFractionRing.injective O' L
  have hSigmaRho : Function.Injective (σ.comp ρ) := hσ.comp hRhoIntegrable
  let τ : K →+* L := IsFractionRing.lift hSigmaRho
  have hτ : ∀ x, τ (φ x) = σ (ρ x) := IsFractionRing.lift_algebraMap hSigmaRho
  have hCompEq9 : τ.comp φ = σ.comp ρ := RingHom.ext hτ
  have hSmallNeZero : IsUnit (small g : L) := by simpa using hStrictAux.map σ
  have hImProdLower := (hB2 K g C hStd).2.2.2.2.2.1 L τ
  obtain ⟨Φ₂, hΦ₂, -⟩ := exists_equivariant_basis_changes_base_change hS hStd hDMap hiso τ
  have hr₁ : ((D.map φ).map τ).ring = ((D₀.map ρ).map σ).ring := by
    rw [map_map8 D₀ ρ σ, ← hCompEq9, ← map_map8]
    exact le_antisymm (map_ring_le_of_ring_le hS hDBaseChange hLiftAux17.ge τ) (map_ring_le_of_ring_le hS hDMap hLiftAux17.le τ)
  obtain ⟨Φ₃, hΦ₃, hSecondMapCompat⟩ := exists_equivariant_basis_changes_base_change hS hDBaseAux.1 hEAux hΦ₁ σ
  have hXBound5 := (hB2 O' g E hEAux).2.2.2.2.2.1 L σ
  obtain ⟨G, xSecond, hGAux5, hGProperty, hSecondLow, -, hGammaPow, hGN, -⟩ :=
    (hB2 L g (E.map σ) hXBound5.1).2.2.2.2.1 (Units.map (τ : K →* L) μ)⁻¹
  have hLargeBound : (C.map τ).EquivariantBasisChanges G 1 ((Φ₂.trans Φ₃).trans xSecond) :=
    equivariant_basis_changes_trans_of_ring_eq hS (equivariant_basis_changes_trans_of_ring_eq hS hΦ₂ hΦ₃ hr₁ (κ := Units.map (τ : K →* L) μ) (by simp)) hSecondLow rfl (by simp)
  have hGrowthAux12 : G.MatchedGenerated := hGN (hXBound5.2.2.1 hEBound2)
  obtain ⟨b', hb', -⟩ := (hSL L g (C.map τ) hg hSmallNeZero hImProdLower.1).2 G _ hGAux5 hLargeBound hGrowthAux12.1
  have hInputUnit : IsUnit G.base_scale_input := by rw [hGammaPow, hXBound5.2.1]; exact hCoeffEq4.map σ
  obtain ⟨a, ha⟩ := hsAux7.2 L τ G.order_nonpos_and_gap_encard_eq b' G ⟨hb', hGrowthAux12, hInputUnit⟩
  obtain ⟨b₀, ⟨⟨-, hMoveAux, -, hChange, hChangeSpec2, -⟩, -, -⟩⟩ := hsAux7.1 a
  obtain ⟨H, xThird, hVecAux, hHs, hThirdLow, -⟩ := (hB2 K g (C' a) hMoveAux).2.2.2.2.1 μ
  have hHTau : ∀ j w, τ (H.c j w) = σ (E.c j w) := by
    intro j w
    have hμ : τ ((μ ^ w : Kˣ) : K) = ((Units.map (τ : K →* L) μ ^ w : Lˣ) : L) := by
      rw [← map_zpow]; rfl
    rw [hHs.2 j w, map_mul, ← filtration_coeff_map, ← ha, hGProperty.2 j w, filtration_coeff_map, hμ, ← mul_assoc, ← Units.val_mul,
      ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
  obtain ⟨D', hStandardPrime, hDescentMap, -⟩ := (hB2 K g H hVecAux).2.2.2.2.2.2 O φ hφ fun j w =>
    mem_dvr_of_mem_local_extension ρ hRhoAux4.le σ hσ τ hτ (hHTau j w)
  have hMapCoeff4 : ∀ j w, ρ (D'.c j w) = E.c j w := by
    intro j w
    apply hσ
    rw [← hτ, ← filtration_coeff_map D' φ, hDescentMap, hHTau]
  have hMapDEq : D'.map ρ = E := by
    refine ext_of_gaps_and_coeff_eq ?_ fun j w => hMapCoeff4 j w
    change (D'.map φ).order_nonpos_and_gap_encard_eq = (E.map σ).order_nonpos_and_gap_encard_eq
    rw [hDescentMap, hHs.1]
    change ((C' a).map τ).order_nonpos_and_gap_encard_eq = _
    rw [← ha, hGProperty.1]
  obtain ⟨hResidueMap, hResidueChange, -⟩ := exists_equivariant_basis_changes_base_change hS hDBaseAux.1 hEAux hΦ₁ (residue O')
  have hExpPow2 : (E.map (residue O')).IsAdmissibleZeta :=
    admissible_of_same_gap_basis_change hS ((hB2 O' g _ hDBaseAux.1).2.2.2.2.2.1 _ (residue O')).1
      ((hB2 O' g E hEAux).2.2.2.2.2.1 _ (residue O')).1 hResidueAdmissible hTowerLe hResidueChange
  have hReductionAdmissible : (D'.map (residue O)).IsAdmissibleZeta := by
    intro j w hw
    have h0 := hExpPow2 j w hw
    rw [filtration_coeff_map, residue_eq_zero_iff, ← hMapCoeff4] at h0
    rw [filtration_coeff_map, residue_eq_zero_iff]
    exact hMaxIdealReflect _ h0
  have hMapDPrime := (hB2 O g D' hStandardPrime).2.2.2.2.2.1 K φ
  set compositeEquiv := (Φ.symm.trans hChange).trans xThird with hCompositeDef
  have hThetaAux16 : (D.map φ).EquivariantBasisChanges (D'.map φ) 1 compositeEquiv := by
    rw [hDescentMap]
    exact equivariant_basis_changes_trans_of_ring_eq hS (equivariant_basis_changes_trans_of_ring_eq hS (equivariant_basis_changes_symm2 hS hiso) hChangeSpec2 rfl (κ := μ⁻¹) (by simp)) hThirdLow rfl (by simp)
  obtain ⟨liftedEquiv, hThetaEq10, hFirstMapCompat⟩ := exists_equivariant_basis_changes_base_change hS hDMap hMapDPrime.1 hThetaAux16 τ
  have hMapAux18 : (D'.map φ).map τ = E.map σ := by
    rw [map_map8, hCompEq9, ← map_map8, hMapDEq]
  have hLiftedBasisChange : ((D.map φ).map τ).EquivariantBasisChanges ((D'.map φ).map τ) 1 liftedEquiv := by simpa using hThetaEq10
  have hPhiBasisChange : ((D.map φ).map τ).EquivariantBasisChanges ((D'.map φ).map τ) 1 Φ₃ := by
    rw [hMapAux18]
    exact ⟨by simpa using hΦ₃.1, by rw [hr₁]; exact hΦ₃.2⟩
  have hDoubleMap : ((D.map φ).map τ).IsStandard := ((hB2 K g _ hDMap).2.2.2.2.2.1 L τ).1
  have hImageEq : liftedEquiv = Φ₃ := (hCells2 L g _ 1 hDoubleMap).1 _ liftedEquiv Φ₃ hg hSmallNeZero.ne_zero hLiftedBasisChange hPhiBasisChange
  have hu : ∀ n, (compositeEquiv (single 1 1)).coeff n ∈ φ.range := by
    intro n
    refine mem_dvr_of_mem_local_extension ρ hRhoAux4.le σ hσ τ hτ (y := (Φ₁ (single 1 1)).coeff n) ?_
    have h1 := congrArg (fun y => y.coeff n) (hFirstMapCompat (single 1 1))
    have h2 := congrArg (fun y => y.coeff n) (hSecondMapCompat (single 1 1))
    simp only [map_uniformizer, map_coeff] at h1 h2
    rw [← h1, ← h2, hImageEq]
  obtain ⟨u, hu'⟩ := exists_map_eq_of_coeff_mem_range3 hφ _ hu
  have hThetaLe8 := hThetaAux16.1 1 (single 1 1) fun m hm => coeff_single_of_ne hm.ne
  have hcoeff : ∀ n, φ (u.coeff n) = (compositeEquiv (single 1 1)).coeff n := fun n => by
    rw [← hu']; rfl
  have hu1 : u.coeff 1 = ((1 : Oˣ) : O) := hφ (by rw [hcoeff, hThetaLe8.2]; simp)
  have hu0 : ∀ n < 1, u.coeff n = 0 := fun n hn => hφ (by rw [hcoeff, hThetaLe8.1 n hn, map_zero])
  obtain ⟨Ψ, ⟨hΨ, hPsi11⟩, -⟩ := hS.hBaseInput8 O 1 u hu1 hu0
  obtain ⟨hPsiMem3, hPsiLiftSpec, hPsiMapCompat⟩ := (((hCMul O).2 1).2 Ψ hΨ).2.2.1 K φ
  have hLiftEqComposite : hPsiMem3 = compositeEquiv := by
    have hex := hS.hBaseInput8 K 1 (compositeEquiv (single 1 1)) (by rw [hThetaLe8.2]; simp) hThetaLe8.1
    refine hex.unique ⟨by simpa using hPsiLiftSpec, ?_⟩ ⟨hThetaAux16.1, rfl⟩
    rw [← map_uniformizer φ, hPsiMapCompat, hPsi11, hu', map_uniformizer]
  have hPsiMapEq : ∀ y, (Ψ y).map φ = compositeEquiv (y.map φ) := fun y => by rw [← hPsiMapCompat, hLiftEqComposite]
  refine ⟨a, D', Ψ, hStandardPrime, hDescentMap ▸ hHs, ⟨hΨ, le_antisymm ?_ ?_⟩, hReductionAdmissible⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply mem_ring_of_mem_injective_map hS hStandardPrime hφ
    change (Ψ z).map φ ∈ _
    rw [hPsiMapEq, ← hThetaAux16.2]
    exact Subalgebra.mem_map.2 ⟨_, hDAux4.2.2.2.1 z hz, rfl⟩
  · intro y hy
    have hmem : Ψ.symm y ∈ D.ring := by
      apply mem_ring_of_mem_injective_map hS hDSpec hφ
      have hy' : y.map φ ∈ (D'.map φ).ring := hMapDPrime.2.2.2.1 y hy
      rw [← hThetaAux16.2] at hy'
      obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy'
      have hz' : (Ψ.symm y).map φ = z := by
        apply compositeEquiv.injective
        rw [← hPsiMapEq, AlgEquiv.apply_symm_apply]
        exact hzy.symm
      rw [hz']
      exact hz
    exact Subalgebra.mem_map.2 ⟨_, hmem, Ψ.apply_symm_apply y⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
