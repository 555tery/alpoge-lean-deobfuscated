/- Reading edition
Encodes existence of a prescribed basis change after arbitrary base change by 4g
polynomial equations and invertibility of one polynomial value.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open HahnSeries (single)

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem map_map8 (C : SaturatedFiltration R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [SaturatedFiltration.map]
  congr 1

private theorem map_single_one3 (n : ℤ) (ρ : R →+* R') : (single n (1 : R)).map ρ = single n 1 := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_shift (C : SaturatedFiltration R g) {a : ℕ} (b : Fin a → R) (n : ℤ) :
    (C.subst_computed_inputs b).coeff n = (C.f a).coeff n + ∑ h, b h * (C.f h).coeff n := by
  simp [SaturatedFiltration.subst_computed_inputs, HahnSeries.coeff_sum, HahnSeries.coeff_smul]

private theorem subst_computed_inputs_map2 (C : SaturatedFiltration R g) {a : ℕ} (b : Fin a → R) (ρ : R →+* R') :
    (C.map ρ).subst_computed_inputs (ρ ∘ b) = (C.subst_computed_inputs b).map ρ := by
  ext n
  simp [coeff_shift, SaturatedFiltration.map, map_sum]

private theorem gap_minor_det_map2 (C : SaturatedFiltration R g) (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (ρ : R →+* R')
    (S : Finset ℕ) (h : ∀ y, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).gapMinorDet Φ' S = ρ (C.gapMinorDet Φ S) := by
  simp only [SaturatedFiltration.gapMinorDet, RingHom.map_det]
  congr 1
  ext a b
  simp [SaturatedFiltration.map, h]

private theorem map_top_coeff (C : SaturatedFiltration R g) (ρ : R →+* R') (h : ℕ) : (C.map ρ).residualTerm h = ρ (C.residualTerm h) := by
  simp [SaturatedFiltration.residualTerm, SaturatedFiltration.map, SaturatedFiltration.top]

private theorem is_monic_pole_subst_computed_inputs3 (C : SaturatedFiltration R g) (hC : C.IsStandard) (hm : IsMonicPole (2 * g) (C.f (2 * g)))
    (b : Fin (2 * g) → R) : IsMonicPole (2 * g) (C.subst_computed_inputs b) := by
  have hz : ∀ (h : Fin (2 * g)) (n : ℤ), n ≤ -(2 * g : ℕ) → (C.f h).coeff n = 0 := by
    intro h n hn
    by_cases hh : h.1 ∈ C.order_nonpos_and_gap_encard_eq
    · simp [hC.zero _ hh]
    · have hi : (-n).toNat ∉ C.order_nonpos_and_gap_encard_eq := fun hi => by have := (hC.range _ hi).2; omega
      have e : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      rw [e, hC.coeffSingle h.1 hh _ hi]
      exact ite_eq_right_iff.mpr fun h' => absurd h'    (by omega)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_shift, hm.1, Finset.sum_eq_zero fun h _ => by rw [hz h _ le_rfl, mul_zero], add_zero]
  · rw [coeff_shift, hm.2 n hn, Finset.sum_eq_zero fun h _ => by rw [hz h _ hn.le, mul_zero], add_zero]

private theorem is_unit_two_mul_genus_of_small2 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private theorem forall_fin_four_genus_iff (p : ℕ → Prop) :
    (∀ i : Fin (4 * g), p i.1) ↔ (∀ h < 2 * g, p h) ∧ ∀ h < 2 * g, p (h + 2 * g) := by
  refine ⟨fun H => ⟨fun h hh => H ⟨h, by omega⟩, fun h hh => H ⟨h + 2 * g, by omega⟩⟩, fun H i => ?_⟩
  by_cases hi : i.1 < 2 * g
  · exact H.1 _ hi
  · have := H.2 (i.1 - 2 * g) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

private theorem is_unit_small_map (hs : IsUnit (small g : R)) (ρ : R →+* R') : IsUnit (small g : R') := by
  simpa using hs.map ρ

private theorem exists_leading_scaled_auto_one_base_change (hc : ScaledAutoGroupoidProperties) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, IsLeadingScaledAuto 1 Φ' ∧ ∀ y, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h1, h2⟩ := (((hc R).2 1).2 Φ hΦ).2.2.1 R' ρ
  exact ⟨Φ', by simpa using h1, h2⟩

theorem basis_change_polynomial_criterion : PolynomialCriterionFromChanges := by
  intro hs hsAux7 R _ g C S hg hOff2 hC
  classical
  have hB := hs.hReduce
  by_cases hS : IsGapSet g S
  swap
  · refine ⟨0, 0, fun R' _ _ ρ b => ⟨fun ⟨C', hC'⟩ => absurd ?_ hS, fun h => absurd h.1 (by simp)⟩⟩
    obtain ⟨-, hWitness, hFix, -⟩ := hC'.1
    rw [← hFix]
    exact ⟨hWitness.card, hWitness.range⟩
  have hMon : ∀ {T : Type} [CommRing T] (D : SaturatedFiltration T g), D.IsStandard → IsMonicPole (2 * g) (D.f (2 * g)) :=
    fun D hD => (hB _ g D hD).2.1 _ le_rfl
  let A := MvPolynomial (Fin (2 * g)) R
  let ι : R →+* A := MvPolynomial.C
  let CA := C.map ι
  have hCA : CA.IsStandard := ((hB R g C hC).2.2.2.2.2.1 A ι).1
  let b' : Fin (2 * g) → A := fun h => if h.1 ∈ C.order_nonpos_and_gap_encard_eq then 0 else MvPolynomial.X h
  obtain ⟨Φ, ⟨hPhiCont, hImageY⟩, -⟩ := hs.root A (2 * g) (CA.subst_computed_inputs b') (by omega)
    (is_unit_two_mul_genus_of_small2 hg (is_unit_small_map hOff2 ι)) (is_monic_pole_subst_computed_inputs3 CA hCA (hMon CA hCA) b')
  let m0 := CA.gapMinorDet Φ S
  let L := Localization.Away m0
  let κ : A →+* L := algebraMap A L
  let uniformThetaSelfBound := CA.map κ
  have hCMul : uniformThetaSelfBound.IsStandard := ((hB A g CA hCA).2.2.2.2.2.1 L κ).1
  obtain ⟨mappedRoot, hFrame21, hRootSpec5⟩ := exists_leading_scaled_auto_one_base_change hs.base2 hPhiCont κ
  have hLogQLe : IsUnit (uniformThetaSelfBound.gapMinorDet mappedRoot S) := by
    rw [gap_minor_det_map2 CA Φ mappedRoot κ S hRootSpec5]
    exact IsLocalization.Away.algebraMap_isUnit m0
  obtain ⟨C', hMoveAux, hMoveSpec, hMoveBound2⟩ := (hs.move L g uniformThetaSelfBound 1 mappedRoot S hCMul hFrame21 hS).1 hLogQLe
  have hMove5 : uniformThetaSelfBound.IsNormalizedBasisChange S (κ ∘ b') C' := by
    refine ⟨fun h hh => ?_, hMoveAux, hMoveSpec, mappedRoot, hMoveBound2, ?_⟩
    · have hh' : h.1 ∈ C.order_nonpos_and_gap_encard_eq := hh
      simp [b', hh']
    · rw [subst_computed_inputs_map2 CA b' κ, hRootSpec5, hImageY, map_single_one3]
  have hSL := (hsAux7 L g uniformThetaSelfBound hg (is_unit_small_map hOff2 (κ.comp ι)) hCMul).1 S _ C' hMove5
  let num : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.1
  let den : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.2
  have hnum : ∀ z, z * κ (den z) = κ (num z) := fun z =>
    (IsLocalization.surj (Submonoid.powers m0) z).choose_spec
  have hden : ∀ z, ∃ k : ℕ, den z = m0 ^ k := fun z => by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (IsLocalization.surj (Submonoid.powers m0) z).choose.2.2
    exact ⟨k, hk.symm⟩
  let Q : ℕ → A := fun n => if hn : n < 2 * g then (if n ∈ C.order_nonpos_and_gap_encard_eq then MvPolynomial.X ⟨n, hn⟩ else 0)
    else if n - 2 * g ∉ S then num (C'.residualTerm (n - 2 * g)) else 0
  refine ⟨fun i => Q i.1, m0 * num C'.base_scale_input, fun R' _ _ ρ b => ?_⟩
  let chart_reciprocal_coord : A →+* R' := MvPolynomial.eval₂Hom ρ b
  have hMappedForm2 : C.map ρ = CA.map chart_reciprocal_coord := by
    rw [map_map8, MvPolynomial.eval₂Hom_comp_C]
  have hRealization : ∀ p : A, p.eval₂ ρ b = chart_reciprocal_coord p := fun p => rfl
  have hX : ∀ h, chart_reciprocal_coord (MvPolynomial.X h) = b h := fun h => MvPolynomial.eval₂_X ρ b h
  simp only [hRealization]
  have hP : (∀ i : Fin (4 * g), chart_reciprocal_coord (Q i.1) = 0) ↔ (∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0) ∧
      ∀ h < 2 * g, h ∉ S → chart_reciprocal_coord (num (C'.residualTerm h)) = 0 := by
    rw [forall_fin_four_genus_iff (g := g) (fun n => chart_reciprocal_coord (Q n) = 0)]
    refine and_congr ⟨fun H h hh => ?_, fun H h hh => ?_⟩ (forall₂_congr fun h hh => ?_)
    · simpa [Q, hX, h.2, hh] using H h.1 h.2
    · by_cases hg' : h ∈ C.order_nonpos_and_gap_encard_eq
      · simpa [Q, hX, hh, hg'] using H ⟨h, hh⟩ hg'
      · simp [Q, hh, hg']
    · have hn : ¬ (h + 2 * g < 2 * g) := by omega
      by_cases hh' : h ∈ S <;> simp [Q, hn, hh']
  have hb' : (∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0) → chart_reciprocal_coord ∘ b' = b := fun H => funext fun h => by
    by_cases hh : h.1 ∈ C.order_nonpos_and_gap_encard_eq <;> simp [b', hX, hh, H]
  have key : ∀ ψ : L →+* R', ψ.comp κ = chart_reciprocal_coord → (∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0) →
      (C.map ρ).IsNormalizedBasisChange S b (C'.map ψ) := by
    intro ψ hψ H
    have h1 := hSL.2.2 R' ψ
    have e1 : uniformThetaSelfBound.map ψ = C.map ρ := by
      rw [hMappedForm2, ← hψ]
      exact map_map8 CA κ ψ
    have e2 : ψ ∘ (κ ∘ b') = b := by
      rw [← Function.comp_assoc, ← RingHom.coe_comp, hψ, hb' H]
    rwa [e1, e2] at h1
  have lift : IsUnit (chart_reciprocal_coord m0) → ∃ ψ : L →+* R', ψ.comp κ = chart_reciprocal_coord := fun hu =>
    ⟨IsLocalization.Away.lift (S := L) m0 hu, IsLocalization.Away.lift_comp m0 hu⟩
  have hClearDen2 : ∀ ψ : L →+* R', ψ.comp κ = chart_reciprocal_coord → ∀ z, ψ z * chart_reciprocal_coord (den z) = chart_reciprocal_coord (num z) := by
    intro ψ hψ z
    have := congrArg ψ (hnum z)
    rwa [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at this
  have hDenUnit : IsUnit (chart_reciprocal_coord m0) → ∀ z, IsUnit (chart_reciprocal_coord (den z)) := fun hu z => by
    obtain ⟨k, hk⟩ := hden z
    rw [hk, map_pow]
    exact hu.pow k
  have hJac : ∀ ψ : L →+* R', (C'.map ψ).base_scale_input = ψ C'.base_scale_input := fun ψ =>
    ((hB L g C' hMoveAux).2.2.2.2.2.1 R' ψ).2.1
  have hData3 : ∀ (ψ : L →+* R') (h : ℕ), h ∉ (C'.map ψ).order_nonpos_and_gap_encard_eq ↔ h ∉ S := fun ψ h => by
    change h ∉ C'.order_nonpos_and_gap_encard_eq ↔ _
    rw [hMoveSpec]
  rw [map_mul, IsUnit.mul_iff, hP]
  constructor
  · rintro ⟨C'', hSolution⟩
    have H : ∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0 := hSolution.1.1
    obtain ⟨-, hv'', hS'', rootElt, hi'', hTransformed⟩ := hSolution.1
    obtain ⟨frameZero, hFrameZero2, hPhi⟩ := exists_leading_scaled_auto_one_base_change hs.base2 hPhiCont chart_reciprocal_coord
    have hermitian_pairing_neg_left : (C.map ρ).subst_computed_inputs b = (CA.subst_computed_inputs b').map chart_reciprocal_coord := by
      rw [← subst_computed_inputs_map2, hb' H, ← hMappedForm2]
    have hMapStandard2 : (C.map ρ).IsStandard := ((hB R g C hC).2.2.2.2.2.1 R' ρ).1
    have heq : frameZero = rootElt := (hs.root R' (2 * g) ((C.map ρ).subst_computed_inputs b) (by omega)
      (is_unit_two_mul_genus_of_small2 hg (is_unit_small_map hOff2 ρ)) (is_monic_pole_subst_computed_inputs3 _ hMapStandard2 (hMon _ hMapStandard2) b)).unique
      ⟨hFrameZero2, by rw [hermitian_pairing_neg_left, hPhi, hImageY, map_single_one3]⟩ ⟨hi''.1, hTransformed⟩
    have hu : IsUnit (chart_reciprocal_coord m0) := by
      rw [← gap_minor_det_map2 CA Φ frameZero chart_reciprocal_coord S hPhi, ← hMappedForm2, heq]
      exact (hs.move R' g (C.map ρ) 1 rootElt S hMapStandard2 hi''.1 hS).2 ⟨C'', hv'', hS'', hi''⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    have hC'' : C'' = C'.map ψ :=
      ((hsAux7 R' g (C.map ρ) hg (is_unit_small_map hOff2 ρ) hMapStandard2).1 S b _ (key ψ hψ H)).2.1 C'' hSolution.1
    subst hC''
    obtain ⟨-, hN, hIndexJ⟩ := hSolution
    refine ⟨⟨hu, ?_⟩, H, fun h hh hS' => ?_⟩
    · rw [← hClearDen2 ψ hψ, ← hJac]
      exact hIndexJ.mul (hDenUnit hu _)
    · have := hN.2 h hh ((hData3 ψ h).2 hS')
      change (C'.map ψ).residualTerm h = 0 at this
      rw [map_top_coeff] at this
      rw [← hClearDen2 ψ hψ, this, zero_mul]
  · rintro ⟨⟨hu, hIndexJ⟩, H, hE⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    refine ⟨C'.map ψ, key ψ hψ H, ⟨?_, fun h hh hS' => ?_⟩, ?_⟩
    · change (C'.f (2 * g)).map ψ = _
      rw [hSL.1, map_single_one3]
    · change (C'.map ψ).residualTerm h = 0
      rw [map_top_coeff]
      have := hE h hh ((hData3 ψ h).1 hS')
      rw [← hClearDen2 ψ hψ] at this
      exact (hDenUnit hu _).mul_left_eq_zero.mp this
    · rw [hJac]
      rw [← hClearDen2 ψ hψ] at hIndexJ
      exact isUnit_of_mul_isUnit_left hIndexJ

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
