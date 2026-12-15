/- Reading edition
Lifts a residue field normalization over a complete local ring by successive corrections
modulo maximal ideal powers and polynomial evaluation congruences.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem map_id4 (C : SaturatedFiltration R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk order_nonpos_and_gap_encard_eq f =>
    simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem map_shift3 {R' : Type} [CommRing R'] (C : SaturatedFiltration R g) (ρ : R →+* R') (b : Fin (2 * g) → R) :
    (C.subst_computed_inputs b).map ρ = (C.map ρ).subst_computed_inputs (ρ ∘ b) := by
  ext n
  simp [SaturatedFiltration.subst_computed_inputs, SaturatedFiltration.map, HahnSeries.coeff_sum]

private theorem top_coeff_map {R' : Type} [CommRing R'] (C : SaturatedFiltration R g) (ρ : R →+* R') (h : ℕ) :
    (C.map ρ).residualTerm h = ρ (C.residualTerm h) := rfl

private theorem gap_minor_det_map {R' : Type} [CommRing R'] (C : SaturatedFiltration R g) (ρ : R →+* R')
    (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (hΦ : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) (S : Finset ℕ) :
    (C.map ρ).gapMinorDet Φ' S = ρ (C.gapMinorDet Φ S) := by
  unfold SaturatedFiltration.gapMinorDet
  rw [RingHom.map_det]
  congr 1
  ext a c
  simp [SaturatedFiltration.map, hΦ]

private theorem coeff_f_neg_of_nongap (C : SaturatedFiltration R g) (hC : C.IsStandard) (j i : ℕ) (hi : i ∉ C.order_nonpos_and_gap_encard_eq) :
    (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  by_cases hj : j ∈ C.order_nonpos_and_gap_encard_eq
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hC.zero j hj, hij]
  · exact hC.coeffSingle j hj i hi

private theorem shift_coeff_at_nongap (C : SaturatedFiltration R g) (hC : C.IsStandard) (b : Fin (2 * g) → R) (i : ℕ)
    (hi : i ∉ C.order_nonpos_and_gap_encard_eq) :
    (C.subst_computed_inputs b).coeff (-(i : ℤ)) = (if i = 2 * g then 1 else 0) + ∑ h : Fin (2 * g), b h * if i = h.1 then 1 else 0 := by
  simp only [SaturatedFiltration.subst_computed_inputs, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_f_neg_of_nongap C hC _ i hi]

private theorem not_gap_of_two_genus_le (C : SaturatedFiltration R g) (hC : C.IsStandard) (i : ℕ) (hi : 2 * g ≤ i) : i ∉ C.order_nonpos_and_gap_encard_eq :=
  fun h => absurd (hC.range i h).2 (not_lt.mpr hi)

private theorem is_monic_pole_subst_computed_inputs4 (C : SaturatedFiltration R g) (hC : C.IsStandard) (b : Fin (2 * g) → R) : IsMonicPole (2 * g) (C.subst_computed_inputs b) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [shift_coeff_at_nongap C hC b _ (not_gap_of_two_genus_le C hC _ le_rfl)]
    rw [Finset.sum_eq_zero (fun h _ => by simp [show 2 * g ≠ h.1 by omega]), add_zero]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
    have hi : 2 * g < i := by omega
    rw [shift_coeff_at_nongap C hC b _ (not_gap_of_two_genus_le C hC _ hi.le),
      Finset.sum_eq_zero (fun h _ => by simp [show i ≠ h.1 by omega]), add_zero]
    simp [show i ≠ 2 * g by omega]

private theorem shift_coeff_eq_parameter (C : SaturatedFiltration R g) (hC : C.IsStandard) (b : Fin (2 * g) → R) (h : Fin (2 * g))
    (hh : h.1 ∉ C.order_nonpos_and_gap_encard_eq) : (C.subst_computed_inputs b).coeff (-(h.1 : ℤ)) = b h := by
  rw [shift_coeff_at_nongap C hC b _ hh]
  simp [show h.1 ≠ 2 * g by omega, Fin.val_inj]

private theorem is_unit_two_mul_genus_of_small2 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit ?_ hs
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))

private theorem compose_normalized_changes_mod_ideal (polynomial_action : FiltrationProperties) (hSeriesAux2 : NormalizedBasisChangeProperties) (C C₁ C₂ : SaturatedFiltration R g)
    (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.IsStandard) (b β : Fin (2 * g) → R)
    (h₁ : C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b C₁) (h₂ : C₁.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq β C₂) (I : Ideal R) (hβ : ∀ h, β h ∈ I) :
    ∃ b', C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b' C₂ ∧ ∀ h, b' h - b h ∈ I := by
  obtain ⟨hNonneg6, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩ := h₁
  obtain ⟨hBeta, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩ := h₂
  have hΨ : IsLeadingScaledAuto 1 (Φ₁.trans Φ₂) := by
    simpa using (((polynomial_action.base2 R).2 1).2 Φ₁ hΦ₁).2.1 1 Φ₂ hΦ₂
  have hiso : C.ring.map ((Φ₁.trans Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = C₂.ring := by
    rw [← hr₂, ← hr₁, Subalgebra.map_map]
    rfl
  have hCOne3 : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((hSeriesAux2 R g C hg hs hC).1 C.order_nonpos_and_gap_encard_eq b C₁ ⟨hNonneg6, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩).1
  have hCTwoSingle : C₂.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((hSeriesAux2 R g C₁ hg hs hC₁).1 C.order_nonpos_and_gap_encard_eq β C₂ ⟨hBeta, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩).1
  obtain ⟨b', hb', hbPrimeSpec2⟩ := (hSeriesAux2 R g C hg hs hC).2 C₂ (Φ₁.trans Φ₂) hC₂ ⟨hΨ, hiso⟩ hCTwoSingle
  rw [hg₂] at hb'
  refine ⟨b', hb', fun h => ?_⟩
  by_cases hh : h.1 ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hb'.1 h hh, hNonneg6 h hh, sub_zero]
    exact I.zero_mem
  have key : C₁.subst_computed_inputs β = Φ₁ (C.subst_computed_inputs b') := by
    apply Φ₂.injective
    rw [hf₂, ← hbPrimeSpec2]
    rfl
  have hdiff : C.subst_computed_inputs b' - C.subst_computed_inputs b = ∑ h', β h' • Φ₁.symm (C₁.f h') := by
    apply Φ₁.injective
    rw [map_sub, ← key, map_sum, SaturatedFiltration.subst_computed_inputs, hCOne3, ← hf₁]
    simp only [algEquiv_smul, AlgEquiv.apply_symm_apply]
    abel
  have hcoeff := congrArg (fun y : R⸨X⸩ => y.coeff (-(h.1 : ℤ))) hdiff
  simp only [HahnSeries.coeff_sub, shift_coeff_eq_parameter C hC _ h hh, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul] at hcoeff
  rw [hcoeff]
  exact I.sum_mem fun h' _ => I.mul_mem_right _ (hβ h')

private theorem normalization_map_of_errors_vanish (polynomial_action : FiltrationProperties) (hSeriesAux2 : NormalizedBasisChangeProperties) {R' : Type} [CommRing R']
    (C C₁ : SaturatedFiltration R g) (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.IsStandard) (b : Fin (2 * g) → R)
    (h₁ : C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b C₁) (hJac : IsUnit C₁.base_scale_input) (ρ : R →+* R')
    (hVPrimeSq : ∀ h < 2 * g, h ∉ C.order_nonpos_and_gap_encard_eq → ρ (C₁.residualTerm h) = 0) :
    (C.map ρ).IsGlobalSection C.order_nonpos_and_gap_encard_eq (ρ ∘ b) (C₁.map ρ) := by
  have hl := (hSeriesAux2 R g C hg hs hC).1 C.order_nonpos_and_gap_encard_eq b C₁ h₁
  refine ⟨hl.2.2 R' ρ, ⟨?_, fun h hh hGapLe => ?_⟩, ?_⟩
  · change (C₁.f (2 * g)).map ρ = _
    rw [hl.1]
    ext n
    simp [HahnSeries.coeff_single]
  · change (C₁.map ρ).residualTerm h = 0
    rw [top_coeff_map]
    exact hVPrimeSq h hh (h₁.2.2.1 ▸ hGapLe)
  · rw [((polynomial_action.hReduce R g C₁ h₁.2.1).2.2.2.2.2.1 R' ρ).2.1]
    exact hJac.map ρ

private theorem map_single_unit_coeff {R' : Type} [CommRing R'] (ρ : R →+* R') (a : ℤ) :
    (single a (1 : R)).map ρ = single a (1 : R') := by
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem lift_residue_normalized_change (polynomial_action : FiltrationProperties) (hSeriesAux2 : NormalizedBasisChangeProperties) {O : Type} [CommRing O]
    [IsLocalRing O] (C : SaturatedFiltration O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.IsStandard)
    (b : Fin (2 * g) → O) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0) (D : SaturatedFiltration (ResidueField O) g)
    (hD : (C.map (residue O)).IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq (residue O ∘ b) D) :
    ∃ C₁, C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b C₁ ∧ C₁.map (residue O) = D := by
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have hOneLeK : (C.map (residue O)).IsStandard :=
    ((polynomial_action.hReduce O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  have hcell : IsGapSet g C.order_nonpos_and_gap_encard_eq := ⟨hC.card, hC.range⟩
  obtain ⟨Φ, ⟨hPhiCont, hImageY⟩, -⟩ := polynomial_action.root O (2 * g) (C.subst_computed_inputs b) (by omega) (is_unit_two_mul_genus_of_small2 hg hs)
    (is_monic_pole_subst_computed_inputs4 C hC b)
  obtain ⟨Φ', hPhiPrime2, hPhiCompat4⟩ := (((polynomial_action.base2 O).2 1).2 Φ hPhiCont).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at hPhiPrime2
  obtain ⟨-, hDSpec, hKey, Ψ, hΨ, hPsiSpec14⟩ := hD
  have hPhiSingle : Φ' ((C.map (residue O)).subst_computed_inputs (residue O ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← map_shift3, hPhiCompat4, hImageY, map_single_unit_coeff]
  have hPhiPsi : Φ' = Ψ := by
    obtain ⟨Θ, -, hΘ⟩ := polynomial_action.root (ResidueField O) (2 * g) ((C.map (residue O)).subst_computed_inputs (residue O ∘ b))
      (by omega) (is_unit_two_mul_genus_of_small2 hg hsk) (is_monic_pole_subst_computed_inputs4 _ hOneLeK _)
    rw [hΘ Φ' ⟨hPhiPrime2, hPhiSingle⟩, hΘ Ψ ⟨hΨ.1, hPsiSpec14⟩]
  have hk : IsUnit ((C.map (residue O)).gapMinorDet Ψ C.order_nonpos_and_gap_encard_eq) :=
    (polynomial_action.move (ResidueField O) g (C.map (residue O)) 1 Ψ C.order_nonpos_and_gap_encard_eq hOneLeK hΨ.1 hcell).mpr ⟨D, hDSpec, hKey, hΨ⟩
  rw [← hPhiPsi, gap_minor_det_map C (residue O) Φ Φ' hPhiCompat4] at hk
  have hunit : IsUnit (C.gapMinorDet Φ C.order_nonpos_and_gap_encard_eq) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk.ne_zero
  obtain ⟨C₁, hCOneStandard, hLevelsEq, hSat2⟩ := (polynomial_action.move O g C 1 Φ C.order_nonpos_and_gap_encard_eq hC hPhiCont hcell).mp hunit
  have hMove5 : C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b C₁ := ⟨hb, hCOneStandard, hLevelsEq, Φ, hSat2, hImageY⟩
  refine ⟨C₁, hMove5, ?_⟩
  have hMapEq12 := ((hSeriesAux2 O g C hg hs hC).1 C.order_nonpos_and_gap_encard_eq b C₁ hMove5).2.2 (ResidueField O) (residue O)
  exact ((hSeriesAux2 (ResidueField O) g (C.map (residue O)) hg hsk hOneLeK).1 C.order_nonpos_and_gap_encard_eq (residue O ∘ b) D
    ⟨fun h hh => by simp [hb h hh], hDSpec, hKey, Ψ, hΨ, hPsiSpec14⟩).2.1 _ hMapEq12

private theorem exists_normalization_lift_succ (polynomial_action : FiltrationProperties) (hSeriesAux2 : NormalizedBasisChangeProperties) (normalization3 : FirstOrderNormalizationLift) {O : Type}
    [CommRing O] [IsLocalRing O] (C C₁ : SaturatedFiltration O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.IsStandard)
    (b : Fin (2 * g) → O) (h₁ : C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b C₁) (hJac : IsUnit C₁.base_scale_input) (n : ℕ)
    (hVPrimeSq : ∀ h < 2 * g, h ∉ C.order_nonpos_and_gap_encard_eq → C₁.residualTerm h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ b' C₂, C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b' C₂ ∧ IsUnit C₂.base_scale_input ∧
      (∀ h < 2 * g, h ∉ C.order_nonpos_and_gap_encard_eq → C₂.residualTerm h ∈ maximalIdeal O ^ (n + 2)) ∧
      ∀ h, b' h - b h ∈ maximalIdeal O ^ (n + 1) := by
  have hCOneStandard : C₁.IsStandard := h₁.2.1
  have hData3 : C₁.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq := h₁.2.2.1
  have hf : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((hSeriesAux2 O g C hg hs hC).1 C.order_nonpos_and_gap_encard_eq b C₁ h₁).1
  set I := maximalIdeal O ^ (n + 1) with hI
  have hLeJacobson : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Ideal.pow_le_self (by omega)
  let M : Matrix {h : Fin (2 * g) // h.1 ∉ C₁.order_nonpos_and_gap_encard_eq} {h : Fin (2 * g) // h.1 ∉ C₁.order_nonpos_and_gap_encard_eq} O :=
    Matrix.of fun h h' => C₁.partner_orientation_spec C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
      LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h.1)))
  have hM : IsUnit M.det := hJac
  let e : {h : Fin (2 * g) // h.1 ∉ C₁.order_nonpos_and_gap_encard_eq} → O := fun h => -((2 * g : ℕ) : O) * C₁.residualTerm h.1
  have he : ∀ h, e h ∈ I := fun h => I.mul_mem_left _ (hVPrimeSq h.1.1 h.1.2 (hData3 ▸ h.2))
  let β' := Matrix.mulVec M⁻¹ e
  have hMulVec6 : Matrix.mulVec M β' = e := by
    simp only [β', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  let β : Fin (2 * g) → O := fun h => if hh : h.1 ∉ C₁.order_nonpos_and_gap_encard_eq then β' ⟨h, hh⟩ else 0
  have hBetaMem3 : ∀ h, β h ∈ I := by
    intro h
    by_cases hh : h.1 ∉ C₁.order_nonpos_and_gap_encard_eq
    · simp only [β, hh, β', Matrix.mulVec, dotProduct]
      exact I.sum_mem fun j _ => I.mul_mem_left _ (he j)
    · simp only [β, hh, ↓reduceDIte]
      exact I.zero_mem
  have hBetaZero : ∀ h : Fin (2 * g), h.1 ∈ C₁.order_nonpos_and_gap_encard_eq → β h = 0 := by
    intro h hh
    simp [β, hh]
  obtain ⟨C₂, hS, hcong, hnew⟩ := normalization3 O g C₁ I β hg hs hCOneStandard hf hLeJacobson hBetaMem3 hBetaZero
  have hLevelsMatch : C₂.order_nonpos_and_gap_encard_eq = C₁.order_nonpos_and_gap_encard_eq := hS.2.2.1
  have hCTwoStandard : C₂.IsStandard := hS.2.1
  obtain ⟨b', hb', hdiff⟩ := compose_normalized_changes_mod_ideal polynomial_action hSeriesAux2 C C₁ C₂ hg hs hC b β h₁ (hData3 ▸ hS) I hBetaMem3
  refine ⟨b', C₂, hb', ?_, ?_, hdiff⟩
  · have hMapEq12 : C₂.map (residue O) = C₁.map (residue O) := by
      unfold SaturatedFiltration.map
      congr 1
      funext j
      ext w
      simp only [HahnSeries.map_coeff]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      have := hcong j (w + j)
      simp only [SaturatedFiltration.c, add_sub_cancel_right] at this
      exact Ideal.pow_le_self (by omega) this
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,
      ← ((polynomial_action.hReduce O g C₂ hCTwoStandard).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1, hMapEq12,
      ((polynomial_action.hReduce O g C₁ hCOneStandard).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1,
      IsLocalRing.residue_ne_zero_iff_isUnit]
    exact hJac
  · intro h hh hGapLe
    have hNotMemLevels : h ∉ C₁.order_nonpos_and_gap_encard_eq := hData3 ▸ hGapLe
    have key := hnew h hh
    have hsum : ∑ h' : Fin (2 * g), β h' * C₁.partner_orientation_spec C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
        LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = e ⟨⟨h, hh⟩, hNotMemLevels⟩ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun h' : Fin (2 * g) => h'.1 ∉ C₁.order_nonpos_and_gap_encard_eq)]
      have h0 : ∑ h' : {h' : Fin (2 * g) // ¬ h'.1 ∉ C₁.order_nonpos_and_gap_encard_eq}, β h'.1 * C₁.partner_orientation_spec C₁.top
          (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1.1 * LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = 0 :=
        Finset.sum_eq_zero fun h' _ => by rw [hBetaZero h'.1 (not_not.mp h'.2), zero_mul]
      rw [h0, add_zero, ← hMulVec6]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [β, h'.2, not_false_eq_true, ↓reduceDIte, Subtype.coe_eta]
      rw [mul_comm]
    rw [hsum] at key
    have h2 : ((2 * g : ℕ) : O) * C₂.residualTerm h ∈ I ^ 2 := by
      have : ((2 * g : ℕ) : O) * C₂.residualTerm h =
          ((2 * g : ℕ) : O) * (C₂.residualTerm h - C₁.residualTerm h) - e ⟨⟨h, hh⟩, hNotMemLevels⟩ := by
        simp only [e]; ring
      rw [this]; exact key
    obtain ⟨u, hu⟩ := is_unit_two_mul_genus_of_small2 hg hs
    have h3 : C₂.residualTerm h ∈ I ^ 2 := by
      have := (I ^ 2).mul_mem_left (↑u⁻¹ : O) h2
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
    rw [hI, ← pow_mul] at h3
    exact Ideal.pow_le_pow_right (by omega) h3

private theorem exists_limit_mod_maximal_ideal_pow {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {ι : Type}
    (b : ℕ → ι → O) (hb : ∀ n h, b (n + 1) h - b n h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ L : ι → O, ∀ n h, b n h - L h ∈ maximalIdeal O ^ n := by
  have hCauchy2 : ∀ h {m n : ℕ}, m ≤ n → b m h - b n h ∈ maximalIdeal O ^ m := by
    intro h m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (maximalIdeal O ^ m).sub_mem ih (Ideal.pow_le_pow_right (by omega) (hb n h))
      convert this using 1
      abel
  have hL : ∀ h, ∃ L : O, ∀ n, b n h - L ∈ maximalIdeal O ^ n := by
    intro h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) inferInstance (f := fun n => b n h)
      (fun hmn => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact hCauchy2 h hmn)
    exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this⟩
  choose L hL using hL
  exact ⟨L, fun n h => hL h n⟩

private theorem eval_quotient_eq_quotient_eval {σ : Type} (I : Ideal R) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ (Ideal.Quotient.mk I) (Ideal.Quotient.mk I ∘ x) p =
      Ideal.Quotient.mk I (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem eval_sub_mem_of_sub_mem {σ : Type} (I : Ideal R) (x y : σ → R) (hxy : ∀ i, x i - y i ∈ I)
    (p : MvPolynomial σ R) : MvPolynomial.eval x p - MvPolynomial.eval y p ∈ I := by
  rw [← Ideal.Quotient.eq, ← eval_quotient_eq_quotient_eval, ← eval_quotient_eq_quotient_eval]
  congr 1
  funext i
  exact Ideal.Quotient.eq.mpr (hxy i)

theorem complete_local_normalization_lift : CompleteLiftFromFirstOrderLift := by
  intro polynomial_action hSeriesAux2 hSeriesEstimates normalization3 normalForm O _ _ _ g C hg hs hC hExact
  set m := maximalIdeal O with hm
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have hOneLeK : (C.map (residue O)).IsStandard :=
    ((polynomial_action.hReduce O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨-, ⟨b₀, D, ⟨hD, hSumBound7, hDiffAux2⟩, -⟩, -⟩ := normalForm (ResidueField O) g (C.map (residue O)) hg hsk hOneLeK hExact
  choose lift hlift using IsLocalRing.residue_surjective (R := O)
  let b : Fin (2 * g) → O := fun h => if h.1 ∈ C.order_nonpos_and_gap_encard_eq then 0 else lift (b₀ h)
  have hb : ∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0 := fun h hh => by simp [b, hh]
  have hSumBound : residue O ∘ b = b₀ := by
    funext h
    by_cases hh : h.1 ∈ C.order_nonpos_and_gap_encard_eq
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, map_zero]
      exact (hD.1 h hh).symm
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, hlift]
  rw [← hSumBound] at hD
  obtain ⟨C₁, hC₁, hLeC1MulD⟩ := lift_residue_normalized_change polynomial_action hSeriesAux2 C hg hs hC b hb D hD
  have hCOneUnit : IsUnit C₁.base_scale_input := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := ((polynomial_action.hReduce O g C₁ hC₁.2.1).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1
    rw [← this, hLeC1MulD]
    exact hDiffAux2.ne_zero
  have hCoeffMemPow : ∀ h < 2 * g, h ∉ C.order_nonpos_and_gap_encard_eq → C₁.residualTerm h ∈ m ^ (0 + 1) := by
    intro h hh hGapLe
    rw [zero_add, pow_one, hm, ← IsLocalRing.residue_eq_zero_iff, ← top_coeff_map, hLeC1MulD]
    exact hSumBound7.2 h hh (hD.2.2.1 ▸ hGapLe)
  let Good : ℕ → (Fin (2 * g) → O) × SaturatedFiltration O g → Prop := fun n p =>
    C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq p.1 p.2 ∧ IsUnit p.2.base_scale_input ∧ ∀ h < 2 * g, h ∉ C.order_nonpos_and_gap_encard_eq → p.2.residualTerm h ∈ m ^ (n + 1)
  have step : ∀ n p, Good n p → ∃ q, Good (n + 1) q ∧ ∀ h, q.1 h - p.1 h ∈ m ^ (n + 1) := by
    rintro n ⟨b', C'⟩ ⟨h₁, hj, he⟩
    obtain ⟨b'', C'', h₂, hj₂, he₂, hd⟩ := exists_normalization_lift_succ polynomial_action hSeriesAux2 normalization3 C C' hg hs hC b' h₁ hj n he
    exact ⟨(b'', C''), ⟨h₂, hj₂, he₂⟩, hd⟩
  choose next hnext hdiff using step
  let seq : (n : ℕ) → {p // Good n p} := fun n =>
    Nat.rec ⟨(b, C₁), hC₁, hCOneUnit, hCoeffMemPow⟩ (fun n p => ⟨next n p.1 p.2, hnext n p.1 p.2⟩) n
  have hseq : ∀ n h, (seq (n + 1)).1.1 h - (seq n).1.1 h ∈ m ^ (n + 1) :=
    fun n h => hdiff n (seq n).1 (seq n).2 h
  obtain ⟨L, hL⟩ := exists_limit_mod_maximal_ideal_pow (fun n => (seq n).1.1) hseq
  obtain ⟨P, μ, hrep⟩ := hSeriesEstimates O g C C.order_nonpos_and_gap_encard_eq hg hs hC
  have hCongr3 : ∀ n, IsUnit (MvPolynomial.eval (seq n).1.1 μ) ∧
      ∀ i, MvPolynomial.eval (seq n).1.1 (P i) ∈ m ^ (n + 1) := by
    intro n
    obtain ⟨hS, hU, hE⟩ := (seq n).2
    have hle : m ^ (n + 1) ≤ m := Ideal.pow_le_self (by omega)
    have hNonzero : m ^ (n + 1) ≠ ⊤ := fun htop => (maximalIdeal.isMaximal O).ne_top (top_le_iff.mp (htop ▸ hle))
    have : Nontrivial (O ⧸ m ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr hNonzero
    have hSolution := normalization_map_of_errors_vanish polynomial_action hSeriesAux2 C (seq n).1.2 hg hs hC (seq n).1.1 hS hU
      (Ideal.Quotient.mk (m ^ (n + 1))) (fun h hh hGapLe => Ideal.Quotient.eq_zero_iff_mem.mpr (hE h hh hGapLe))
    obtain ⟨hunit, hZeroTerm⟩ := (hrep (O ⧸ m ^ (n + 1)) (Ideal.Quotient.mk (m ^ (n + 1)))
      (Ideal.Quotient.mk (m ^ (n + 1)) ∘ (seq n).1.1)).mp ⟨_, hSolution⟩
    simp only [eval_quotient_eq_quotient_eval] at hunit hZeroTerm
    refine ⟨?_, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (hZeroTerm i)⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := (hunit.map (Ideal.Quotient.factor hle)).ne_zero
    rwa [Ideal.Quotient.factor_mk] at this
  have hEvalUnit : IsUnit (MvPolynomial.eval L μ) := by
    have h1 := eval_sub_mem_of_sub_mem m (seq 1).1.1 L (fun h => by have := hL 1 h; rwa [pow_one] at this) μ
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
    rw [← h1, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact (hCongr3 1).1
  have hEvalZero25 : ∀ i, MvPolynomial.eval L (P i) = 0 := by
    intro i
    apply IsHausdorff.haus (I := m) inferInstance
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 := eval_sub_mem_of_sub_mem (m ^ n) ((seq n).1.1) L (hL n) (P i)
    have h2 := Ideal.pow_le_pow_right (I := m) (Nat.le_succ n) ((hCongr3 n).2 i)
    have h3 := (m ^ n).sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨C', hC'⟩ := (hrep O (RingHom.id O) L).mpr ⟨hEvalUnit, hEvalZero25⟩
  rw [map_id4] at hC'
  exact ⟨L, C', hC'⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
