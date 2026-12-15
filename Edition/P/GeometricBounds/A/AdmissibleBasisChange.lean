/- Reading edition
Proves that leading-scale-one automorphisms have unit gap minor determinant, constructs
normalized same-gap basis changes for admissible standard filtrations, and shows same-gap
equivariant basis changes preserve admissibility.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.AdmissibleBasisChange

variable {R : Type} [CommRing R] {g : ℕ}

theorem admissible_coeff_eq_zero_of_lt {C : SaturatedFiltration R g} (hE : C.IsAdmissibleZeta) (j : ℕ) {m : ℤ} (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [SaturatedFiltration.c] using this

theorem is_monic_pole_f_of_nongap {C : SaturatedFiltration R g} (hC : C.IsStandard) (hE : C.IsAdmissibleZeta) {j : ℕ} (hj : j ∉ C.order_nonpos_and_gap_encard_eq) :
    IsMonicPole j (C.f j) :=
  ⟨by simpa using hC.coeffSingle j hj j hj, fun _ hm => admissible_coeff_eq_zero_of_lt hE j hm⟩

theorem coeff_preserved_by_leading_scaled_auto_one {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) {n : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < n, y.coeff m = 0) : (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = y.coeff n := by
  obtain ⟨h1, h2⟩ := hΦ n y hy
  exact ⟨h1, by simpa using h2⟩

private theorem infinite_nongaps (C : SaturatedFiltration R g) : (Set.ofPred (· ∉ C.order_nonpos_and_gap_encard_eq)).Infinite := by
  have : Set.ofPred (· ∉ C.order_nonpos_and_gap_encard_eq) = ((C.order_nonpos_and_gap_encard_eq : Set ℕ))ᶜ := rfl
  rw [this]
  exact C.order_nonpos_and_gap_encard_eq.finite_toSet.infinite_compl

theorem gapMinorDet_isUnit_of_scale_one {C : SaturatedFiltration R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.IsStandard) (hE : C.IsAdmissibleZeta) (hΦ : IsLeadingScaledAuto 1 Φ) :
    IsUnit (C.gapMinorDet Φ C.order_nonpos_and_gap_encard_eq) := by
  have hinf := infinite_nongaps C
  have hmono := Nat.nth_strictMono hinf
  have hmem := Nat.nth_mem_of_infinite hinf
  unfold SaturatedFiltration.gapMinorDet
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_eq_one fun a _ => ?_]
    · exact isUnit_one
    simp only [Matrix.of_apply]
    have hm := is_monic_pole_f_of_nongap hC hE (hmem a)
    rw [(coeff_preserved_by_leading_scaled_auto_one hΦ hm.2).2, hm.1]
  · intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.of_apply]
    have hm := is_monic_pole_f_of_nongap hC hE (hmem a)
    have := hmono (Fin.lt_def.mp hab')
    exact (coeff_preserved_by_leading_scaled_auto_one hΦ hm.2).1 _ (by omega)

theorem exists_normalized_basis_change (hS : FiltrationProperties) {C : SaturatedFiltration R g} (hg : 0 < g) (hSmallUnit5 : IsUnit (small g : R))
    (hC : C.IsStandard) (hE : C.IsAdmissibleZeta) (b : Fin (2 * g) → R) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0) :
    ∃ C', C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b C' := by
  have h2g : 2 * g ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range _ h).2; omega
  have hunit : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hSmallUnit5
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hsum : ∀ m ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff m = 0 := by
    intro m hm'
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [HahnSeries.coeff_smul, admissible_coeff_eq_zero_of_lt hE h (by have := h.isLt; omega), smul_zero]
  have hm := is_monic_pole_f_of_nongap hC hE h2g
  have hMon : IsMonicPole (2 * g) (C.subst_computed_inputs b) := by
    refine ⟨?_, fun m hm' => ?_⟩
    · simp only [SaturatedFiltration.subst_computed_inputs, HahnSeries.coeff_add, hsum _ le_rfl, hm.1, add_zero]
    · simp only [SaturatedFiltration.subst_computed_inputs, HahnSeries.coeff_add, hsum _ hm'.le, hm.2 m hm', add_zero]
  obtain ⟨Φ, ⟨hΦ, hImageY⟩, -⟩ := hS.root R (2 * g) (C.subst_computed_inputs b) (by omega) hunit hMon
  have hcell : IsGapSet g C.order_nonpos_and_gap_encard_eq := ⟨hC.card, hC.range⟩
  obtain ⟨C', hC', hCornerEq4, hiso⟩ := (hS.move R g C 1 Φ C.order_nonpos_and_gap_encard_eq hC hΦ hcell).mp (gapMinorDet_isUnit_of_scale_one hC hE hΦ)
  exact ⟨C', hb, hC', hCornerEq4, Φ, hiso, hImageY⟩

private theorem finsum_coeff_eq_zero {F : ℕ → R⸨X⸩} {m : ℤ} (h : ∀ l, (F l).coeff m = 0) :
    (∑ᶠ l, F l).coeff m = 0 := by
  by_cases hf : (Function.support F).Finite
  · rw [finsum_eq_sum F hf, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun l _ => h l
  · rw [finsum_of_infinite_support hf]
    rfl

theorem admissible_zeta_of_equivariant_basis_changes (hS : FiltrationProperties) {C C' : SaturatedFiltration R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.IsStandard) (hE : C.IsAdmissibleZeta)
    (hC' : C'.IsStandard) (hCornerEq4 : C'.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq) (hΦ : C.EquivariantBasisChanges C' 1 Φ) : C'.IsAdmissibleZeta := by
  intro j w hw
  by_cases hj : j ∈ C'.order_nonpos_and_gap_encard_eq
  · simp [SaturatedFiltration.c, hC'.zero j hj]
  have hmem : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hΦ.2] at hmem
  obtain ⟨z, hz, hzf⟩ := Subalgebra.mem_map.mp hmem
  have hPhiZ : Φ z = C'.f j := hzf
  have hExp := ((hS.hReduce R g C hC).1 z).mp hz
  have step : ∀ k : ℕ, j < k → (∀ m < -(k : ℤ), z.coeff m = 0) → z.coeff (-(k : ℤ)) = 0 := by
    intro k hjk hQ
    by_cases hk : k ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hExp]
      refine finsum_coeff_eq_zero fun l => ?_
      rw [HahnSeries.coeff_smul]
      rcases lt_trichotomy l k with hlk | rfl | hlk
      · rw [admissible_coeff_eq_zero_of_lt hE l (by omega), smul_zero]
      · rw [hC.zero l hk, HahnSeries.coeff_zero, smul_zero]
      · rw [hQ _ (by omega), zero_smul]
    · have h1 := (coeff_preserved_by_leading_scaled_auto_one hΦ.1 hQ).2
      have hkj : k ≠ j := by omega
      rw [hPhiZ, hC'.coeffSingle j hj k (by rwa [hCornerEq4])] at h1
      simp only [hkj, ↓reduceIte] at h1
      exact h1.symm
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ m < -(K : ℤ), z.coeff m = 0 :=
    ⟨(-z.order).toNat, fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have down : ∀ d k : ℕ, j ≤ k → K ≤ k + d → ∀ m < -(k : ℤ), z.coeff m = 0 := by
    intro d
    induction d with
    | zero => intro k _ hk m hm; exact hK m (by omega)
    | succ d ih =>
      intro k hjk hk m hm
      have hQ := ih (k + 1) (by omega) (by omega)
      by_cases hm' : m < -((k + 1 : ℕ) : ℤ)
      · exact hQ m hm'
      · have : m = -((k + 1 : ℕ) : ℤ) := by omega
        rw [this]
        exact step (k + 1) (by omega) hQ
  have key := down K j le_rfl (by omega)
  show (C'.f j).coeff (w - j) = 0
  rw [← hPhiZ]
  exact (coeff_preserved_by_leading_scaled_auto_one hΦ.1 key).1 _ (by omega)

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.AdmissibleBasisChange
