/- Reading edition
Computes leading terms of shifted products of basis elements with derivatives of basis
elements to prove that the associated filtration scalar is a unit for admissible standard
filtrations when small g is invertible.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.AdmissibleDerivativeUnit

open ArithmeticCore.MilnorWood2.Genus2

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_mul_of_low_order (y z : R⸨X⸩) (a b : ℤ) (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have hya : ∀ m, y.coeff m ≠ 0 → a ≤ m := fun m hm => by
    by_contra h; exact hm (hy m (lt_of_not_ge h))
  have hzb : ∀ m, z.coeff m ≠ 0 → b ≤ m := fun m hm => by
    by_contra h; exact hm (hz m (lt_of_not_ge h))
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    have h1 := hya _ hij.1
    have h2 := hzb _ hij.2.1
    omega
  · rw [HahnSeries.coeff_mul]
    by_cases hab : y.coeff a * z.coeff b = 0
    · rw [hab]
      refine Finset.sum_eq_zero fun ij hij => ?_
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
      have h1 := hya _ hij.1
      have h2 := hzb _ hij.2.1
      have e1 : ij.1 = a := by omega
      have e2 : ij.2 = b := by omega
      rw [e1, e2, hab]
    · rw [Finset.sum_eq_single (a, b)]
      · intro ij hij hNonzero
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
        have h1 := hya _ hij.1
        have h2 := hzb _ hij.2.1
        exact absurd (Prod.ext (by omega) (by omega)) hNonzero
      · intro hn
        exfalso; apply hn
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support]
        exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab, trivial⟩

private theorem coeff_derivative9 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]


private theorem coeff_f_eq_zero_of_lt_neg {C : SaturatedFiltration R g} (hE : C.IsAdmissibleZeta) (l : ℕ) {m : ℤ} (hm : m < -(l : ℤ)) :
    (C.f l).coeff m = 0 := by
  have := hE l (m + l) (by omega)
  simpa [SaturatedFiltration.c] using this

private theorem top_mem_gaps {C : SaturatedFiltration R g} (hC : C.IsStandard) (hg : 0 < g) : C.top ∈ C.order_nonpos_and_gap_encard_eq := by
  have hNonzero : C.order_nonpos_and_gap_encard_eq.Nonempty := Finset.card_pos.mp (by rw [hC.card]; exact hg)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup C.order_nonpos_and_gap_encard_eq hNonzero id
  rw [SaturatedFiltration.top, he]
  exact hi

private theorem gap_le_top {C : SaturatedFiltration R g} {i : ℕ} (hi : i ∈ C.order_nonpos_and_gap_encard_eq) : i ≤ C.top :=
  Finset.le_sup (f := id) hi

private theorem deriv_prod_leading_coeff {C : SaturatedFiltration R g} (hC : C.IsStandard) (hE : C.IsAdmissibleZeta) {h h' : ℕ} (hh : h < 2 * g) :
    (∀ m < (h : ℤ) - h' - C.top, (single (2 * g + 1 : ℤ) 1 * C.f h' *
      LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff m = 0) ∧
    (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
      ((h : ℤ) - h' - C.top) = -(((C.top + 2 * g - h : ℕ) : ℤ) : R) * (C.f h').coeff (-(h' : ℤ)) := by
  set J := C.top + 2 * g - h with hIndexJ
  have hJ7 : (J : ℤ) = C.top + 2 * g - h := by rw [hIndexJ]; push_cast [show h ≤ C.top + 2 * g by omega]; ring
  have hJNotMem3 : J ∉ C.order_nonpos_and_gap_encard_eq := fun hmem => by have := gap_le_top hmem; omega
  have hs : ∀ m < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
    simp [ne_of_lt hm]
  have hf : ∀ m < -(h' : ℤ), (C.f h').coeff m = 0 := fun m hm => coeff_f_eq_zero_of_lt_neg hE h' hm
  have hd : ∀ m < -(J : ℤ) - 1, (LaurentSeries.derivative R (C.f J)).coeff m = 0 := fun m hm => by
    rw [coeff_derivative9, coeff_f_eq_zero_of_lt_neg hE J (by omega), mul_zero]
  have hdNonneg : (LaurentSeries.derivative R (C.f J)).coeff (-(J : ℤ) - 1) = -((J : ℤ) : R) := by
    rw [coeff_derivative9, show -(J : ℤ) - 1 + 1 = -(J : ℤ) by ring, hC.coeffSingle J hJNotMem3 J hJNotMem3]
    simp
  obtain ⟨h1, hFirst⟩ := coeff_mul_of_low_order _ _ _ _ hs hf
  obtain ⟨h2, h2'⟩ := coeff_mul_of_low_order _ _ _ _ h1 hd
  have he : (2 * g + 1 : ℤ) + -(h' : ℤ) + (-(J : ℤ) - 1) = (h : ℤ) - h' - C.top := by omega
  rw [he] at h2 h2'
  refine ⟨h2, ?_⟩
  rw [h2', hFirst, hdNonneg]
  simp
  ring

private theorem deriv_prod_proj_eq_coeff {C : SaturatedFiltration R g} (hC : C.IsStandard) (hE : C.IsAdmissibleZeta) (hg : 0 < g) {h h' : ℕ}
    (hh : h < 2 * g) (hle : h' ≤ h) :
    C.partner_orientation_spec C.top (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) =
      (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
        (-(C.top : ℤ)) := by
  rw [SaturatedFiltration.partner_orientation_spec, sub_eq_self]
  refine (finsum_congr fun l => ?_).trans finsum_zero
  rcases lt_trichotomy l C.top with hl | hl | hl
  · rw [coeff_f_eq_zero_of_lt_neg hE l (by omega), mul_zero]
  · rw [hl, hC.zero _ (top_mem_gaps hC hg)]
    simp
  · rw [(deriv_prod_leading_coeff hC hE hh).1 _ (by omega), zero_mul]

theorem admissible_invariant_isUnit {C : SaturatedFiltration R g} (hg : 0 < g) (hSmallUnit5 : IsUnit (small g : R)) (hC : C.IsStandard) (hE : C.IsAdmissibleZeta) :
    IsUnit C.base_scale_input := by
  rw [SaturatedFiltration.base_scale_input, Matrix.det_of_isUpperTriangular]
  · rw [IsUnit.prod_univ_iff]
    intro i
    rw [Matrix.of_apply, deriv_prod_proj_eq_coeff hC hE hg i.1.2 le_rfl]
    have h2 := (deriv_prod_leading_coeff (C := C) (h' := i.1.1) hC hE i.1.2).2
    rw [show (i.1.1 : ℤ) - i.1.1 - C.top = -(C.top : ℤ) by ring] at h2
    rw [h2, hC.coeffSingle _ i.2 _ i.2]
    simp only [↓reduceIte, mul_one, Int.cast_natCast]
    refine IsUnit.neg (isUnit_of_dvd_unit ?_ hSmallUnit5)
    exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
      have := gap_le_top (top_mem_gaps hC hg); have := hC.range _ (top_mem_gaps hC hg)
      calc C.top + 2 * g - i.1.1 ≤ 4 * g + 2 := by omega
        _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))
  · intro i j hij
    change j < i at hij
    rw [Matrix.of_apply, deriv_prod_proj_eq_coeff hC hE hg i.1.2 (le_of_lt hij)]
    exact (deriv_prod_leading_coeff hC hE i.1.2).1 _ (by have : (j.1.1 : ℤ) < i.1.1 := (by exact_mod_cast hij); omega)

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.AdmissibleDerivativeUnit
