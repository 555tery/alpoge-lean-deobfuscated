/- Reading edition
Computes the triangular shift of filtration coefficients under a normalized basis change
fixing the gap set when the pole of order 2g is monomial and lower perturbation entries
vanish.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.F.FirstVariationOfLaurentAutomorphisms
import P.GeometricBounds.A.AdmissibleBasisChange

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.NormalizedBasisChangeShift

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_map_of_leading_one {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem basis_coeff_eq_zero_of_lt_neg {C : SaturatedFiltration R g} (hE : C.IsAdmissibleZeta) (j : ℕ) (m : ℤ) (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [SaturatedFiltration.c] using this

private theorem is_unit_nat_cast_of_le_of_small {k : ℕ} (hSmallUnit5 : IsUnit (small g : R)) (hk : 0 < k) (hle : k ≤ (4 * g + 2) ^ 4) :
    IsUnit (k : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hk hle)) hSmallUnit5

theorem normalized_change_coord_shift (hS : FiltrationProperties) {D D' : SaturatedFiltration R g} (hg : 0 < g) (hSmallUnit5 : IsUnit (small g : R))
    (hD : D.IsStandard) (hE : D.IsAdmissibleZeta) (h2g : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (n : ℕ) (hn : 1 ≤ n)
    (β : Fin (2 * g) → R) (hβ : ∀ h : Fin (2 * g), 2 * g - h.1 < n → β h = 0)
    (hD' : D.IsNormalizedBasisChange D.order_nonpos_and_gap_encard_eq β D') (h : Fin (2 * g)) (hh : h.1 ∉ D.order_nonpos_and_gap_encard_eq) :
    (2 * g - h.1 < n → D'.residualTerm h.1 = D.residualTerm h.1) ∧
      (2 * g - h.1 = n → (2 * g : ℕ) * D'.residualTerm h.1 = (2 * g : ℕ) * D.residualTerm h.1 - (D.top + n : ℕ) * β h) := by
  obtain ⟨hBetaZero, hStandardPrime, hData3, Φ, ⟨hΦ, hMulEq⟩, hermitian_pairing_neg_left⟩ := hD'
  have hTwoGUnit : IsUnit ((2 * g : ℕ) : R) :=
    is_unit_nat_cast_of_le_of_small hSmallUnit5 (by omega) (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
  have hAux : ∀ m : ℤ, (Φ (single (-(2 * g : ℕ) : ℤ) 1) - single (-(2 * g : ℕ) : ℤ) 1).coeff m =
      -∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff m := by
    intro m
    have := congrArg (fun y : R⸨X⸩ => y.coeff m) hermitian_pairing_neg_left
    simp only [SaturatedFiltration.subst_computed_inputs, map_add, map_sum, algEquiv_smul, h2g, HahnSeries.coeff_add, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [HahnSeries.coeff_sub]
    linear_combination this
  have hEvalZero : ∀ h' : Fin (2 * g), ∀ m < -(h'.1 : ℤ), (Φ (D.f h')).coeff m = 0 :=
    fun h' m hm => (coeff_map_of_leading_one hΦ (-(h'.1 : ℤ)) _ (basis_coeff_eq_zero_of_lt_neg hE h'.1)).1 m hm
  have hy : ∀ m < -((2 * g : ℕ) : ℤ), (single (-((2 * g : ℕ) : ℤ)) (1 : R)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (by omega)

  set s : R⸨X⸩ := single 1 1 with hsDef2
  have hStep17 : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ m' : ℤ, m' < (m : ℤ) + 1 → (Φ s - s).coeff m' = 0 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro m' hm'
      obtain ⟨h1, h2⟩ := coeff_map_of_leading_one hΦ 1 s (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
      rw [HahnSeries.coeff_sub]
      rcases lt_or_eq_of_le (show m' ≤ 1 by omega) with hlt | rfl
      · rw [h1 m' hlt, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · rw [h2, sub_self]
    | succ m hm1 ih =>
      have ih' := ih (by omega)
      intro m' hm'
      rcases lt_or_eq_of_le (show m' ≤ (m : ℤ) + 1 by omega) with hlt | rfl
      · exact ih' m' hlt
      have hc := (AutomorphismFirstVariation.first_coeff_of_auto_sub_id Φ hΦ m (by exact_mod_cast hm1) ih' _ _ hy).2
      rw [hAux, HahnSeries.coeff_single_same, mul_one] at hc
      have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + m) = 0 := by
        refine Finset.sum_eq_zero fun h' _ => ?_
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          rw [hEvalZero h' _ (by have := h'.2; omega), mul_zero]
      rw [hsum, neg_zero] at hc
      have ha : (Φ s).coeff ((m : ℤ) + 1) = 0 := by
        have h0 : ((2 * g : ℕ) : R) * (Φ s).coeff ((m : ℤ) + 1) = 0 := by
          have := hc.symm
          rw [← hsDef2] at this
          push_cast at this ⊢
          linear_combination -this
        exact (hTwoGUnit.mul_right_eq_zero).mp h0
      rw [HahnSeries.coeff_sub, ha, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

  have hPrimePowLe := hStep17 n hn le_rfl
  have htop : D.top ∈ D.order_nonpos_and_gap_encard_eq := by
    have hNonzero : D.order_nonpos_and_gap_encard_eq.Nonempty := Finset.card_pos.mp (by rw [hD.card]; exact hg)
    obtain ⟨i, hi, his2⟩ := Finset.exists_mem_eq_sup D.order_nonpos_and_gap_encard_eq hNonzero id
    unfold SaturatedFiltration.top
    rw [his2]
    exact hi
  have hle : ∀ i ∈ D.order_nonpos_and_gap_encard_eq, i ≤ D.top := fun i hi => Finset.le_sup (f := id) hi
  have hWeightSpan : D'.top = D.top := by unfold SaturatedFiltration.top; rw [hData3]
  have hhAux := h.2
  set J := D.top + 2 * g - h.1 with hJDef3
  have hJNotMem3 : J ∉ D.order_nonpos_and_gap_encard_eq := fun hIndexJ => by have := hle J hIndexJ; omega
  have hEPrime : D'.IsAdmissibleZeta := AdmissibleBasisChange.admissible_zeta_of_equivariant_basis_changes hS hD hE hStandardPrime hData3 ⟨hΦ, hMulEq⟩
  have hImageMem18 : Φ (D.f J) ∈ D'.ring := by
    rw [← hMulEq]
    exact Subalgebra.mem_map.mpr ⟨D.f J, Algebra.subset_adjoin ⟨J, rfl⟩, rfl⟩
  have hFRel : (D.f J).coeff (-(J : ℤ)) = 1 := by
    have := hD.coeffSingle J hJNotMem3 J hJNotMem3
    simpa using this
  obtain ⟨hMapOrder, hJComparison⟩ := coeff_map_of_leading_one hΦ (-(J : ℤ)) (D.f J) (basis_coeff_eq_zero_of_lt_neg hE J)
  rw [hFRel] at hJComparison
  have hδ := AutomorphismFirstVariation.first_coeff_of_auto_sub_id Φ hΦ n (by exact_mod_cast hn) hPrimePowLe (-(J : ℤ)) (D.f J) (basis_coeff_eq_zero_of_lt_neg hE J)
  simp only [← hsDef2] at hδ
  have hExp : 2 * g - h.1 ≤ n → (Φ (D.f J)).coeff (-(D.top : ℤ)) = D'.residualTerm h.1 := by
    intro hw
    have hb := ((hS.hReduce R g D' hStandardPrime).1 (Φ (D.f J))).mp hImageMem18
    have hsupp : Function.support (fun l : ℕ => (Φ (D.f J)).coeff (-(l : ℤ)) • D'.f l) ⊆
        ↑(Finset.range (J + 1)) := by
      intro l hl
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hl
      simp only
      rw [hMapOrder _ (by omega), zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hb
    have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-(D.top : ℤ))) hb
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at hc
    rw [hc, Finset.sum_eq_single J]
    · rw [hJComparison, one_mul]
      simp only [SaturatedFiltration.residualTerm, hWeightSpan]
      rfl
    · intro l hl hLamJ
      have hlBound2 : l < J := by simp only [Finset.mem_range] at hl; omega
      by_cases hlg : l ∈ D.order_nonpos_and_gap_encard_eq
      · rw [hStandardPrime.zero l (hData3 ▸ hlg), HahnSeries.coeff_zero, mul_zero]
      by_cases hlt : l < D.top
      · rw [basis_coeff_eq_zero_of_lt_neg hEPrime l _ (by omega), mul_zero]
      have hlt' : D.top < l := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h' | h'
        · exact h'
        · exact absurd (h' ▸ htop) hlg
      have h1 : (Φ (D.f J)).coeff (-(l : ℤ)) = (D.f J).coeff (-(l : ℤ)) := by
        have := hδ.1 (-(l : ℤ)) (by omega)
        rw [HahnSeries.coeff_sub] at this
        exact sub_eq_zero.mp this
      rw [h1, hD.coeffSingle J hJNotMem3 l hlg]
      simp [show l ≠ J by omega]
    · intro hJEq5
      simp at hJEq5
  have hCoeffDecomp : (Φ (D.f J)).coeff (-(D.top : ℤ)) = D.residualTerm h.1 + (Φ (D.f J) - D.f J).coeff (-(D.top : ℤ)) := by
    rw [HahnSeries.coeff_sub, SaturatedFiltration.residualTerm]
    ring
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · rw [← hExp (by omega), hCoeffDecomp, hδ.1 _ (by omega), add_zero]
  have ha : ((2 * g : ℕ) : R) * (Φ s).coeff ((n : ℤ) + 1) = β h := by
    have hc := (AutomorphismFirstVariation.first_coeff_of_auto_sub_id Φ hΦ n (by exact_mod_cast hn) hPrimePowLe _ _ hy).2
    rw [hAux, HahnSeries.coeff_single_same, mul_one] at hc
    have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + n) = β h := by
      rw [Finset.sum_eq_single h]
      · have he : -((2 * g : ℕ) : ℤ) + n = -(h.1 : ℤ) := by omega
        rw [he, (coeff_map_of_leading_one hΦ _ _ (basis_coeff_eq_zero_of_lt_neg hE h.1)).2,         hD.coeffSingle h.1 hh h.1 hh]
        simp
      · intro h' _ hNonzero
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          have hne' : h'.1 ≠ h.1 := fun e => hNonzero (Fin.ext e)
          have := h'.2
          rw [hEvalZero h' _ (by omega), mul_zero]
      · intro habs
        exact absurd (Finset.mem_univ h) habs
    rw [hsum, ← hsDef2] at hc
    push_cast at hc ⊢
    linear_combination hc
  have hNotConstant : J = D.top + n := by omega
  rw [← hExp (by omega), hCoeffDecomp, show -(D.top : ℤ) = -(J : ℤ) + (n : ℤ) by omega, hδ.2, hFRel, ← ha, hNotConstant]
  push_cast
  ring

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.NormalizedBasisChangeShift
