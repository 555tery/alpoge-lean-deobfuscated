/- Reading edition
Constructs a filtration normal form by composing equivariant basis changes and
successively eliminating designated coefficients at nongap indices below twice the genus.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.F.FirstVariationOfLaurentAutomorphisms
import P.GeometricBounds.A.AdmissibleBasisChange
import P.GeometricBounds.A.AdmissibleDerivativeUnit
import P.GeometricBounds.N.NormalizedBasisChangeShift

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

open AdmissibleBasisChange NormalizedBasisChangeShift

variable {R : Type} [CommRing R] {g : ℕ}

private theorem is_unit_of_le_small_bound2 (hSmallUnit5 : IsUnit (small g : R)) {k : ℕ} (hkReal : 0 < k)
    (hk : k ≤ (4 * g + 2) ^ 4) : IsUnit (k : R) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hkReal hk
  have h2 : (small g : R) = k * c := by
    unfold small
    rw [hc]
    push_cast
    ring
  exact isUnit_of_mul_isUnit_left (h2 ▸ hSmallUnit5)

private theorem top_lt_twice_genus {C : SaturatedFiltration R g} (hg : 0 < g) (hC : C.IsStandard) : C.top < 2 * g := by
  unfold SaturatedFiltration.top
  rw [Finset.sup_lt_iff (by simp; omega)]
  intro i hi
  exact (hC.range i hi).2

private theorem equivariant_basis_changes_trans (hS : FiltrationProperties) {C D E : SaturatedFiltration R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h1 : C.EquivariantBasisChanges D 1 Φ)
    (h2 : D.EquivariantBasisChanges E 1 Ψ) : C.EquivariantBasisChanges E 1 (Φ.trans Ψ) := by
  refine ⟨?_, ?_⟩
  · simpa using (((hS.base2 R).2 1).2 Φ h1.1).2.1 1 Ψ h2.1
  · rw [← h2.2, ← h1.2, Subalgebra.map_map]
    rfl

private theorem is_monic_pole_single_neg2 (k : ℕ) : IsMonicPole k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem exists_normalized_change_vanishing (hS : FiltrationProperties) (hL : NormalizedBasisChangeProperties) {C : SaturatedFiltration R g} (hg : 0 < g)
    (hSmallUnit5 : IsUnit (small g : R)) (hC : C.IsStandard) (hE : C.IsAdmissibleZeta) (n : ℕ) (hn : 1 ≤ n) :
    ∃ b C', C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b C' ∧ C'.IsAdmissibleZeta ∧
      ∀ h : Fin (2 * g), h.1 ∉ C.order_nonpos_and_gap_encard_eq → 2 * g - h.1 < n → C'.residualTerm h.1 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨C', hC'⟩ := exists_normalized_basis_change hS hg hSmallUnit5 hC hE 0 (fun _ _ => rfl)
    obtain ⟨Φ, hΦ, -⟩ := hC'.2.2.2
    exact ⟨0, C', hC', admissible_zeta_of_equivariant_basis_changes hS hC hE hC'.2.1 hC'.2.2.1 hΦ, fun h _ hh => by omega⟩
  | succ n hn ih =>
    obtain ⟨b, D, hSt, hDE, hz⟩ := ih
    by_cases hn2 : 2 * g < n
    · exact ⟨b, D, hSt, hDE, fun h hh hlt => hz h hh (by omega)⟩
    have hDSpec := hSt.2.1
    have hKey := hSt.2.2.1
    obtain ⟨Φ, hΦ, -⟩ := hSt.2.2.2
    have hBoundD : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((hL R g C hg hSmallUnit5 hC).1 _ _ _ hSt).1
    have hDTop : D.top = C.top := by unfold SaturatedFiltration.top; rw [hKey]
    have htop := top_lt_twice_genus hg hC
    have hIndexJ : IsUnit ((D.top + n : ℕ) : R) := by
      refine is_unit_of_le_small_bound2 hSmallUnit5 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine is_unit_of_le_small_bound2 hSmallUnit5 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    let β : Fin (2 * g) → R := fun h =>
      if 2 * g - h.1 = n ∧ h.1 ∉ C.order_nonpos_and_gap_encard_eq then ↑hIndexJ.unit⁻¹ * ((2 * g : ℕ) * D.residualTerm h.1) else 0
    have hBetaAux8 : ∀ h : Fin (2 * g), h.1 ∈ D.order_nonpos_and_gap_encard_eq → β h = 0 := fun h hh => by
      simp only [β, hKey ▸ hh, not_true_eq_false, and_false, ite_false]
    obtain ⟨D', hMapSpec3⟩ := exists_normalized_basis_change hS hg hSmallUnit5 hDSpec hDE β hBetaAux8
    obtain ⟨Ψ, hΨ, -⟩ := hMapSpec3.2.2.2
    have hPairAux12 : C.EquivariantBasisChanges D' 1 (Φ.trans Ψ) := equivariant_basis_changes_trans hS hΦ hΨ
    have hDTwo : D'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
      ((hL R g D hg hSmallUnit5 hDSpec).1 _ _ _ hMapSpec3).1
    have hGapEq : D'.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq := hMapSpec3.2.2.1.trans hKey
    obtain ⟨b', hb', -⟩ := (hL R g C hg hSmallUnit5 hC).2 D' (Φ.trans Ψ) hMapSpec3.2.1 hPairAux12 hDTwo
    refine ⟨b', D', hGapEq ▸ hb', admissible_zeta_of_equivariant_basis_changes hS hC hE hMapSpec3.2.1 hGapEq hPairAux12, fun h hh hlt => ?_⟩
    have hDeltaBound22 : h.1 ∉ D.order_nonpos_and_gap_encard_eq := hKey ▸ hh
    have key := normalized_change_coord_shift hS hg hSmallUnit5 hDSpec hDE hBoundD n hn β (fun h' hlt' => by
      simp only [β]; rw [ite_eq_right_iff]; intro hc; omega) hMapSpec3 h hDeltaBound22
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · rw [key.1 hlt]; exact hz h hh hlt
    · have k2 := key.2 heq
      simp only [β, heq, hh, not_false_eq_true, and_self, ite_true] at k2
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self] at k2
      exact (h2g.mul_right_eq_zero).mp k2

theorem normal_form_from_basis_changes : NormalFormFromBasisChanges := by
  intro hS hL R _ g C hg hSmallUnit5 hC hE
  refine ⟨AdmissibleDerivativeUnit.admissible_invariant_isUnit hg hSmallUnit5 hC hE, ?_, ?_⟩
  · obtain ⟨b, C', hSt, hEPrime, hz⟩ := exists_normalized_change_vanishing hS hL hg hSmallUnit5 hC hE (2 * g + 1) (by omega)
    have hg' := hSt.2.2.1
    refine ⟨b, C', ⟨hSt, ⟨((hL R g C hg hSmallUnit5 hC).1 _ _ _ hSt).1, fun h hh hng => ?_⟩,
      AdmissibleDerivativeUnit.admissible_invariant_isUnit hg hSmallUnit5 hSt.2.1 hEPrime⟩, hEPrime⟩
    exact hz ⟨h, hh⟩ (hg' ▸ hng) (by simp only; omega)
  · intro C' Φ hN hC' hN' hData3 hSat2
    obtain ⟨b, hSt, hImageSpec4⟩ := (hL R g C hg hSmallUnit5 hC).2 C' Φ hC' hSat2 hN'.1
    rw [hData3] at hSt
    have hTopEq6 : C'.top = C.top := by unfold SaturatedFiltration.top; rw [hData3]
    have htop := top_lt_twice_genus hg hC
    have hNonneg6 : ∀ n : ℕ, ∀ h : Fin (2 * g), 2 * g - h.1 < n → b h = 0 := by
      intro n
      induction n with
      | zero => intro h hlt; omega
      | succ n ih =>
        intro h hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact ih h hlt
        by_cases hGapLe : h.1 ∈ C.order_nonpos_and_gap_encard_eq
        · exact hSt.1 h hGapLe
        have hn : 1 ≤ n := by omega
        have k2 := (normalized_change_coord_shift hS hg hSmallUnit5 hC hE hN.1 n hn b ih hSt h hGapLe).2 heq
        have e1 : C.residualTerm h.1 = 0 := hN.2 h.1 h.2 hGapLe
        have e2 : C'.residualTerm h.1 = 0 := hN'.2 h.1 h.2 (hData3 ▸ hGapLe)
        rw [e1, e2, mul_zero, zero_sub, eq_comm, neg_eq_zero] at k2
        have hIndexJ : IsUnit ((C.top + n : ℕ) : R) := by
          refine is_unit_of_le_small_bound2 hSmallUnit5 (by omega) ?_
          have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        exact (hIndexJ.mul_right_eq_zero).mp k2
    have hb : b = 0 := funext fun h => hNonneg6 (2 * g + 1) h (by omega)
    have hermitian_pairing_neg_left : C.subst_computed_inputs b = single (-(2 * g : ℕ) : ℤ) 1 := by
      simp [SaturatedFiltration.subst_computed_inputs, hb, hN.1]
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine is_unit_of_le_small_bound2 hSmallUnit5 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have hΦ : Φ = AlgEquiv.refl := (hS.root R (2 * g) _ (by omega) h2g (is_monic_pole_single_neg2 _)).unique
      ⟨hSat2.1, hermitian_pairing_neg_left ▸ hImageSpec4⟩ ⟨(hS.base2 R).1, rfl⟩
    have hMulEq : C'.ring = C.ring := by
      rw [← hSat2.2, hΦ]
      exact Subalgebra.map_id C.ring
    exact ⟨(hS.hReduce R g C hC).2.2.1 C' hC' hData3 hMulEq, hΦ⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
