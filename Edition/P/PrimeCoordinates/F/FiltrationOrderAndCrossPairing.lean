/- Reading edition
Establishes compatibility under scaling, cross pairing formulas and a triangle inequality,
then proves order preservation and cancellation for certified sums.
-/

module

public import P.PrimeCoordinates.P.PrimeProjectivePairingAndVariation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {A B C A' B' G L Y : EquivariantFiltrationPair a}

theorem compatible_smul_left (h : Compatible3 A B) (s : ℝ≥0) : Compatible3 (s • A) B := by
  simpa only [EquivariantFiltrationPair.one_smul3] using h.smul s 1

theorem compatible_smul_right (h : Compatible3 A B) (s : ℝ≥0) : Compatible3 A (s • B) := by
  simpa only [EquivariantFiltrationPair.one_smul3] using h.smul 1 s

theorem inv_smul_smul2 {s : ℝ≥0} (hs : s ≠ 0) (A : EquivariantFiltrationPair a) : s⁻¹ • s • A = A := by
  rw [EquivariantFiltrationPair.smul_smul2, inv_mul_cancel₀ hs, EquivariantFiltrationPair.one_smul3]

theorem smul_inv_smul2 {s : ℝ≥0} (hs : s ≠ 0) (A : EquivariantFiltrationPair a) : s • s⁻¹ • A = A := by
  rw [EquivariantFiltrationPair.smul_smul2, mul_inv_cancel₀ hs, EquivariantFiltrationPair.one_smul3]

theorem compatible_of_smul_left {s : ℝ≥0} (hs : s ≠ 0) (h : Compatible3 (s • A) B) : Compatible3 A B := by
  simpa only [inv_smul_smul2 hs] using compatible_smul_left h s⁻¹

theorem sum_compatible_left (h : IsCompatibleDecomposition A B C) : Compatible3 C A :=
    h.realizations_compatible A.compatible_refl h.1.symm

theorem sum_compatible_right (h : IsCompatibleDecomposition A B C) : Compatible3 C B := h.realizations_compatible h.1 B.compatible_refl

theorem left_le_sum (h : IsCompatibleDecomposition A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem compatible_of_le_smul {c : ℝ≥0} (h : Le G (c • L)) : Compatible3 G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : pairing4 G G ≤ 0 := by
      simpa [pairing_smul_left] using h.pairing_mono G.compatible_refl h.realizations_compatible.symm
    have h₂ : norm2 (G.f 0) = 0 := by
      rw [pairing_self] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : norm2 (G.h 0) = 0 := by rw [G.norm_H_eq (admissible_coordForm 0), h₂]
    refine (L.compatible_refl.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [normOf_eq_zero.1 h₂]; simp
    · rw [normOf_eq_zero.1 h₃]; simp
  · exact (compatible_of_smul_left hc h.realizations_compatible.symm).symm

theorem cross_pairing_eq_of_le (h : Le A B) (hA : Compatible3 A Y) (hB : Compatible3 B Y) : crossPairing B A Y =
    (pairing4 B Y - pairing4 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have hCompatible : Compatible3 D Y := hD.compatible_right_of_sum hA hB
  rw [crossPairing_of_sum hD hCompatible, hD.pairing4 hA hCompatible]
  ring

theorem cross_pairing_same_ray (h : Compatible3 L Y) (s t : ℝ≥0) : crossPairing (s • L) (t • L) Y = |(s : ℝ) - t| * pairing4 L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [crossPairing_comm, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [cross_pairing_eq_of_le (smul_le_smul_of_le L hst) (compatible_smul_left h t) (compatible_smul_left h s),
      pairing_smul_left, pairing_smul_left,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem cross_pairing_smul_both (s : ℝ≥0) (A B Y : EquivariantFiltrationPair a) : crossPairing (s • A) (s • B) Y =
    s * crossPairing A B Y := by
  simpa only [EquivariantFiltrationPair.one_smul3, NNReal.coe_one, mul_one] using crossPairing_smul s 1 A B Y

theorem cross_pairing_smul_right (t : ℝ≥0) (A B Y : EquivariantFiltrationPair a) : crossPairing A B (t • Y) = t * crossPairing A B Y := by
  simpa only [EquivariantFiltrationPair.one_smul3, NNReal.coe_one, one_mul] using crossPairing_smul 1 t A B Y

theorem cross_pairing_triangle (hAB : Compatible3 A B) (hBC : Compatible3 B C) (hAC : Compatible3 A C) (Y : EquivariantFiltrationPair a) :
    crossPairing A C Y ≤ crossPairing A B Y + crossPairing B C Y := by
  rw [← crossPairing_sumCertificate (is_sum_box hAB) (is_sum_box hBC.symm) hAC]
  exact crossPairing_subadd_left (is_sum_box hAB) (is_sum_box hBC.symm).symm hAB hAC B.compatible_refl hBC Y

theorem le_of_sum_certificate (hA : IsCompatibleDecomposition A C A') (hB : IsCompatibleDecomposition B C B')
    (h : Le A B) : Le A' B' := by
  have hAB := h.realizations_compatible
  have hA' : Compatible3 A A' := (sum_compatible_left hA).symm
  have hB' : Compatible3 B A' := (hA.realizations_compatible hAB hB.1.symm).symm
  have hC' : Compatible3 C A' := (sum_compatible_right hA).symm
  refine le_of_crossPairing_bound (hB.realizations_compatible hB' hC').symm ?_
  rw [crossPairing_sumCertificate hB hA hAB.symm, cross_pairing_eq_of_le h hA' hB', hB.pairing4 hB' hC', hA.pairing4 hA' hC']
  linarith

theorem le_of_add_le_add_right2 (hA : IsCompatibleDecomposition A C A') (hB : IsCompatibleDecomposition B C B')
    (hAB : Compatible3 A B) (h : Le A' B') : Le A B := by
  have hC : Compatible3 C A := hA.1.symm
  refine le_of_crossPairing_bound hAB ?_
  rw [← crossPairing_sumCertificate hB hA hAB.symm, cross_pairing_eq_of_le h (sum_compatible_left hA)
      (hB.realizations_compatible hAB.symm hC), hB.pairing4 hAB.symm hC,
    hA.pairing4 A.compatible_refl hC]
  linarith

theorem le_of_cross_pairing_bound_at_upper (hALeL3 : Le A L) (hAB : Compatible3 A B) (hB : Compatible3 B L)
    (h : crossPairing B A L ≤ (pairing4 B L - pairing4 A L) / 2) : Le A B := by
  have hA := hALeL3.realizations_compatible
  obtain ⟨D, hD⟩ := hALeL3
  have hBD : Compatible3 B D := (hD.compatible_right_of_sum hAB hB.symm).symm
  have hDL : Compatible3 D L := (sum_compatible_right hD).symm
  refine le_of_add_le_add_right2 hD (is_sum_box hBD) hAB (le_of_crossPairing_bound
      ((is_sum_box hBD).realizations_compatible hB hDL).symm ?_)
  rw [crossPairing_sumCertificate (is_sum_box hBD) hD hAB.symm, (is_sum_box hBD).pairing4 hB hDL]
  linarith [hD.pairing4 hA hDL]

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
