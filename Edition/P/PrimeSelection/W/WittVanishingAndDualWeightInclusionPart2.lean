/- Reading edition
Shows that vanishing at an integer Witt point forces positive translated weight and uses
this to establish the stated dual weight inclusion.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

noncomputable section
namespace ArithmeticCore.PrimeBounds
open MvPolynomial
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2)
open AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem eq_zero_of_total_weight_nonpos {I : WittMultiIndex dep} (h : indexWeight p (indicatorWeight2 Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : CoordIndex dep, 0 < indicatorWeight2 Finset.univ v.1.1 * coordWeight p v := fun v => by
    simp only [indicatorWeight2, Finset.mem_univ, ↓reduceIte, one_mul, coordWeight]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (indicatorWeight2 Finset.univ v.1.1 * coordWeight p v) :=
    Finset.sum_pos (fun v hWitness => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hWitness))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem translated_weight_pos_of_ev_zero {z : ι → ℤ} {F : CoordPolynomial (PrimeFieldClosure2 p) dep}
    (h : ev (PrimeFieldClosure2 p) dep (integerWittPoint p (PrimeFieldClosure2 p) z) F = 0) :
    F ∈ translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) z)
        (indicatorWeight2 Finset.univ) 0 := by
  rw [mem_vanishing_iff_ev_diff_eq_zero]
  intro I hI
  rw [eq_zero_of_total_weight_nonpos hI, D_zero, Module.End.one_apply, h]

theorem pointInTranslatedSpan : evalVanishingMembership := by
  intro p _ ι _ _ dep π E hD N x z ws T _ hT hz
  set S := ⨆ w ∈ ws, (dualWeightLE p dep (PrimeFieldClosure2 p) (indicatorWeight2 T) x).map (LinearMap.mulLeft
      (PrimeFieldClosure2 p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ dualWeightGE p dep (PrimeFieldClosure2 p) 1 N := by
      rw [← hD.ker N hT, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.projMap2 N hT]
  set b := ⨆ w ∈ ws, truncatedAnnihilator p dep (PrimeFieldClosure2 p) N (translatedWeightAbove dep (PrimeFieldClosure2 p)
      (integerWittPoint p (PrimeFieldClosure2 p) w) (indicatorWeight2 T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v hWitness
  have hw : ∀ w ∈ ws, v.1 ∈ translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) w)
      (indicatorWeight2 T) x := fun w hw => by
    have hle : truncatedAnnihilator p dep (PrimeFieldClosure2 p) N (translatedWeightAbove dep (PrimeFieldClosure2 p)
        (integerWittPoint p (PrimeFieldClosure2 p) w) (indicatorWeight2 T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle hWitness
    rwa [truncatedAnnihilator, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have hEzMemMap :
      E z ∈ (dualWeightLE p dep (PrimeFieldClosure2 p) (indicatorWeight2 Finset.univ) 0).map (LinearMap.mulLeft
          (PrimeFieldClosure2 p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, dualWeightLE, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change dualIndexWeight p (indicatorWeight2 Finset.univ) 0 ≤ 0
    rw [dualIndexWeight, map_zero]
  have hMemProjectedMap := Submodule.mem_map_of_mem (f := π N) hEzMemMap
  rw [hD.projMap2 N hT, truncatedAnnihilator, Submodule.mem_dualAnnihilator] at hMemProjectedMap
  exact hMemProjectedMap v (translated_weight_pos_of_ev_zero (hz v.1 v.2 hw))

end ArithmeticCore.PrimeBounds
