/- Reading edition
Proves that a coordinate swap commutes with every admissible transformation fixing both
exchanged basis vectors and preserving their corresponding coordinate hyperplanes.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (LevelVector LinearGroup basisVector)

variable {p m : ℕ}

private lemma basisVector_mem_hyp_one {k l : ℕ} (hkLeLam : k ≠ l) : (basisVector k : LevelVector p m) ∈ hyp (1 : LinearGroup p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 hkLeLam, rfl⟩

private lemma apply_eq_zero_of_mem_hyp_one {l : ℕ} {x : LevelVector p m} (hx : x ∈ hyp (1 : LinearGroup p m) l) : x l = 0 := by
  have hle : hyp (1 : LinearGroup p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have hkLeLam : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [AuxiliaryTheory.PrimeCoordinates.survives, basisVector, hkLeLam]
  simpa using hle hx

private lemma swap_apply_single {s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : LevelVector p m) = c • basisVector k := by simp [basisVector]
  rw [hk, map_smul, hs k]
  simp [basisVector]

private lemma swap_fix_vector {s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) {x : LevelVector p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkReal : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [swap_apply_single hs, Equiv.swap_apply_of_ne_of_ne hkReal hki]

private lemma swap_commutes_on_basis {g s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) (hg0 : g.1 (basisVector 0) = basisVector 0)
    (hgi : g.1 (basisVector i) = basisVector i) (hFixHyp : modularAction g (hyp 1 0) = hyp 1 0) (hhi : modularAction g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (basisVector k)) = g.1 (s.1 (basisVector k)) := by
  by_cases hkReal : k = 0
  · subst hkReal
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have hImageMemHypZero : g.1 (basisVector k) ∈ hyp (1 : LinearGroup p m) 0 := by
    rw [← hFixHyp]; exact Submodule.mem_map_of_mem (basisVector_mem_hyp_one hkReal)
  have hImageMemHypI : g.1 (basisVector k) ∈ hyp (1 : LinearGroup p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (basisVector_mem_hyp_one hki)
  rw [swap_fix_vector hs (apply_eq_zero_of_mem_hyp_one hImageMemHypZero) (apply_eq_zero_of_mem_hyp_one hImageMemHypI), hs k,
    Equiv.swap_apply_of_ne_of_ne hkReal hki]

theorem swap_commutes_of_fixes : SwapCommutation := by
  intro p _ m g s i hs hg0 hgi hFixHyp hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : LevelVector p m) = c • basisVector k := by simp [basisVector]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [swap_commutes_on_basis hs hg0 hgi hFixHyp hhi k]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
