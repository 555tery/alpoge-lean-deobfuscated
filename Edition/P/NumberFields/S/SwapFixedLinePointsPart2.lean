/- Reading edition
Proves that swapping coordinates zero and i fixes the filtration associated with every
line point whose defining vector vanishes at both coordinates.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwapFixesLineZeta

variable {p m : ℕ}

theorem swap_fix_of_coords_zero2 {g : LinearGroup p m} {i : ℕ} {a : LevelVector p m} (h0 : a 0 = 0) (hi : a i =
    0) (hg : IsSwapGenerator g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hLNeZero : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • basisVector (p := p) (j := m) l := by simp [basisVector]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hLNeZero hli]

theorem act_linePoint {g : LinearGroup p m} {i : ℕ} {a : LevelVector p m} (h0 : a 0 = 0) (hi : a i =
    0) (hg : IsSwapGenerator g i) (j : ℕ) :
    modularAction g (linearCombo a j) = linearCombo a j := by
  rw [modularAction, linearCombo, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      swap_fix_of_coords_zero2 h0 hi hg]

end SwapFixesLineZeta

theorem swap_fixes_line_zeta : SwapFixesLineZeta := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.action_smul_zeta g (Or.inl (linePoint_fg a j)), SwapFixesLineZeta.act_linePoint h0 hi hg]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
