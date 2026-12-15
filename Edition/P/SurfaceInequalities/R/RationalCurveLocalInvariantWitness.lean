/- Reading edition
Defines a rational curve witness of genus at least three with specified local invariant
bounds and derives its existence from two auxiliary assertions.
-/

import P.SurfaceInequalities.H.HalfMassBadReductionExample
import P.SurfaceInequalities.L.LocalSpreadWeightDegreeBounds

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open NumberField IsDedekindDomain

def RationalCurveLocalBoundWitness : Prop := ∃ (C : SmoothCurveData ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus2 ∧ nodeSupport2 C l ≠ 0 ∧
  localSpreadWeight C l ≤ 3 / 2 ∧ 3 ≤ cappedLocalBound C l

theorem CurveData2.auxiliary_structure_of_components (h : LocalSpreadWeightBounds) : ExistsHalfMassBadReductionCurve → RationalCurveLocalBoundWitness := by
  rintro ⟨C, l, h3, h1, h0, -⟩
  have h4 : 1 ≤ nodeSupport2 C l := le_iInf₂ fun ν hν => by
    exact_mod_cast Nat.pos_of_ne_zero fun e => h0 (e ▸ hν)
  refine ⟨C, l, h3, (zero_lt_one.trans_le h4).ne', ((h ℚ C l (by omega)).2.2 _ h1).trans ?_, ?_⟩
  · have : (3 : ℝ) ≤ C.genus2 := by exact_mod_cast h3
    rw [rescalingBound, if_pos (by linarith)]
    norm_num
  · refine ENat.toNat_le_toNat (m := 3) (le_min ?_ (le_mul_of_one_le_right' h4))
      ((min_le_left _ _).trans_lt (ENat.coe_lt_top _)).ne
    exact_mod_cast (by omega : 3 ≤ 2 * C.genus2 - 2)

end ArithmeticCore.BogomolovMiyaokaYauTheory
