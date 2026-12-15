/- Reading edition
Shows locally integral vector sets are additive subgroups, using that zero is integral and
that integrality at finite places is preserved by sums and negation via the ultrametric
inequality.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

namespace AdmissibleSetsAreSubgroups

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem add_le_one_of_le_one {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem neg_le_one_of_le_one {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end AdmissibleSetsAreSubgroups

open AdmissibleSetsAreSubgroups in
theorem admissible_sets_are_subgroups : AdmissibleSetsAreSubgroups := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := integralLattice2 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := restrictedAdmissibleVectors M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact add_le_one_of_le_one (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact neg_le_one_of_le_one (ha w l)
  · rintro a b ⟨haMem22, hao⟩ ⟨hBetaT2, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact add_le_one_of_le_one (haMem22 w hw l) (hBetaT2 w hw l)
    · rw [Pi.add_apply]
      exact add_le_one_of_le_one (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨haMem22, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact neg_le_one_of_le_one (haMem22 w hw l)
    · rw [Pi.neg_apply]
      exact neg_le_one_of_le_one (hao w hw k)

end ArithmeticCore.FixedDegree2
