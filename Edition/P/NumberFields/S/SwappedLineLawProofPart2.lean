/- Reading edition
Shows that a coordinate swap sends the zeroth basis vector and hyperplane to the chosen
index, preserves compatibility and the over condition accordingly, and thereby proves the
swapped line law.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwappedLineLaw

variable {p : ℕ} {m : ℕ} {s : LinearGroup p m} {i : ℕ}

theorem survives_swap (hs : IsSwapGenerator s i) (l : ℕ) : PrimeCoordinates.survives s l =
    PrimeCoordinates.survives 1 (Equiv.swap 0 i l) := by
  simp only [PrimeCoordinates.survives, hs l]
  rfl

theorem swap_basisVector_zero (hs : IsSwapGenerator s i) : s.1 (basisVector 0) = basisVector i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem hyp_swap_zero (hs : IsSwapGenerator s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (survives_swap hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [survives_swap hs, Equiv.swap_apply_self]

theorem compatibleAt_swap [Fact p.Prime] (hs : IsSwapGenerator s i) {N : Condition p m} (h : compatibleAt 1 0 N) :
    compatibleAt 1 i (modularAction s N) := by
  have hSpec := h.modularAction s
  rw [mul_one] at hSpec
  unfold compatibleAt at hSpec ⊢
  rw [hyp_swap_zero hs, survives_swap hs, Equiv.swap_apply_left] at hSpec
  exact hSpec

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem mapFilt_act_smul (g : LinearGroup p m) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ :
    Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (x : Ω.F) :
    mapFilt h (X.a g • x) = mapFilt ((X.act.hom_preserves_rank g).comp h) x :=
  Filtration2.ext (funext fun _ => rfl)

theorem over_swap_smul (hs : IsSwapGenerator s i) {y : Ω.F} (hy : X.Over {N | compatibleAt 1 0 N} y) :
    X.Over {N | compatibleAt 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [mapFilt_act_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← mapFilt_act_smul, X.action_smul_zeta s (compatibleAt.is_tame hN)]
  exact hn _ (compatibleAt_swap hs hN)

end SwappedLineLaw

open SwappedLineLaw in
theorem swapped_line_law : SwappedLineLaw := by
  intro p _ m Ω κ X Λ s i v j hs hNz hNormLe hv hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hNz hNormLe hv hj hs
  refine ⟨fix ▸ over_swap_smul hs (Λ.hSmulSupported v j hNz hv hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.val_sup_add_val_inf2 v j hNz hv hj)
  simp only [ValPreservingAut.smul_box] at law
  rwa [fix, X.action_smul_zeta s (.inl (linePoint_fg (basisVector 0) (m + 1 - j))),
    X.action_smul_zeta s (.inl (Submodule.fg_span_singleton (basisVector 0 : LevelVector p m))), act_linePoint,
        act_span, Set.image_singleton,
    swap_basisVector_zero hs] at law

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
