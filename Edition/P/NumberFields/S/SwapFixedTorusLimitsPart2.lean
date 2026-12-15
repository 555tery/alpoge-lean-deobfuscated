/- Reading edition
Proves that a coordinate swap fixing a filtration also fixes its geometric torus limit
along any coordinate outside the swapped pair.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwapFixesTorusLimit

variable {p m : ℕ}

theorem swap_fixes_other_basis {s : LinearGroup p m} {i a : ℕ} (hs : IsSwapGenerator s i) (ha0 : a ≠ 0) (hai :
    a ≠ i) : s.1 (basisVector a) = basisVector a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem modularAction_swap_hyp_zero {s : LinearGroup p m} {i a : ℕ} (hs : IsSwapGenerator s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    modularAction s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [act_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (basisVector _) = basisVector l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ}

theorem limitSmul_swap_coordGrading (X : TorusOrbits m Ω κ) {s : LinearGroup p m} {i a : ℕ} (hs :
    IsSwapGenerator s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.actGrading s (X.coordGrading a) = X.coordGrading a := by
  refine GradingRep.ext ?_ ?_
  · change X.act.toFiltration3 s (X.coordGrading a).up = (X.coordGrading a).up
    rw [X.coordGrading_up, X.hEquivariant s _ (.inl (Submodule.fg_span_singleton _)), toFamily2, act_span, Set.image_singleton,
      swap_fixes_other_basis hs ha0 hai]
  · change X.act.toFiltration3 s (X.coordGrading a).down2 = (X.coordGrading a).down2
    rw [X.coordGrading_down, X.hEquivariant s _ (.inr (SupportedCoordinates.hyp_of_cofinite a)), modularAction_swap_hyp_zero hs ha0 hai]

end SwapFixesTorusLimit

open SwapFixesTorusLimit in
theorem swap_fixes_torus_limit : SwapFixesTorusLimit := by
  intro base p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y =
      unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y := fun D => by
    rw [smul_smul, X.action_mul_torus, limitSmul_swap_coordGrading X hs ha0 hai, mul_smul, hy]
  have hT' : HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) •
      y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((base p Ω _).2.1 _ _ hT hT').symm

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
