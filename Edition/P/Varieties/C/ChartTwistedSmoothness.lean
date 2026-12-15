/- Reading edition
Proves that a section transformed by a smooth chart map, multiplied by a smooth scalar and
acted on by a smooth derivative-dependent operator, remains smooth at the given point.
-/

import Mathlib
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel.SectionRepresentation
open scoped ContDiff
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem contDiffAt_smul_pullback {Γ : (E →L[ℝ] E) → V →L[ℂ] V} (g : ContDiff ℝ ∞ Γ) {τ : E → E} {φ : E → ℂ} {u : E → V} {y : E} (a : ContDiffAt ℝ ∞ τ y) (b : ContDiffAt ℝ ∞ φ y)
    (c : ContDiffAt ℝ ∞ u (τ y)) : ContDiffAt ℝ ∞ (fun z => φ z • Γ (fderiv ℝ τ z) (u (τ z))) y :=
  b.smul ((((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp g).contDiffAt.comp y (a.fderiv_right (m := ∞) le_rfl)).clm_apply (c.comp y a))
end ProjectiveVarieties2.OperatorModel.SectionRepresentation
