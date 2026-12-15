/- Reading edition
Shows that applying the conjugate ghg⁻¹ to a family renamed by g agrees with renaming
first by h and then by g.
-/

import P.Arithmetic.I.InfiniteDepthScalingLawRequirements
import P.Arithmetic.I.IntegerCoordinateShears

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible
    ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem rename_conjugate_rename {Γ : Type} (g h : finiteRenamingGroup) (X : SampleDomain → Γ) : rename2 (g * h * g⁻¹) (rename2 g X) =
    rename2 g (rename2 h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

end ArithmeticCore.E.InfiniteDepthScaling
