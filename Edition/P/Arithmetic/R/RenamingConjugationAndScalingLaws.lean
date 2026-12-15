/- Reading edition
Proves that conjugating a renaming by g transports its action through g and derives a
further consequence of the infinite depth scaling laws.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Arithmetic.M.ModularShearAndScalingSurjectivity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible
    ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem rename_conjugate_rename {Γ : Type} (g h : finiteRenamingGroup) (X : SampleDomain →
    Γ) : rename2 (g * h * g⁻¹) (rename2 g X) = rename2 g (rename2 h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

theorem renaming_result_of_scaling_laws : inverseRenamingNearFixedReduction := by
  intro scalingLaws A d n ι _ _ S dep F z g y e p p' m hloc hoff hParamSpec
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hScaleBound, hComponent, hVarSpec, -⟩ := scalingLaws.var
  obtain ⟨B, hB, hP⟩ := hParamSpec
  refine ⟨B, hB, fun P hPBound hPSpec E hE => ?_⟩
  have hRenamedScaleBound := hScaleBound _ (renameFamily2 g F) (G.survives dep z F) _ p p' (hComponent _ F E p hE hloc g) hoff
  let Φ := scaledShearAddHom (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := scaled_shear_surjective_of_units _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.survives dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.SignedDigitExpansion.slot β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P hPBound hPSpec _ (hVarSpec _ (G.survives dep z F) (fun α =>
      rename2 g (E α)) (p + p') F Φ hRenamedScaleBound hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => rename2 g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => rename2 g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((rename_conjugate_rename g h (E α)).trans (congrArg (rename2 g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.restrictValue P (g⁻¹ • y) = g⁻¹ • A.restrictValue P y from ArithmeticModel.reduce_action P g⁻¹ y, _root_.dist_smul]
    exact hd

end ArithmeticCore.E.InfiniteDepthScaling
