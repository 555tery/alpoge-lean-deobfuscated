/- Reading edition
Defines an additive map combining shear and scaling modulo N and proves surjectivity when
every scaling coefficient is a unit.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def scaledShearAddHom (u c : ι → ZMod N) : (IsPlaneNorm dep → ZMod N) →+ (IsPlaneNorm dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.SignedDigitExpansion.slot β) * v (β, true)
    | (β, true) => u (G.SignedDigitExpansion.slot β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem scaled_shear_surjective_of_units (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (scaledShearAddHom (dep := dep) u c) := by
  intro w
  let x : SignedDigitExpansion dep → ZMod N := fun β => ((hu (G.SignedDigitExpansion.slot β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.SignedDigitExpansion.slot β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.SignedDigitExpansion.slot β) * x β + c (G.SignedDigitExpansion.slot β) * x β = w (β, false)
    ring
  · show u (G.SignedDigitExpansion.slot β) * (((hu (G.SignedDigitExpansion.slot β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.SignedDigitExpansion.slot β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem scaled_shear_eval_eq_add_hom (q : ℕ) (SubmodulesInCoordinateSpan : ι → ℕ) (z : ι → ℤ) (E : IsPlaneNorm dep → SampleDomain → ZMod N) (ω : SampleDomain) :
    (fun α => linear_theta_comparison q SubmodulesInCoordinateSpan z E α ω) =
      scaledShearAddHom (fun l => (q : ZMod N) ^ SubmodulesInCoordinateSpan l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem scaled_shear_nondegenerate_and_translate : FrameExistenceReduction := by
  intro _ ι _ _ dep N q _ SubmodulesInCoordinateSpan z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := scaled_shear_surjective_of_units (dep := dep) (fun l => (q : ZMod N) ^ SubmodulesInCoordinateSpan l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom _ hs)
    convert this using 1
    funext ω
    exact scaled_shear_eval_eq_add_hom q SubmodulesInCoordinateSpan z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.SignedDigitExpansion.slot β) : ZMod N) * E (β, true) ω +
          y (G.SignedDigitExpansion.slot β) * ((q : ZMod N) ^ SubmodulesInCoordinateSpan (G.SignedDigitExpansion.slot β) * E (β, true) ω) =
        E (β, false) ω + (z (G.SignedDigitExpansion.slot β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end ArithmeticCore.E.InfiniteDepthScaling
