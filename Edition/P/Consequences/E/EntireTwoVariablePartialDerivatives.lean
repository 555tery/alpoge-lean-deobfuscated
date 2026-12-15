/- Reading edition
Shows that entire functions on ℂ² are closed under coordinate partial derivatives, which
are linear, satisfy Leibniz, kill constants, commute with each other, and commute with
translation when iterated.
-/

module
public import P.Consequences.T.TorsionMultiplicityEstimateFramework
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace ArithmeticResults.EllipticTorsionTheory
open MvPowerSeries
open scoped ContDiff

namespace EntirePartialDerivs

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem differentiable_at_of_mem (hf : f ∈ entireFunctions) (z : Fin 2 → ℂ) : DifferentiableAt ℂ f z :=
  (hf z (Set.mem_univ _)).differentiableAt

theorem fderiv_apply_mem_entire (hf : f ∈ entireFunctions) (e : Fin 2 → ℂ) : (fun z => fderiv ℂ f z e) ∈ entireFunctions := fun z _ =>
  (ContinuousLinearMap.apply ℂ ℂ e).analyticAt _ |>.comp ((AnalyticOnNhd.fderiv hf) z (Set.mem_univ _))

theorem partial_deriv_mem_entire (hf : f ∈ entireFunctions) (i : Fin 2) : partialDeriv i f ∈ entireFunctions :=
    fderiv_apply_mem_entire hf _

theorem iterate_partial_deriv_mem (hf : f ∈ entireFunctions) (i : Fin 2) (n : ℕ) : (partialDeriv i)^[n] f ∈ entireFunctions := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (partial_deriv_mem_entire hf i)

theorem partial_deriv_add (hf : f ∈ entireFunctions) (hg : g ∈ entireFunctions) (i : Fin 2) :
    partialDeriv i (f + g) = partialDeriv i f + partialDeriv i g := funext fun z => by
  simp [partialDeriv, fderiv_add (differentiable_at_of_mem hf z) (differentiable_at_of_mem hg z)]

theorem partial_deriv_const_smul (hf : f ∈ entireFunctions) (c : ℂ) (i : Fin 2) : partialDeriv i (c • f) = c • partialDeriv i f :=
  funext fun z => by simp [partialDeriv, fderiv_const_smul (differentiable_at_of_mem hf z)]

theorem partial_deriv_mul (hf : f ∈ entireFunctions) (hg : g ∈ entireFunctions) (i : Fin 2) :
    partialDeriv i (f * g) = partialDeriv i f * g + f * partialDeriv i g := funext fun z => by
  change fderiv ℂ (f * g) z _ = _
  rw [fderiv_mul (differentiable_at_of_mem hf z) (differentiable_at_of_mem hg z)]
  simp [partialDeriv]
  ring

theorem partial_deriv_const (c : ℂ) (i : Fin 2) : partialDeriv i (fun _ => c) = 0 := funext fun z => by
  simp [partialDeriv]

theorem partial_deriv_comm (hf : f ∈ entireFunctions) : partialDeriv 0 (partialDeriv 1 f) = partialDeriv 1 (partialDeriv 0 f) := by
  have second : ∀ (z : Fin 2 → ℂ) (e e' : Fin 2 → ℂ), fderiv ℂ (fun w => fderiv ℂ f w e) z e' = fderiv ℂ (fderiv ℂ f) z e' e :=
    fun z e e' => by
      rw [fderiv_clm_apply ((AnalyticOnNhd.fderiv hf z (Set.mem_univ _)).differentiableAt)
        (differentiableAt_const e)]
      simp
  funext z
  change fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 1 1)) z (Pi.single 0 1) =
    fderiv ℂ (fun w => fderiv ℂ f w (Pi.single 0 1)) z (Pi.single 1 1)
  rw [second, second]
  exact ((hf z (Set.mem_univ _)).contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega _ _

theorem iterate_partial_deriv_comm (hf : f ∈ entireFunctions) (n : ℕ) :
    (partialDeriv 1)^[n] (partialDeriv 0 f) = partialDeriv 0 ((partialDeriv 1)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← partial_deriv_comm hf, ih (partial_deriv_mem_entire hf 1),
      Function.iterate_succ_apply]

theorem iterate_partial_deriv_add (hf : f ∈ entireFunctions) (hg : g ∈ entireFunctions) (i : Fin 2) (n : ℕ) :
    (partialDeriv i)^[n] (f + g) = (partialDeriv i)^[n] f + (partialDeriv i)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, partial_deriv_add hf hg,
      ih (partial_deriv_mem_entire hf i) (partial_deriv_mem_entire hg i), Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem iterate_deriv_const_smul (hf : f ∈ entireFunctions) (c : ℂ) (i : Fin 2) (n : ℕ) :
    (partialDeriv i)^[n] (c • f) = c • (partialDeriv i)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, partial_deriv_const_smul hf, ih (partial_deriv_mem_entire hf i),
      Function.iterate_succ_apply]

theorem iterate_deriv_translate (y : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) (f : (Fin 2 → ℂ) → ℂ) :
    (partialDeriv i)^[n] (fun z => f (z + y)) = fun z => (partialDeriv i)^[n] f (z + y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext z
    simp [partialDeriv, fderiv_comp_add_right]

end EntirePartialDerivs

end ArithmeticResults.EllipticTorsionTheory
