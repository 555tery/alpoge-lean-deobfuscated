/- Reading edition
Uses frame transport, compatibility of controlled approximation with scaling, and
uniqueness under arbitrarily small errors to establish two laws for weighted frame
combinations.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

private theorem eq_of_forall_controlled_approx_mul (lim : FiltrationApproximationLaws) {p : ℕ} [Fact p.Prime]
    {M : FiniteRankModel.{0} (PrimeCoordinates.PrimeFieldClosure p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, ControlledApprox x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => ControlledApprox.refl2 x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem controlled_approx_smul2 {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0}
    (PrimeCoordinates.PrimeFieldClosure p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : ControlledApprox x y c) :
    ControlledApprox (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul2, MetricCone.zero_smul2]
    exact ControlledApprox.refl2 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [Filtration2.smul_step_of_ne_zero ht, Filtration2.smul_step_of_ne_zero ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem is_frame_one {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame2 (1 : Matrix σ σ (ResidueClosureWittVectors p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (ResidueClosureWittVectors p)) α l).coeff 0) = fun α =>
      Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IsFrame2
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem frame_weight_laws_of_transport : FrameLinearityOfTransport := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b hDataZ hw => ?_, fun {A σ} _ _ _ Z w t a hDataZ hw => ?_⟩
  · obtain ⟨E, hE, controlled_approx_of_same_point⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] hDataZ hw
      fun _ => is_frame_one
    refine eq_of_forall_controlled_approx_mul lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := controlled_approx_of_same_point ε hε
    have n0 := hN 0
    have n1 := hN 1
    have hNAtTwo := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 hNAtTwo
    rw [mapFilt, FiniteRankModel.isoTransfer_add] at hNAtTwo
    have := hNAtTwo.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, controlled_approx_of_same_point⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] hDataZ hw
      fun _ => is_frame_one
    refine eq_of_forall_controlled_approx_mul lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := controlled_approx_of_same_point ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [mapFilt, FiniteRankModel.isoTransfer_smul] at n1
    have := n1.symm.trans (controlled_approx_smul2 t n0)
    exact this.mono (by nlinarith)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
