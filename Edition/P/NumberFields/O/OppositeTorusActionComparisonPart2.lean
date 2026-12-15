/- Reading edition
Uses opposite filtration compatibility, cancellation and a grading bound to compare
inverse torus actions with controlled approximation error 2c/pᴰ.
-/

import P.NumberFields.C.CrossLevelResidueFrameReductionsPart2


open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields

namespace AuxLemmas10
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem inverse_torus_approx_of_cancellation {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : GradingRep M}
    (hC : Filtration2.CompatibleOppositePairs (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.down2 else N₁.down2))
    {y : M.F} (hk : Filtration2.CancelsOnSteps (N₁.up ⊞₂ N₂.up) (N₁.down2 ⊞₂ N₂.down2) y) {c : ℝ} (hF : N₁.PrimeFiltrationFamily p D c y) (t : Kˣ) :
    ControlledApprox (unitAction2 (N₁.tor p D t⁻¹) • y) (unitAction2 (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.exists_cellDecomposition
  have H₁ : IsL2Measurable C fun q => q false :=
    ⟨measurable_pi_apply _, MeasureFiltrations.memLp_two_of_cell_eq_step C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : IsL2Measurable C fun q => q true :=
    ⟨measurable_pi_apply _, MeasureFiltrations.memLp_two_of_cell_eq_step C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : ofL2Function H₁ = N₁ := ofL2_eq H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : ofL2Function H₂ = N₂ := ofL2_eq H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (ofL2Function (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.level2 _ = C.level2 _ ⊞₂ C.level2 _
    rw [← C.filtration_add]
    exact congrArg C.level2 eL
  have down2 : (ofL2Function (H₁.add H₂)).down2 = N₁.down2 ⊞₂ N₂.down2 := by
    rw [← e₁, ← e₂]
    show C.level2 _ = C.level2 _ ⊞₂ C.level2 _
    rw [← C.filtration_add, ← neg_add]
    exact congrArg (fun f => C.level2 (-f)) eL
  have hCancelsOnSteps : (ofL2Function (H₁.add H₂)).CancelsOnSteps y := by
    show Filtration2.CancelsOnSteps _ _ y
    rw [up, down2]
    exact hk
  have F₀ : (ofL2Function (H₁.add H₂)).PrimeFiltrationFamily p D 0 y := GradingRep.PrimeFiltrationFamily.of_cancels hCancelsOnSteps
  have F₁ : (ofL2Function H₁).PrimeFiltrationFamily p D c y := e₁ ▸ hF
  have F₂ : (ofL2Function H₂).PrimeFiltrationFamily p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := eigen_comp_pair H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [ofL2_calc H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : unitAction2 ((ofL2Function (H₁.add H₂)).tor p D t) • y = y :=
    smul_eq_self_of_stab fun a => by rw [GradingRep.tor_val]; exact GradingRep.stab_diagonal (hCancelsOnSteps a) _
  have hMulEq := tor_add_approx H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at hMulEq
  have := hMulEq.symm.smul (unitAction2 (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end AuxLemmas10
end ArithmeticCore.NumberFields.AuxiliaryEstimates
