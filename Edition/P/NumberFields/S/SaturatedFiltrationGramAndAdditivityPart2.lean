/- Reading edition
Establishes additivity of paired mass differences and frame Gram pairings, and computes
the Gram pairing of two qualifying projective filtrations from their weights.
-/

import P.NumberFields.S.SaturationAdditionAtDistinctResiduesPart2
import P.NumberFields.E.EqualWeightRowShearInvariancePart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace SaturatedFiltrationAdditivity

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem paired_mass_difference_add {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    pairedMassDifference κ top bot (a + b) = pairedMassDifference κ top bot a + pairedMassDifference κ top bot b := by
  unfold pairedMassDifference
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [EffectiveMixedShimuraModelForm.mass2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem gram_combination_add_right2 {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ξ : WittFrameCombination W n} {κ : ℝ} {ζ : PrimePowerCombination W n}
    (hR : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → SampleDomain → ZMod (p ^ n)} {w : Matrix σ A (ResidueClosureWittVectors p)} (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    pairing2 (ξ Z w a) (ξ Z w (b₁ + b₂)) = pairing2 (ξ Z w a) (ξ Z w b₁) + pairing2 (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ hDataZ hw, hR.gram Z w a _ hDataZ hw, hR.gram Z w a _ hDataZ hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem inner_eq_integral_mul {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ξ : WittFrameCombination W n} {κ : ℝ} {ζ : PrimePowerCombination W n}
    (hR : WittFrameCombinationLaws ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → SampleDomain → ZMod (p ^ n)} {w : Matrix σ A (ResidueClosureWittVectors p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : ResidueClosureWittVectors p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M}
    (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : SaturatedRowWitness ξ κ Z w top bot N s a b₁ c₁) (h₂ : SaturatedRowWitness ξ κ Z w top bot N s a b₂ c₂) :
    pairing2 c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b₂ y := by
  have hlim := (LocalModels.ProjectiveFiltration.tendsto_gram_genericFiber c₁ c₂).comp
    (OnePoint.coe_injective (X := PrimeCoordinates.PrimeFieldClosure p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.generic2, h₂.generic2] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ hDataZ (SaturationOfEqualPairedWeights.isFrame_addScaledRows hinj _ hw)).symm

end SaturatedFiltrationAdditivity

theorem saturated_filtration_additivity : SaturatedFiltrationAdditivity := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ hDataZ hw hinj hN h₁ h₂
  have hfr : ∀ x, IsFrame2 (inverseBasisMatrix top bot x w) := fun x => SaturationOfEqualPairedWeights.isFrame_addScaledRows hinj x hw
  have hip := SaturatedFiltrationAdditivity.inner_eq_integral_mul hR hDataZ hw hinj h₁ h₂
  have hFiberEq : ∀ t x, c₁.eval2 t = ξ Z (inverseBasisMatrix top bot x w) b₁ → c₂.eval2 t = ξ Z (inverseBasisMatrix top bot x w) b₂ →
      (c₁ ⊞₂ c₂).eval2 t = ξ Z (inverseBasisMatrix top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [LocalModels.ProjectiveFiltration.genericFiber_box_of_gram_le c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ hDataZ (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ hDataZ (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, hFiberEq _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.generic2, h₂.generic2] with t e₁ e₂ using hFiberEq _ _ e₁ e₂
  · have hInj : Function.Injective fun v => residueProjectivePoint (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M,
        LocalModels.ProjectiveFiltration.filtrationScore (Finset.univ.map ⟨_, hInj⟩)
          (Function.extend (fun v => residueProjectivePoint (N v : ZMod p))
            (fun v => ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) fun _ => 0) c =
        ∑ v, c.localPairing (residueProjectivePoint (N v : ZMod p)) (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) - c.degree4 := by
      intro c
      rw [LocalModels.ProjectiveFiltration.filtrationScore, Finset.sum_map]
      refine congrArg (· - c.degree4) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => LocalModels.ProjectiveFiltration.localPairing _ y c) (hInj.extend_apply _ (fun _ => 0) v)
    have hsup := LocalModels.ProjectiveFiltration.finiteDegree_box_and_score_le (Finset.univ.map ⟨_, hInj⟩)
      (Function.extend (fun v => residueProjectivePoint (N v : ZMod p))
        (fun v => ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [SaturatedFiltrationAdditivity.paired_mass_difference_add, Finset.sum_congr rfl fun v _ => SaturatedFiltrationAdditivity.gram_combination_add_right2 hR hDataZ (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
