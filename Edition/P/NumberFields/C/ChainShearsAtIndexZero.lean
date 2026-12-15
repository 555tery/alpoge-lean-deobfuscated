/- Reading edition
Identifies the front chain index with zero and derives the paired shear formula for chain
power sums when coefficients vanish on nonempty subsets.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] in
private theorem front_index_false_eq_chain_zero (β : SignedDigitExpansion dep) : base_proof K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ : ∃ c, top K τ (G.SignedDigitExpansion.slot β) = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
  show chainIndex K dep τ β (top K τ (G.SignedDigitExpansion.slot β)) = _
  rw [hc, chainIndex, hc, Nat.sub_self]
  rfl

omit [Fintype ι] in
private theorem shear_inl_zero (u : ℤ) (β : SignedDigitExpansion dep) (w : LayeredIndex K dep → ℤ) :
    chainPowerSum K dep τ u w (.inl (β, 0)) = (∑ k ∈ Finset.range (top K τ (G.SignedDigitExpansion.slot β)),
      u ^ (top K τ (G.SignedDigitExpansion.slot β) - (k + 1)) * w (chainIndex K dep τ β (k + 1))) + u ^ top K τ (G.SignedDigitExpansion.slot β) * w (.inr (β, false)) :=
  (if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))).trans (Finset.sum_range_succ' _ _)

section DecidableSection2
variable [DecidableEq ι]

private theorem base_layer_shear_chain (y : ι → K.C → ℤ) (v : LayeredIndex K dep × K.C → ℤ) (x : DigitLayerIndex K dep)
    (c : K.C) :
    rightDigitShear K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [rightDigitShear, emptyComponentShear]

private theorem base_layer_shear_false (y : ι → K.C → ℤ) (v : LayeredIndex K dep × K.C → ℤ)
    (β : SignedDigitExpansion dep) (c : K.C) :
    rightDigitShear K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.SignedDigitExpansion.slot β) c * v (.inr (β, true), ∅) := by
  simp [rightDigitShear, emptyComponentShear]

private theorem base_layer_shear_true (y : ι → K.C → ℤ) (v : LayeredIndex K dep × K.C → ℤ)
    (β : SignedDigitExpansion dep) (c : K.C) :
    rightDigitShear K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [rightDigitShear, emptyComponentShear]

private theorem front_shear_restrict_eq_paired (hR : LayeredChainIndexLaws K dep τ) (z : ι → K.C → ℤ)
    (v : LayeredIndex K dep × K.C → ℤ) :
    embeddedDigitShear K dep τ z v ∘ Prod.map (base_proof K dep τ) id =
      pairedCoordinateShear K dep z (v ∘ Prod.map (base_proof K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, embeddedDigitShear, pairedCoordinateShear, emptyComponentShear, hR.injective9.eq_iff]
  rfl

private theorem shear_comp_reindex (u : ℤ) (y : ι → K.C → ℤ) (v : LayeredIndex K dep × K.C → ℤ) (hy : ∀ l I, I ≠ ∅ → y l I = 0) :
    mapEmptyColumn (chainPowerSum K dep τ u) (rightDigitShear K dep y v) ∘ Prod.map (base_proof K dep τ) id =
      pairedCoordinateShear K dep (fun l I => y l I * u ^ top K τ l) (mapEmptyColumn (chainPowerSum K dep τ u) v ∘ Prod.map (base_proof K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    have hsum : ∀ β' : SignedDigitExpansion dep, ((β', false) : IsPlaneNorm dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, mapEmptyColumn, pairedCoordinateShear, emptyComponentShear, hsum, front_index_false_eq_chain_zero, shear_inl_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hc : c = ∅
    · simp only [hc, ite_true, chainIndex, base_layer_shear_chain, base_layer_shear_false, base_proof, chainPowerSum]
      ring
    · simp [hc, base_layer_shear_chain, hy _ c hc]
  | true =>
    simp only [Function.comp_apply, Prod.map, id, mapEmptyColumn, pairedCoordinateShear, emptyComponentShear, base_proof, chainPowerSum, base_layer_shear_true]
    simp

end DecidableSection2

theorem layered_chain_shear_reduction : chainShearLawsReduction := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : LayeredChainIndexLaws K dep τ := hR K dep τ hN hS
  exact ⟨front_shear_restrict_eq_paired h, fun y v x c => base_layer_shear_chain y v x c, shear_comp_reindex, fun u β =>
    ⟨fun w => ∑ k ∈ Finset.range (top K τ (G.SignedDigitExpansion.slot β)), u ^ (top K τ (G.SignedDigitExpansion.slot β) - (k + 1)) *
      w (β, Fin.ofNat _ (top K τ (G.SignedDigitExpansion.slot β) - (k + 1))), fun v => front_index_false_eq_chain_zero (K := K) (τ := τ) β ▸ shear_inl_zero u β v⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
