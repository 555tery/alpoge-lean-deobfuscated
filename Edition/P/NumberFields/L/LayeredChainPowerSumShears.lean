/- Reading edition
Expands chain power sums at the front index and shows that a base layer shear induces a
paired shear with coefficients scaled by powers of u.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem exists_front_chain_index (hR : LayeredChainIndexLaws K dep τ) (β : SignedDigitExpansion dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), slotExponent K τ (G.SignedDigitExpansion.slot β) = (i : ℕ) + 1 ∧
      base_proof K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.SignedDigitExpansion.slot β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.hRowBounds (G.SignedDigitExpansion.slot β)).2.1
  unfold slotExponent at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem chain_power_sum_at_front (u : ℤ) (β : SignedDigitExpansion dep) {i : Fin (K.Q ^ 13 + 1)}
    (hIndex9 : slotExponent K τ (G.SignedDigitExpansion.slot β) = (i : ℕ) + 1) (hb : base_proof K dep τ (β, false) = .inl (β, i))
    (w : LayeredIndex K dep → ℤ) :
    chainPowerSum K dep τ u w (base_proof K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (chainIndex K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, chainPowerSum, hIndex9, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [chainIndex, Nat.sub_zero]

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

private theorem chain_power_sum_base_shear_restrict (hR : LayeredChainIndexLaws K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : LayeredIndex K dep × K.C → ℤ) :
    mapFirstCoordinate (chainPowerSum K dep τ u) (rightDigitShear K dep y v) ∘ Prod.map (base_proof K dep τ) id =
      pairedCoordinateShear K dep (fun l I => y l I * u ^ slotExponent K τ l)
        (mapFirstCoordinate (chainPowerSum K dep τ u) v ∘ Prod.map (base_proof K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, hIndex9, hb⟩ := exists_front_chain_index hR β
    have hsum : ∀ β' : SignedDigitExpansion dep, ((β', false) : IsPlaneNorm dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, mapFirstCoordinate, pairedCoordinateShear, emptyComponentShear, hsum]
    rw [chain_power_sum_at_front u β hIndex9 hb, chain_power_sum_at_front u β hIndex9 hb]
    simp only [chainIndex, base_layer_shear_chain, base_layer_shear_false, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hIndex9]
    simp only [base_proof, chainPowerSum]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, mapFirstCoordinate, pairedCoordinateShear, emptyComponentShear, base_proof, chainPowerSum, base_layer_shear_true]
    simp

end DecidableSection2

private theorem chain_power_sum_front_decomposition (hR : LayeredChainIndexLaws K dep τ) (u : ℤ) (β : SignedDigitExpansion dep) :
    ∃ f : (DigitLayerIndex K dep → ℤ) → ℤ, ∀ v, chainPowerSum K dep τ u v (base_proof K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ slotExponent K τ (G.SignedDigitExpansion.slot β) * v (.inr (β, false)) := by
  obtain ⟨i, hIndex9, hb⟩ := exists_front_chain_index hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [chain_power_sum_at_front u β hIndex9 hb, hIndex9]
  rfl

theorem layered_chain_shear_reduction : chainShearLawsReduction := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : LayeredChainIndexLaws K dep τ := hR K dep τ hN hS
  exact ⟨front_shear_restrict_eq_paired h, fun y v x c => base_layer_shear_chain y v x c, chain_power_sum_base_shear_restrict h,
    chain_power_sum_front_decomposition h⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
