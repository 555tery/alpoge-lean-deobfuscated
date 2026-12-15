/- Reading edition
Proves weight-bounded polynomial submodules are monotone in the bound and assembles a
factor extension result from seven component statements.
-/

import P.NumberFields.W.WittFactorExtensionVanishingCriteria

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace WittBounds2

theorem weight_at_most_mono29 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end WittBounds2

theorem descend_factor_extension_vanishing (h₁ : NullSpaceMapCriterion) (h₂ : WeightReindexingBounds) (h₃ : RelationSpaceReindexing) (h₄ : FactorRelationPowerTransfer)
    (h₅ : WittCoordinateEvaluationReindexing) (h₆ : FrobeniusLiftReindexing) (h₇ : WittEvaluationReindexing2) : FactorExtensionVanishingDescent := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl : ι → ExtendedVariable ι s) with hψ
  have hkLe : k ≤ k' := by omega
  have hd : (weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k).map ψ.toLinearMap ≤
      weightAtMost p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    have := (h₂ p (PrimeCoordinates.PrimeFieldClosure p) ι (ExtendedVariable ι s) n Sum.inl 1 1 1 k zero_le_one (fun _ => by simp)).1
    simpa using this
  have hd' : (weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k).map ψ.toLinearMap ≤
      weightAtMost p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k' :=
    hd.trans (WittBounds2.weight_at_most_mono29 p _ _ _ (by exact_mod_cast hkLe))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p))
      (extendedRelations4 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) := fun i =>
    h₇ p ι (ExtendedVariable ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (PrimeCoordinates.PrimeFieldClosure p) ι (ExtendedVariable ι s) κ (ExtendedRelation κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p)) (extendedRelations4 ρ u m i))
    hkLe hr
  have hApply := h₁ p (PrimeCoordinates.PrimeFieldClosure p) ι (ExtendedVariable ι s) κ (ExtendedRelation κ s) Unit n k k' s ψ _ _ τ (extendedWeight2 τ) γ
    (fun j => γ j / 2) (fun j _ => wittFrobeniusSubstitution p _ _ (X (u j)) ^ g j)
    (fun j _ => wittFrobeniusSubstitution p _ _ (X (extendedStageVariable u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ wittNullSpace p n k' (extendedRelations4 ρ u m) (extendedStageVariable u s) g (extendedWeight2 τ) (fun j => γ j / 2) s :=
      hApply (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (PrimeCoordinates.PrimeFieldClosure p) ι (ExtendedVariable ι s) n Sum.inl τ (extendedWeight2 τ) (1 / 2) (γ j) (by norm_num)
      (fun l => by simp [extendedWeight2]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (wittFrobeniusSubstitution p _ _ (X (u j)) ^ g j) = wittFrobeniusSubstitution p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : extendedStageVariable u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [extendedStageVariable, hj]
    rw [hb]
    refine h₄ p (ExtendedVariable ι s) (ExtendedRelation κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩) (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [extendedRelations4]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
