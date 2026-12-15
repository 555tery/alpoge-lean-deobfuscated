/- Reading edition
Combines compatibility of evaluation with algebra maps and variable reindexing to
transport Witt relation spaces into those with a larger degree bound.
-/

import P.NumberFields.W.WittFactorExtensionVanishingCriteriaPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace RelationSpaceReindexing

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem ev_map_eq {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : CoordinateFamily p κ S) (G : CoordPolynomial K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem reindex_ev_of_compatible_families (h₂ : WittCoordinateEvaluationReindexing) (f : ι → ι') (e : κ → κ') (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n))
    (r' : CoordinateFamily p κ' (CoordPolynomial K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (reindexWittCoordinates K n f).toRingHom (r i))
    (G : CoordPolynomial K fun _ : κ => n) :
    reindexWittCoordinates K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (reindexWittCoordinates K n e G) := by
  rw [h₂ p K (CoordPolynomial K fun _ : ι' => n) κ κ' n e r' G, ev_map_eq]
  have hWittMapEq : (fun i => r' (e i)) = fun i => WittVector.map (reindexWittCoordinates K n f).toRingHom (r i) := funext hr
  rw [hWittMapEq]

end RelationSpaceReindexing

open RelationSpaceReindexing in
theorem reindex_relation_space_le (h₁ : WeightReindexingBounds) (h₂ : WittCoordinateEvaluationReindexing) : RelationSpaceReindexing := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨hGCondition, hGSpec⟩ := hG
  refine ⟨reindexWittCoordinates K n e G, ⟨?_, ?_⟩, (reindex_ev_of_compatible_families h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, hGCondition, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, hGSpec, rfl⟩
    rw [one_mul] at h
    have hmono : weightAtMost p (fun _ : κ' => n) K 1 (k : ℝ) ≤ weightAtMost p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold weightAtMost
      exact restrictSupport_mono K fun a (ha : indexWeight p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
