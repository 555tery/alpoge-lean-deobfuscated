/- Reading edition
Splits indicator weights into individual coordinates and identifies the corresponding
sheared rows to derive the empty and insertion formulas for the cone.
-/

import P.NumberFields.G.GaussianWittApproximationCriteriaPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields MetricCone

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def singleCoordinateWeight2 (n : ℕ) (β : WittPolynomials.CoordIndex dep) : G.IsPlaneNorm dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem paired_weight_empty_indicator (n : ℕ) :
    G.wt dep (n := n) (ratIndicator (∅ : Finset (WittPolynomials.CoordIndex dep))) 0 = 0 := by
  funext q
  simp [G.wt, ratIndicator]

private theorem paired_weight_insert_indicator (n : ℕ) {β : WittPolynomials.CoordIndex dep} {T : Finset (WittPolynomials.CoordIndex dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (ratIndicator (insert β T)) 0 = singleCoordinateWeight2 n β + G.wt dep (ratIndicator T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, ratIndicator, singleCoordinateWeight2, hβ, G.SignedDigitExpansion.depth3]
  · cases b <;> simp [G.wt, ratIndicator, singleCoordinateWeight2, hγ, G.SignedDigitExpansion.depth3]

private theorem sheared_identity_row_eq_block_pair {p : ℕ} [Fact p.Prime] (y : ι → ResidueClosureWittVectors p) (β : WittPolynomials.CoordIndex dep) :
    (Matrix.of (G.survives dep y fun α : G.IsPlaneNorm dep => Pi.single α (1 : ResidueClosureWittVectors p))).submatrix
      (fun _ : Unit => (β, false)) id = blockPairRow β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.survives, blockPairRow, G.SignedDigitExpansion.slot]
  · cases b <;> simp [G.survives, blockPairRow, G.SignedDigitExpansion.slot, hγ]

private theorem single_coordinate_weight_restrict (n : ℕ) (β : WittPolynomials.CoordIndex dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => singleCoordinateWeight2 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [singleCoordinateWeight2, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem sheared_indicator_cone_decomposition : ShearedIndicatorConeDecomposition := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj hDepth hE hw
  have cone : ∀ T, shearedIndicatorCone ξ E y T =
      ξ E (Matrix.of (G.survives dep y fun α : G.IsPlaneNorm dep => Pi.single α (1 : ResidueClosureWittVectors p))) (G.wt dep (ratIndicator T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, paired_weight_empty_indicator]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.IsPlaneNorm dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [hDepth.smul E _ 0 0 hE hw, MetricCone.zero_smul2]
  · rw [cone, cone, paired_weight_insert_indicator n hβ, hDepth.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.IsPlaneNorm dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [hDepth.sub E _ i _ hE hw]
    · rw [← sheared_identity_row_eq_block_pair y β, ← single_coordinate_weight_restrict n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [singleCoordinateWeight2]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
