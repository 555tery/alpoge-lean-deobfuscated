/- Reading edition
Asserts a monotone subadditive functional bounded by the tensor norm and dominating
exponentiated values exists, and that the given valuation extends to an asymptotically
monotone tensor valuation below the first moment.
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionRateNu

@[expose] public section

open Finset

namespace AuxiliaryTheory.TensorValuationBounds.ComparisonData
open TensorValuationExtension TensorRestrictions

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : ComparisonData P Z Ω)

theorem exists_separating_functional : ∃ ψ : FiniteTensor ℚ (P ⊕ Z) → ℝ, SubFamily ψ ∧ (∀ W : FiniteTensor ℚ (P ⊕ Z),
    W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : LabeledTensor P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (ofFunction (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : FiniteTensor ℚ (P ⊕ Z), AsympRestricts D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : FiniteTensor ℚ (P ⊕ Z), AuxiliaryTheory.RatRestricts U.f (1 * U).f := fun U =>
    AuxiliaryTheory.RatRestricts.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : FiniteTensor ℚ (P ⊕ Z), AuxiliaryTheory.RatRestricts (1 * U).f U.f := fun U =>
    AuxiliaryTheory.RatRestricts.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (nu_subadditive_mono (D := D)).toFamily2 nu_one
    {r | (∃ W : FiniteTensor ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : LabeledTensor P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, ofFunction (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : FiniteTensor ℚ (P ⊕ Z), AsympRestricts D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact nu_le_mul_of_forall (D.u_of_ne_zero hW ▸ Real.exp_pos _) fun r hr => (hr.upper_companion (drop U)).tensor_left W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : AuxiliaryTheory.RatRestricts (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          AuxiliaryTheory.RatRestricts.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.phi_pos _)]
        exact nu_le_mul_of_forall (inv_pos.2 (D.phi_pos _)) fun r hr =>
          ((hr.upper_companion (move.tensor2 (AuxiliaryTheory.RatRestricts.refl2 U.f))).cancel_factor
              (push_ne_zero hx _)).upper_companion (pad U)
      · exact le_nu_of_forall fun r hr => nu_le_of_asympRestricts (upperRate.of_asympRestricts h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem exists_finite_firstMoment_extension : ∃ G : TensorValuation (P ⊕ Z), G.AsympMonotone D.O ∧
    G.comap2 Sum.inl = D.F ∧ ∀ x, G.val x ≤ mean2 D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, hPsiAux⟩ := D.exists_separating_functional
  obtain ⟨G, hG⟩ := TensorValuation.exists_of_log_valuation hψ
  have hpos : ∀ x : LabeledTensor (P ⊕ Z), x.T ≠ 0 → 0 < ψ (ofFunction (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hx x.y)
    one_pos.trans_le (hψ.one_le_height _ t ht)
  have hValZeroOfTZero : ∀ {Q : Type} (H : TensorValuation Q) (x : LabeledTensor Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (mkLabeled T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.scale_transfer_props _ D.G_pos.le).val x ≤ mean2 D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (hValZeroOfTZero _ x hx).trans_le (firstMoment_nonneg _ _ D.nonneg x)
    rw [TensorValuation.scale_val, hG, ← le_div_iff₀' D.G_pos, ← firstMoment_push, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (push_ne_zero hx _)).trans_eq (D.u_of_ne_zero (push_ne_zero hx _))
  refine ⟨G.scale_transfer_props _ D.G_pos.le, TensorValuation.AsympMonotone.scale_transfer_props (fun
      {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    TensorValuation.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.firstMoment_inl_eq_val x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.preservesRelation2 S y fun v => isEmptyElim v, G.preservesRelation2 T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (mkLabeled S y) hS) (hPsiAux _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (hValZeroOfTZero _ x hx).trans_le (TensorValuation.nonneg2 _ x)
    show _ ≤ D.G * G.val (mkLabeled x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.G_pos, Real.le_log_iff_exp_le (hpos (mkLabeled x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end AuxiliaryTheory.TensorValuationBounds.ComparisonData
