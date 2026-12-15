/- Reading edition
Identifies embedded chain endpoints and shows that transferring a shear at the initial
coordinates induces a survival transformation with coefficients multiplied by powers of u.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem exists_index_base_false (hR : ChainLayout K dep τ) (β : SignedDigitExpansion dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), slotExponent K τ (G.SignedDigitExpansion.slot β) = (i : ℕ) + 1 ∧ base_proof K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.SignedDigitExpansion.slot β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.hRowBounds (G.SignedDigitExpansion.slot β)).2.1
  unfold slotExponent at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem base_embedding_true (β : SignedDigitExpansion dep) : base_proof K dep τ (β, true) = .inr (β, true) := rfl

theorem rowTransform_apply_inl (y : ι → ℤ) (v : LayeredIndex K dep → ℤ) (x : DigitLayerIndex K dep) : rightDigitShear K dep y v (.inl x) = v (.inl x) := by
  simp [rightDigitShear, coordinateShear2]

theorem rowTransform_apply_inr_false (y : ι → ℤ) (v : LayeredIndex K dep → ℤ) (β : SignedDigitExpansion dep) :
    rightDigitShear K dep y v (.inr (β, false)) = v (.inr (β, false)) + y (G.SignedDigitExpansion.slot β) * v (.inr (β, true)) := by
  simp [rightDigitShear, coordinateShear2]

theorem frontSlot_comp_base (hR : ChainLayout K dep τ) (z : ι → ℤ) (v : LayeredIndex K dep → ℤ) :
    embeddedDigitShear K dep τ z v ∘ base_proof K dep τ = G.survives dep z (v ∘ base_proof K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : SignedDigitExpansion dep, base_proof K dep τ (b, false) = base_proof K dep τ (β, false) ↔ b = β := fun b =>
      ⟨fun h => by simpa using hR.injective8 h, fun h => h ▸ rfl⟩
    simp only [Function.comp_apply, embeddedDigitShear, coordinateShear2, hinj, G.survives, smul_eq_mul]
    simp [base_embedding_true]
  · have hFalseNeTrue : ∀ b : SignedDigitExpansion dep, base_proof K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := exists_index_base_false hR b
      rw [hb]
      exact Sum.inl_ne_inr
    simp only [Function.comp_apply, embeddedDigitShear, coordinateShear2, G.survives, base_embedding_true]
    simp [hFalseNeTrue]

theorem fullShear_rowTransform_comp_base (hR : ChainLayout K dep τ) (u : ℤ) (y : ι → ℤ) (v : LayeredIndex K dep → ℤ) :
    chainPowerSum K dep τ u (rightDigitShear K dep y v) ∘ base_proof K dep τ =
      G.survives dep (fun l => y l * u ^ slotExponent K τ l) (chainPowerSum K dep τ u v ∘ base_proof K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hIdx5, hb⟩ := exists_index_base_false hR β
    simp only [Function.comp_apply, G.survives, smul_eq_mul, hb, base_embedding_true, chainPowerSum, hIdx5, le_refl, ite_true, ↓reduceIte]
    rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
    simp only [Finset.sum_range_succ', chainIndex, rowTransform_apply_inl, rowTransform_apply_inr_false, Nat.sub_zero]
    ring
  · simp [base_embedding_true, chainPowerSum, rightDigitShear, coordinateShear2, G.survives]

theorem exists_affine_shear_base (hR : ChainLayout K dep τ) (u : ℤ) (β : SignedDigitExpansion dep) :
    ∃ f : (DigitLayerIndex K dep → ℤ) → ℤ, ∀ v, chainPowerSum K dep τ u v (base_proof K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ slotExponent K τ (G.SignedDigitExpansion.slot β) * v (.inr (β, false)) := by
  obtain ⟨i, hIdx5, hb⟩ := exists_index_base_false hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1), u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k),
    fun v => ?_⟩
  simp only [hb, chainPowerSum, hIdx5, le_refl, ite_true, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl]
  simp only [Finset.sum_range_succ', chainIndex, Nat.sub_zero, Function.comp_apply]

theorem rectangleRepresentation_holds : RectangleRepresentationReduction := by
  intro _ hR A d n ι _ _ K dep τ hN hS
  have h : ChainLayout K dep τ := hR K dep τ hN hS
  exact ⟨frontSlot_comp_base h, rowTransform_apply_inl, fullShear_rowTransform_comp_base h, exists_affine_shear_base h⟩

end ArithmeticCore.E.InfiniteDepthScaling
