/- Reading edition
Shows how powers of a suitable element clear poles and proves that reduced integral
elements belong to valuation subrings containing the reduced generator.
-/

import P.GeometricBounds.L.LaurentResiduesAndUnitDenominators
import P.GeometricBounds.R.ReductionRingOfFunctionField

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace FrobeniusPointReduction
variable (D : FrobeniusPointReduction F K g)

theorem exists_pow_mul_mem_ring (pl : PlaceProperties) (hRegular51 : LocalAlgebraProperties) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {ψ v f : K}
    (hψ : ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K)) (hWitness : v ∈ D.ring ψ) (hCoeffZero40 : 0 ≤ (j ψ).order → (j v).coeff 0 = 0)
    (hf : f ∈ D.V) (hoff : IsRegularAwayFromCenter j f) : ∃ d : ℕ, v ^ d * f ∈ D.ring ψ := by
  have hMemV3 : ψ ∈ D.V := by
    obtain rfl | rfl := hψ
    exacts [D.φ.2, D.inv2.2]
  refine ⟨(-(j f).order).toNat + 1, ((hRegular51 F K g D).2.2.2 ψ hψ).2 _ |>.2 ⟨D.V.mul_mem _ _ (pow_mem
    (D.ring_le_of_generators D.V hMemV3 (fun a => (D.const a).2) hWitness) _) hf, (is_integral_iff_mem_valuation_subrings _ _).2 fun P hP hPsiAux12 => ?_⟩⟩
  have symplecticPoly := D.ring_le_of_generators P hPsiAux12 (fun a => hP a) hWitness
  by_cases h : ∃ y ∈ P, (j y).order < 0
  · exact P.mul_mem _ _ (pow_mem symplecticPoly _) (hoff P hP h)
  push Not at h
  refine (pl F K g j D.genus2.1 hj).2 P hP h _ ?_
  obtain rfl | h0 := eq_or_ne v 0
  · simp
  obtain rfl | hfNe16 := eq_or_ne f 0
  · simp
  have h1 := (order_pos_iff_ne_zero_and_coeff_zero (h v symplecticPoly)).2 ⟨(map_ne_zero j).2 h0, hCoeffZero40 (h ψ hPsiAux12)⟩
  rw [order_map_mul j (pow_ne_zero _ h0) hfNe16, order_map_pow]
  push_cast
  nlinarith [Int.self_le_toNat (-(j f).order), Int.natCast_nonneg (-(j f).order).toNat]

theorem reduce_mem_of_mem_ring (P : ValuationSubring D.L) (hκ : ∀ a, algebraMap D.κ D.L a ∈ P) {ψ f : D.V} (hψ : D.ρ ψ ∈ P)
    (hf : f.1 ∈ D.ring ψ.1) : D.ρ f ∈ P := by
  have key : ∀ y : K, y⁻¹ ∉ D.V → y ∈ (P.toSubring.comap D.ρ).map D.V.subtype := fun y hy => by
    refine ⟨⟨y, (D.V.mem_or_inv_mem y).resolve_right hy⟩, ?_, rfl⟩
    rw [← D.V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀] at hy
    change D.ρ _ ∈ P
    rw [(D.reduce_eq_zero_iff_valuation_lt_one _).2 hy.2]
    exact P.zero_mem
  let Q : ValuationSubring K := ⟨(P.toSubring.comap D.ρ).map D.V.subtype, fun x => by
    obtain rfl | h0 := eq_or_ne x 0
    · exact .inl ((P.toSubring.comap D.ρ).map D.V.subtype).zero_mem
    by_cases h : x⁻¹ ∈ D.V
    swap
    · exact .inl (key x h)
    by_cases h' : x ∈ D.V
    swap
    · exact .inr (key _ (by rwa [inv_inv]))
    have e : D.ρ ⟨x⁻¹, h⟩ = (D.ρ ⟨x, h'⟩)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← D.ρ.map_one]; exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0)))
    exact (P.mem_or_inv_mem (D.ρ ⟨x, h'⟩)).imp (fun H => ⟨⟨x, h'⟩, H, rfl⟩) fun H => ⟨⟨x⁻¹, h⟩, (e ▸ H : D.ρ ⟨x⁻¹, h⟩ ∈ P), rfl⟩⟩
  obtain ⟨y, hy, e⟩ := D.ring_le_of_generators Q ⟨ψ, hψ, rfl⟩
    (fun a => ⟨D.const a, (D.algebraMap_tau_eq_reduce_const a ▸ hκ _ : D.ρ _ ∈ P), rfl⟩) hf
  exact (Subtype.ext e : y = f) ▸ hy

end FrobeniusPointReduction

end ArithmeticCore.MilnorWood2.Field
