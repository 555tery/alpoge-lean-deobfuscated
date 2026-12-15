/- Reading edition
Uses compatible constant coefficients and a local divisibility condition to show that
reduction preserves regularity away from the distinguished Laurent place.
-/

import P.GeometricBounds.C.ClearingPolesAndReducingIntegralElements

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem FrobeniusPointReduction.regularOff_reduce_of_local_parameters (D : FrobeniusPointReduction F K g) (cl : IntegralClosureProperties) (pl : PlaceProperties) (hRegular51 : LocalAlgebraProperties) (on : IntegralClosureReductionSurjective)
    (j : K →ₐ[F] F⸨X⸩) (hj : D.IsAdmissibleExpansion j) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) (s u : D.ring D.φ.1)
    (hVal2 : ∀ f : D.ring D.φ.1, 0 ≤ (j' (D.reduce2 f)).order ∧
      ∃ c : D.O, (j f).coeff 0 = c ∧ (j' (D.reduce2 f)).coeff 0 = D.τ c)
    (hs : 0 < (j' (D.reduce2 s)).order) (hu : (j' (D.reduce2 u)).coeff 0 ≠ 0)
    (hDivEq2 : ∀ f ∈ D.ring D.φ.1, (j f).coeff 0 = 0 → u * f / s ∈ D.ring D.φ.1) (f : D.V) (hf : IsRegularAwayFromCenter j f.1) :
    IsRegularAwayFromCenter j' (D.ρ f) := by
  rintro P hκ ⟨y, hyAux2, hy⟩
  have clear : ∀ ψ v : D.V, ψ.1 ∈ ({D.φ.1, D.φ.1⁻¹} : Set K) → v.1 ∈ D.ring ψ.1 →
      (0 ≤ (j ψ).order → (j v).coeff 0 = 0) → D.ρ ψ ∈ P → P.valuation (D.ρ v) = 1 → D.ρ f ∈ P := by
    intro ψ v hψ hWitness hNz2 hP h1
    obtain ⟨d, hd⟩ := D.exists_pow_mul_mem_ring pl hRegular51 j hj.1 hψ hWitness hNz2 f.2 hf
    have h := D.reduce_mem_of_mem_ring P hκ (f := v ^ d * f) hP hd
    rwa [← P.valuation_le_one_iff, map_mul, map_pow, map_mul, map_pow, h1, one_pow, one_mul,
      P.valuation_le_one_iff] at h
  have hconst : ∀ a, P.valuation (algebraMap D.κ D.L a) ≤ 1 := fun a => (P.valuation_le_one_iff _).2 (hκ a)
  by_cases hφ : D.ρ D.φ ∈ P
  · by_contra hfP
    have split : ∀ a : D.ring D.φ.1, ∃ b : D.ring D.φ.1, (j b).coeff 0 = 0 ∧
        D.reduce2 a = D.reduce2 b + algebraMap D.κ D.L ((j' (D.reduce2 a)).coeff 0) := fun a => by
      obtain ⟨-, c, hc, hc'⟩ := hVal2 a
      refine ⟨a - ⟨_, (D.mem_ring_generator_and_constants _).2 c⟩, ?_, ?_⟩
      · rw [AddSubgroupClass.coe_sub, map_sub, HahnSeries.coeff_sub, hc, (algebraMap_mem_orderRing_and_coeff j _).2, sub_self]
      · rw [hc', D.algebraMap_tau_eq_reduce_const, map_sub]
        exact (sub_add_cancel _ _).symm
    have small : ∀ b : D.ring D.φ.1, (j b).coeff 0 = 0 → P.valuation (D.reduce2 b) < 1 := fun b hb =>
      ((P.valuation_le_one_iff _).2 (D.reduce_mem_of_mem_ring P hκ (f := D.genericFiberProjection b) hφ b.2)).lt_of_ne fun h =>
        hfP (clear D.φ (D.genericFiberProjection b) (Or.inl rfl) b.2 (fun _ => hb) hφ h)
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    have hs0 : D.reduce2 s ≠ 0 := fun h => by simp [h] at hs
    have hs1 : (s : K) ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
    have hyi : 0 < (j' y⁻¹).order := by rw [order_map_inv]; omega
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, hab⟩ := exists_fraction_with_unit_residue j' D.reduce2.range
      (by rintro _ ⟨a, rfl⟩; exact (hVal2 a).1) (fun y => by
        obtain ⟨a, b, hb, h⟩ := (D.reduction_range_dedekind cl hRegular51 on).2 y
        exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb, h⟩) hs ⟨u, rfl⟩ hu (by
        rintro _ ⟨a, rfl⟩ ha
        obtain ⟨b, hb, hab⟩ := split a
        refine ⟨⟨_, hDivEq2 b b.2 hb⟩, ?_⟩
        rw [hab, ha, map_zero, add_zero, eq_div_iff hs0, ← map_mul, ← map_mul]
        exact congrArg _ (Subtype.ext (div_mul_cancel₀ _ hs1))) hyi.le
    have hNonneg6 : D.reduce2 b ≠ 0 := fun h => by simp [h] at hb
    rw [eq_div_iff hNonneg6] at hab
    have ha : (j' (D.reduce2 a)).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
      rw [← hab, order_map_mul j' (inv_ne_zero hy0) hNonneg6]
      linarith [(hVal2 b).1]
    obtain ⟨a', ha', haLe⟩ := split a
    obtain ⟨b', hb', hbSq⟩ := split b
    have h1 : P.valuation (algebraMap D.κ D.L ((j' (D.reduce2 b)).coeff 0)) = 1 := (hconst _).antisymm <| by
      have h := hconst ((j' (D.reduce2 b)).coeff 0)⁻¹
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hb))] at h
    have h2 : P.valuation (D.reduce2 b) = 1 := by
      rw [hbSq, Valuation.map_add_eq_of_lt_right _ (h1 ▸ small b' hb'), h1]
    have h3 := small a' ha'
    rw [ha, map_zero, add_zero] at haLe
    rw [← haLe, ← hab, map_mul, h2, mul_one, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using hy0))] at h3
    exact h3.not_ge ((P.valuation_le_one_iff _).2 hyAux2)
  · have hlt : P.valuation (D.ρ D.inv2) < 1 := by
      rw [D.reduce_inv_eq_inv_reduce, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (P.valuation_le_one_iff _).1 hφ))
    have hPhiNonneg : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.valuation_phi_eq_one
    refine clear D.inv2 (1 - D.const ⟨_, hj.2.2⟩ * D.inv2) (Or.inr rfl)
      (sub_mem (one_mem _) (mul_mem ((D.mem_ring_generator_and_constants _).2 ⟨_, hj.2.2⟩) (D.mem_ring_generator_and_constants _).1)) (fun h => ?_)
      ((P.valuation_le_one_iff _).1 hlt.le) (by
        rw [map_sub, map_one, map_mul, ← D.algebraMap_tau_eq_reduce_const, Valuation.map_one_sub_of_lt]
        rw [map_mul]
        exact (mul_le_of_le_one_left' (hconst _)).trans_lt hlt)
    change (j (1 - algebraMap F K ((j D.φ.1).coeff 0) * D.inv2)).coeff 0 = 0
    rw [map_sub, map_mul, HahnSeries.coeff_sub, coeff_zero_mul_of_order_nonneg (order_map_algebra_map_eq_zero3 j _).ge h, (algebraMap_mem_orderRing_and_coeff j _).2,
      ← coeff_zero_mul_of_order_nonneg hj.2.1 h, ← map_mul, show D.φ.1 * D.inv2 = 1 from mul_inv_cancel₀ hPhiNonneg, sub_self]

end ArithmeticCore.MilnorWood2.Field
