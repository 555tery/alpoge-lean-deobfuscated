/- Reading edition
Proves that a repartition whose residue pairing vanishes against every function of the
appropriate Riemann–Roch space differs from a global constant element by something in the
submodule attached to D.
-/

module
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem exists_global_of_residue_pairing_zero {x : F} (hx : IsSeparatingElement k x) (D : Divisor3 k F) {α : Place2 k F → F}
    (hα : α ∈ adeleSpace k F)
    (h0 : ∀ h ∈ combinedStageValue (differentialDivisor k x - D), ∑ᶠ P : Place2 k F, residueMap8 k x P (α P * h) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ boundedAdeleSpace D := by
  classical
  obtain ⟨ω, hω, hres⟩ := exists_differential_canonical hx
  set W := differentialDivisor k x
  by_contra hNonzero
  let α' : adeleSpace k F := ⟨α, hα⟩
  have hα' : α' ∉ boundedAdelesPlusConstants D := fun h => hNonzero (mem_bounded_adeles_plus_constants_iff.1 h)
  obtain ⟨η, hη, hMapEq12⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα' inferInstance
  have hGenMem : η ∈ (boundedAdelesPlusConstants D).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun β hβ => by
      have := Submodule.mem_map_of_mem (f := η) hβ
      rwa [hMapEq12, Submodule.mem_bot] at this
  let ω' : Module.Dual k (adeleSpace k F) := ω ∘ₗ (adeleSpace k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (boundedAdelesPlusConstants E).dualAnnihilator ↔ E ≤ W := fun E => mem_adele_annihilator_iff.trans
    ((and_iff_right hω.const).trans
      (Iff.trans ⟨fun a β b => a ⟨β, _, b⟩ b, fun a β => a β⟩ (hω.kill E)))
  obtain ⟨P⟩ : Nonempty (Place2 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + point2 P)).1 (z ▸ zero_mem _) P
  obtain ⟨f, hf⟩ := exists_scalar_of_mem_annihilator ((m (D ⊓ W)).2 inf_le_right)
    (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (bounded_adeles_mono (inf_le_left (a := D))) _)) hGenMem) n
  have hfAux2 : f ∈ combinedStageValue (W - D) := by
    rcases eq_or_ne f 0 with rfl | hfNeZero3
    · exact zero_mem _
    have := dualScalarMap_mem_annihilator_sub (hf ▸ hGenMem) ((mem_riemann_roch_iff_effective (D := principalDivisorOfFunction k f) (inv_ne_zero hfNeZero3)).2 (by
      rw [← principal_divisor_mul (inv_ne_zero hfNeZero3) hfNeZero3, inv_mul_cancel₀ hfNeZero3, principal_divisor_eq_zero_iff.2 ⟨1, map_one _⟩]))
    rw [show dualScalarAction (dualScalarAction ω' f) f⁻¹ = ω' from LinearMap.ext fun β => by simp [dualScalarMap_apply, hfNeZero3], m] at this
    rw [mem_riemann_roch_iff_effective hfNeZero3, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  apply hη
  rw [← hf, dualScalarMap_apply]
  change ω (f • α) = 0
  rw [hres _ ((adeleSpace k F).smul_mem f hα)]
  simpa [mul_comm] using h0 f hfAux2

end FunctionFields
