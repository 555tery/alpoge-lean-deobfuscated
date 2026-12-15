/- Reading edition
Embeds automorphisms fixing a subfield into the rational Galois group, identifies the
image and recovers suitable mapped subgroups from their fixed fields.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic.ArithmeticAuxiliaries

open NumberField Module IntermediateField

noncomputable def toRatAlgAut (k : ComplexSubfield) : absoluteGaloisGroup k →* (AlgNumbers ≃ₐ[ℚ] AlgNumbers) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem galois_inclusion_injective (k : ComplexSubfield) : Function.Injective (toRatAlgAut k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem range_galois_inclusion (k : ComplexSubfield) : (toRatAlgAut k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixing_subgroup_fixed_field_map {k : ComplexSubfield} [NumberField k] {N : Subgroup (absoluteGaloisGroup k)}
    (hN : ContainsFiniteStabilizer N) :
    (fixedField (N.map (toRatAlgAut k))).fixingSubgroup = N.map (toRatAlgAut k) := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set AlgNumbers)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set AlgNumbers)).fixingSubgroup ≤ N.map (toRatAlgAut k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (toRatAlgAut k), Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end AbelianVarietyArithmetic.ArithmeticAuxiliaries
