/- Reading edition
Proves openness of regular and unit loci on integral schemes, characterizes vanishing
through stalk maximal ideals and compares local rings under specialization.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace RationalFunctionLocalRings

open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma genericPoint_mem_of_mem_open {U : X.Opens} {z : X} (hz : z ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_open U.isOpen hz

lemma algebraMap_germ_eq_generic_germ {U : X.Opens} {z : X} (hz : z ∈ U) (h : genericPoint X ∈ U)
    (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.germ_stalkSpecializes_apply hz _ a

lemma algebraMap_stalkSpecializes {y z : X} (h : z ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
  simp only [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.stalkSpecializes_comp_apply _ _ a

lemma algebra_map_injective (z : X) :
    Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
  IsFractionRing.injective _ _

lemma isUnitAt_algebraMap_iff2 {z : X} (a : X.presheaf.stalk z) :
    IsUnitAt2 z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔ IsUnit a := by
  constructor
  · rintro ⟨hNonzero, -, b, hb⟩
    refine IsUnit.of_mul_eq_one b (algebra_map_injective z ?_)
    have h0 : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 := hNonzero
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨(map_ne_zero_iff _ (algebra_map_injective z)).2 u.ne_zero, ⟨_, rfl⟩, ⟨(u⁻¹ : _), ?_⟩⟩
    exact map_units_inv (algebraMap (X.presheaf.stalk z) X.functionField) u

lemma vanishes_at_iff_mem_maximal_ideal {z : X} (a : X.presheaf.stalk z) :
    VanishesAt2 z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [← algebra_map_injective z hba]
  · exact fun ha => ⟨a, ha, rfl⟩

lemma isOpen_regular_locus (f : X.functionField) : IsOpen {z | f ∈ localRing2 z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨a, rfl⟩
  obtain ⟨U, hz, s, rfl⟩ := X.presheaf.exists_germ_eq (x := z) a
  refine ⟨U, fun w hw => ⟨X.presheaf.germ U w hw s, ?_⟩, U.isOpen, hz⟩
  rw [algebraMap_germ_eq_generic_germ hw (genericPoint_mem_of_mem_open hw), algebraMap_germ_eq_generic_germ hz (genericPoint_mem_of_mem_open hz)]

end RationalFunctionLocalRings

theorem local_ring_properties : LocalRingStep := by
  intro _ X _
  refine ⟨fun f => ⟨RationalFunctionLocalRings.isOpen_regular_locus f, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_const.and ((RationalFunctionLocalRings.isOpen_regular_locus f).and (RationalFunctionLocalRings.isOpen_regular_locus f⁻¹))
  · rintro z ⟨a, rfl⟩
    rw [RationalFunctionLocalRings.isUnitAt_algebraMap_iff2, RationalFunctionLocalRings.vanishes_at_iff_mem_maximal_ideal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  · rintro y z h _ ⟨a, rfl⟩
    exact ⟨_, RationalFunctionLocalRings.algebraMap_stalkSpecializes h a⟩
  · intro U h a z hz
    rw [← RationalFunctionLocalRings.algebraMap_germ_eq_generic_germ hz h, RationalFunctionLocalRings.isUnitAt_algebraMap_iff2,
      AlgebraicGeometry.Scheme.mem_basicOpen X a z hz]
    exact ⟨⟨_, rfl⟩, Iff.rfl⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
