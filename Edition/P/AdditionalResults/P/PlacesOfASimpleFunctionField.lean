/- Reading edition
Parametrizes places of a simple function field by constants and infinity, identifies the
generator’s unique pole and describes orders above its translated zeros.
-/

module
public import P.AdditionalResults.P.PlaceSumsOverSimpleFieldFibers

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem adjoinSimple_gen_eq_top (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem places_equiv_option_valuation_spec {x : F} (hx : IsSeparatingElement k x) :
    have := functionField_adjoin_simple (k := k) hx
    ∃ e : Option k ≃ Place2 k k⟮x⟯, ∀ (c : k) (b : Place2 k k⟮x⟯),
      b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := functionField_adjoin_simple (k := k) hx
  obtain ⟨e, -, he⟩ := exists_equiv_places_of_generator (adjoinSimple_gen_eq_top (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← principal_divisor_apply, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem places_equiv_option_valuation_bounds {x : F} (hx : IsSeparatingElement k x) :
    have := functionField_adjoin_simple (k := k) hx
    ∃ e : Option k ≃ Place2 k k⟮x⟯, ∀ (c : k) (b : Place2 k k⟮x⟯),
      (b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := functionField_adjoin_simple (k := k) hx
  obtain ⟨e, he⟩ := places_equiv_option_valuation_spec hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : IsSeparatingElement k x)
include hx

theorem existsUnique_pole_place :
    have := functionField_adjoin_simple (k := k) hx
    ∃! b : Place2 k k⟮x⟯, b.ord2 (AdjoinSimple.gen k x) < 0 ∧ b.ord2 (AdjoinSimple.gen k x) = -1 := by
  have := functionField_adjoin_simple (k := k) hx
  obtain ⟨e, he⟩ := places_equiv_option_valuation_bounds hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem residue_over_pole_place (Q : Place2 k F) :
    have := functionField_adjoin_simple (k := k) hx
    haveI : Nonempty (Place2 k k⟮x⟯) := inferInstance
    ∀ b : Place2 k k⟮x⟯, b.ord2 (AdjoinSimple.gen k x) < 0 →
      ((placeRestriction x).upper_companion Q = b ↔ Q.ord2 x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := places_equiv_option_valuation_bounds hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (placeRestriction x).order_map Q (AdjoinSimple.gen k x)
  have hp := (placeRestriction x).ramification_index_pos Q
  change Q.ord2 x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem existsUnique_zero_place (c : k) :
    have := functionField_adjoin_simple (k := k) hx
    ∃! b : Place2 k k⟮x⟯, 0 < b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := functionField_adjoin_simple (k := k) hx
  obtain ⟨e, he⟩ := places_equiv_option_valuation_bounds hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem residue_over_zero_place (c : k) (Q : Place2 k F) :
    have := functionField_adjoin_simple (k := k) hx
    haveI : Nonempty (Place2 k k⟮x⟯) := inferInstance
    ∀ b : Place2 k k⟮x⟯, 0 < b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((placeRestriction x).upper_companion Q = b ↔ 0 < Q.ord2 (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := places_equiv_option_valuation_bounds hx
  have h := he c
  have hm := (placeRestriction x).order_map Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (placeRestriction x).ramification_index_pos Q
  have hφ : (placeRestriction x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end FunctionFields
