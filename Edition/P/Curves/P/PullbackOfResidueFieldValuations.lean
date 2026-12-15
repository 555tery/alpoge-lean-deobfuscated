/- Reading edition
Pulls a valuation ring back through a surjective map from a valuation ring to a field and
characterizes membership and valuation one in the resulting ring.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace valuation_pullback_through_residue

theorem valuation_eq_one_iff4 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff (x⁻¹), map_inv₀]
  constructor
  · intro h
    refine ⟨?_, h.le, by rw [h, inv_one]⟩
    rintro rfl
    simp at h
  · rintro ⟨h0, h1, h2⟩
    have hpos : 0 < A.valuation x := by
      rw [pos_iff_ne_zero, Ne, map_eq_zero]
      exact h0
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem map_mul_eq_one_of_coe_mul_eq_one {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (g h : V) (hgh : g.1 * h.1 = 1) : ρ g * ρ h = 1 := by
  rw [← map_mul]
  have : g * h = 1 := Subtype.ext hgh
  rw [this, map_one]

theorem exists_inv_mem_and_map_inv {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hKer : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1) (g : V) (hg : ρ g ≠ 0) :
    ∃ h : g.1⁻¹ ∈ V, ρ ⟨g.1⁻¹, h⟩ = (ρ g)⁻¹ := by
  have h1 : V.valuation g.1 = 1 :=
    le_antisymm (V.valuation_le_one g) (not_lt.1 fun h => hg ((hKer g).2 h))
  obtain ⟨h0, -, hinv⟩ := (valuation_eq_one_iff4 V g.1).1 h1
  refine ⟨hinv, ?_⟩
  exact eq_inv_of_mul_eq_one_right (map_mul_eq_one_of_coe_mul_eq_one ρ g ⟨g.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0))

end valuation_pullback_through_residue

theorem valuation_pullback_through_residue : Estimates8 := by
  intro K L _ _ V ρ Q hρ
  have hm : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hKer : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := by
    intro f
    rw [← V.valuation_lt_one_iff, ← hm, RingHom.mem_ker]
  refine ⟨hKer, ?_⟩
  let S : Subring K := (Q.toSubring.comap ρ).map V.toSubring.subtype
  have hMemSIff : ∀ x : K, x ∈ S ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨h, hq⟩
      exact ⟨⟨x, h⟩, hq, rfl⟩
  have key : ∀ g : V, g.1 ∈ S ∨ g.1⁻¹ ∈ S := by
    intro g
    by_cases hg : ρ g = 0
    · left
      exact (hMemSIff g.1).2 ⟨g.2, by rw [hg]; exact Q.zero_mem⟩
    · obtain ⟨hinv, hCompat⟩ := valuation_pullback_through_residue.exists_inv_mem_and_map_inv ρ hKer g hg
      rcases Q.mem_or_inv_mem (ρ g) with hq | hq
      · left
        exact (hMemSIff g.1).2 ⟨g.2, hq⟩
      · right
        exact (hMemSIff _).2 ⟨hinv, by rw [hCompat]; exact hq⟩
  let W : ValuationSubring K := ValuationSubring.ofSubring S fun x => by
    rcases V.mem_or_inv_mem x with hx | hx
    · exact key ⟨x, hx⟩
    · rcases key ⟨x⁻¹, hx⟩ with h | h
      · exact Or.inr h
      · left
        simpa using h
  have hMemW7 : ∀ x : K, x ∈ W ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := hMemSIff
  refine ⟨W, fun x hx => ((hMemW7 x).1 hx).1, fun f => ⟨?_, ?_⟩⟩
  · rw [hMemW7]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨f.2, h⟩⟩
  · rw [valuation_pullback_through_residue.valuation_eq_one_iff4, valuation_pullback_through_residue.valuation_eq_one_iff4,
      hMemW7, hMemW7]
    constructor
    · rintro ⟨h0, ⟨_, hq⟩, ⟨hinv, hq'⟩⟩
      have hProdBound := valuation_pullback_through_residue.map_mul_eq_one_of_coe_mul_eq_one ρ f ⟨f.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0)
      have hNonzero : ρ f ≠ 0 := left_ne_zero_of_mul_eq_one hProdBound
      refine ⟨hNonzero, hq, ?_⟩
      rw [← eq_inv_of_mul_eq_one_right hProdBound]
      exact hq'
    · rintro ⟨hNonzero, hq, hq'⟩
      have h0 : f.1 ≠ 0 := by
        intro h
        apply hNonzero
        have : f = 0 := Subtype.ext h
        rw [this, map_zero]
      obtain ⟨hinv, hCompat⟩ := valuation_pullback_through_residue.exists_inv_mem_and_map_inv ρ hKer f hNonzero
      exact ⟨h0, ⟨f.2, hq⟩, ⟨hinv, by rw [hCompat]; exact hq'⟩⟩

end ArithmeticCore.SmoothCurveData
