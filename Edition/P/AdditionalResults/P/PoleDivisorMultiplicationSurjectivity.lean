/- Reading edition
Shows that products of sections with poles bounded by multiples of the pole divisor of x
span the space for the summed multiple, when genus is at least two and n ≥ 2.
-/

module
public import P.AdditionalResults.B.BasePointFreePencilTrick

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

private theorem dim_sub_point_add_one {W D : Divisor3 k F} (hW : IsCanonicalDivisor W) (P : Place2 k F)
    (hD : (W - D + point2 P).degree < 0) : divisorSpaceDimension (D - point2 P) + 1 = divisorSpaceDimension D := by
  have hPoint4 : (point2 P).degree = 1 := by simp
  have e1 : divisorSpaceDimension (W - D) = 0 := by
    rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg ?_, finrank_bot]
    rw [map_add, hPoint4] at hD
    omega
  have e2 : divisorSpaceDimension (W - (D - point2 P)) = 0 := by
    rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg ?_, finrank_bot]
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]
  have h1 := hW D
  have h2 := hW (D - point2 P)
  rw [e1] at h1
  rw [e2, map_sub, hPoint4] at h2
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem valuation_eq_neg_of_not_mem_sub_point {D : Divisor3 k F} {P : Place2 k F} {f : F} (hf : f ∈ combinedStageValue D)
    (hP : f ∉ combinedStageValue (D - point2 P)) : P.ord2 f = -D P := by
  have hfNeZero3 : f ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  rw [mem_riemann_roch_iff_neg_le_order hfNeZero3] at hf
  by_contra hNonzero
  refine hP ((mem_riemann_roch_iff_neg_le_order hfNeZero3).2 fun Q => ?_)
  by_cases hQ : Q = P
  · subst hQ
    have := hf Q
    simp
    omega
  · simpa [Finsupp.single_apply, Ne.symm hQ] using hf Q

private theorem mem_support_of_mem_sub_point {D : Divisor3 k F} {P : Place2 k F} {f : F} (hfNeZero3 : f ≠ 0)
    (h : f ∈ combinedStageValue (D - point2 P)) : P ∈ (principalDivisorOfFunction k f + D).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, principal_divisor_apply]
  have := (mem_riemann_roch_iff_neg_le_order hfNeZero3).1 h P
  simp at this
  omega

theorem exists_pole_sections_without_common_zero {x : F} (hx : IsSeparatingElement k x) {n : ℕ} (hn : 2 ≤ n)
    (hg : 2 ≤ genus2 k F) :
    ∃ s ∈ pluricanonicalSpace k x n, ∃ s' ∈ pluricanonicalSpace k x n, s ≠ 0 ∧ s' ≠ 0 ∧
      ∀ P : Place2 k F, P.ord2 s = -((n : ℤ) • differentialDivisor k x) P ∨ P.ord2 s' = -((n : ℤ) • differentialDivisor k x) P := by
  have hW := isCanonicalDivisor_differentialDivisor hx
  obtain ⟨hIndexWeightEq, -⟩ := hW.indexWeight
  set W := differentialDivisor k x
  set D : Divisor3 k F := (n : ℤ) • W with hD
  have hneg (P : Place2 k F) : (W - D + point2 P).degree < 0 := by
    have e : (W - D + point2 P).degree = (1 - (n : ℤ)) * W.degree + 1 := by
      simp [D, map_sub]
      ring
    rw [e, hIndexWeightEq]
    have h1 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
    nlinarith
  have hProp (P : Place2 k F) : ¬ combinedStageValue D ≤ combinedStageValue (D - point2 P) := fun h => by
    have a := Submodule.finrank_mono h
    have b := dim_sub_point_add_one hW P (hneg P)
    unfold divisorSpaceDimension at b
    omega
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place2 k F))
  have hbot : combinedStageValue D ≠ ⊥ := fun h => hProp P₀ (h ▸ bot_le)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let p : Option (principalDivisorOfFunction k s + D).support → Submodule k (combinedStageValue D) := fun i =>
    i.elim ⊥ fun P => (combinedStageValue (D - point2 P.1)).comap (combinedStageValue D).subtype
  have hcov : ⋃ i, (p i : Set (combinedStageValue D)) ≠ Set.univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    rcases i with _ | P
    · have : (⟨s, hs⟩ : combinedStageValue D) ∈ (⊥ : Submodule k (combinedStageValue D)) := by
        simp only [p, Option.elim] at hi
        rw [hi]
        trivial
      exact hs0 (by simpa using this)
    · exact hProp P.1 (Submodule.comap_subtype_eq_top.1 hi)
  obtain ⟨v, hWitness⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcov
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at hWitness
  have hNz2 : (v : F) ≠ 0 := fun h => hWitness none (by simp [p, Subtype.ext_iff, h])
  refine ⟨s, hs, v, v.2, hs0, hNz2, fun P => ?_⟩
  by_cases h : s ∈ combinedStageValue (D - point2 P)
  · right
    refine valuation_eq_neg_of_not_mem_sub_point v.2 fun hv' => hWitness (some ⟨P, mem_support_of_mem_sub_point hs0 h⟩) ?_
    simpa [p] using hv'
  · exact Or.inl (valuation_eq_neg_of_not_mem_sub_point hs h)

theorem span_mul_pole_spaces_eq {x : F} (hx : IsSeparatingElement k x) {n m : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    (hg : 2 ≤ genus2 k F) :
    Submodule.span k (Set.image2 (· * ·) (pluricanonicalSpace k x n : Set F) (pluricanonicalSpace k x m)) = pluricanonicalSpace k x (n + m) := by
  obtain ⟨s, hs, s', hs', hs0, hsPos, hVanish⟩ := exists_pole_sections_without_common_zero hx hn hg
  have hW := isCanonicalDivisor_differentialDivisor hx
  obtain ⟨hIndexWeightEq, -⟩ := hW.indexWeight
  set W := differentialDivisor k x
  have hsum : (m : ℤ) • W + (n : ℤ) • W = ((n + m : ℕ) : ℤ) • W := by
    push_cast
    rw [← add_smul, add_comm (m : ℤ)]
  have hEvalZero : divisorSpaceDimension (W - (m : ℤ) • W + (n : ℤ) • W) = 0 := by
    rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg ?_, finrank_bot]
    have e : (W - (m : ℤ) • W + (n : ℤ) • W).degree = (1 - (m : ℤ) + n) * W.degree := by
      simp [map_sub]
      ring
    rw [e, hIndexWeightEq]
    have h1 : (n : ℤ) + 2 ≤ m := by exact_mod_cast hm
    have h2 : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
    nlinarith
  have key := space_add_eq_sup_of_base_point_free (D := (m : ℤ) • W) (D' := (n : ℤ) • W) hW hs hs' hs0 hsPos hVanish hEvalZero
  rw [hsum] at key
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := mul_mem_combinedStageValue ha hb
    rwa [add_comm, hsum] at this
  · change combinedStageValue _ ≤ _
    rw [key]
    refine sup_le ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s, hs, b, hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s', hs', b, hb, rfl⟩

end FunctionFields
