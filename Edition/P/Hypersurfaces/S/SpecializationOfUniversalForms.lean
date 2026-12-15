/- Reading edition
Combines universal form data, substitution identities, valuation criteria and number field
height estimates with auxiliary bounds to establish the specialization statement for
generating coefficient tuples.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.V.ValuationCoefficientsAndHeightConversion

set_option autoImplicit false
open MvPolynomial NumberField
namespace SmoothHypersurfaces2
open ValuationCoefficientBounds
theorem specialization_of_universal_form_data : EliminationExists → SubstitutionLaws → GoodReductionCriterion → UniformFrameExistence → LogFrameSpecializationHeightBound → SizeHeightComparison → TransformedCoefficientSizeTransfer → GenericSpecializationSizeBound := by
  intro hIdem4 hbStep gi fb exists_point_coord sh sp n d K _ _ x d3 top
  obtain ⟨e⟩ := hIdem4 n d
  obtain ⟨ψ, hRelation3⟩ : ∃ ψ : Fin e.s → MvPolynomial (degreeMonomials n d) ℚ, ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : degreeMonomials n d → F), O.valuation (d : F) = 1 →
      (GoodReduction3 O (formOfCoefficients y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := ⟨fun l => val (formOfCoefficients X) (e.φ l), fun F _ _ O y h => by
    refine (gi n d e F O (formOfCoefficients y) (hom y) h).trans (and_congr coeff_sum_monomial_mem_iff (exists_congr fun l => Eq.congr_left (congrArg _ ?_)))
    refine Eq.trans (congrArg (val · _) ?_) (((hbStep n _ (formOfCoefficients X)).2.2.2.2.2.1 F (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] F).toRingHom).2.2.2.1 _)
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (aeval_X y α)))).symm⟩
  have totalVariationDistance : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => valuation_eq_one_iff_unit.2 ⟨h, trivial, trivial⟩
  have d0 : d ≠ 0 := by omega
  by_cases z : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, by simp, fun r => ⟨0, fun F _ _ N y _ hNPos29 go h _ => ?_⟩⟩
    obtain ⟨l, u⟩ := ((hRelation3 F ⊤ y (totalVariationDistance (Nat.cast_ne_zero.2 d0))).1 (go ⊤ (totalVariationDistance (Nat.cast_ne_zero.2 hNPos29.ne')))).2
    exact (z ⟨l, mt (h _) (valuation_eq_one_iff_unit.1 u).1⟩).elim
  have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
      (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
    simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuation_eq_one_iff_unit]
    exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, mem_hom_iff_intertwines o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
  obtain ⟨F₀, hDecomp8, scaleChain⟩ := (hRelation3 K ⊤ x (totalVariationDistance (Nat.cast_ne_zero.2 d0))).2 ⟨fun _ => trivial, z.imp fun _ => totalVariationDistance⟩
  replace scaleChain := ((hbStep n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 scaleChain
  rw [hDecomp8] at scaleChain
  obtain ⟨p, m, τ, f, g, ind, hAtZero3, al, fr⟩ := fb n d ℚ K (formOfCoefficients x) _ d3 (hom x) scaleChain ((Set.toFinite _).image _) fun T u O o v => ⟨formOfCoefficients x, 1,
    (hRelation3 K O x (valuation_eq_one_iff_unit.2 ⟨Nat.cast_ne_zero.2 d0, natCast_mem O d, by simpa using o (d : ℚ)⁻¹⟩)).2 ((tt O o).1 ⟨T, u, v⟩), (hbStep n _ _).1.symm⟩
  obtain ⟨u₀, w, u0, hw, h1⟩ := exists_point_coord K _ e.s p m x ψ τ f top z ind hAtZero3 fun O o => by
    simpa only [tt O o] using fr O o
  choose Q hQ using fun α => den (k := ℚ) (al α)
  obtain ⟨u, u1, h2⟩ := sp n d p K x τ g Q u₀ w top hw hQ
  refine ⟨u * u₀, by rw [map_mul]; exact mul_ne_zero u1 u0, fun r => ?_⟩
  obtain ⟨a, h1⟩ := h1 r
  obtain ⟨b, h2⟩ := h2 r
  obtain ⟨c, quarterMin, h3⟩ := discriminant_estimates_le_bound a (Nat.pos_of_ne_zero d0) b
  refine ⟨c, fun F _ _ N y hr hNPos29 go h ne => ?_⟩
  obtain ⟨H, H1, l1, routing_lower_bound⟩ := h3 N |(discr F : ℝ)| hNPos29 (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have normExponent : ∀ {L : Type} [Field L] {A B : ℝ} {t : L}, A ≤ B → Size2 A t → Size2 B t := fun l s => ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩
  obtain ⟨L, _, _, _, g', rk, s⟩ := h2 F y H hr H1 h ne fun j => normExponent (l1 _ (h1 F y (N * d) hr (Nat.mul_pos hNPos29 (Nat.pos_of_ne_zero d0)) h
    (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (hRelation3 F O y (valuation_nat_mul_eq_one_left (mul_comm N d ▸ v))).1 (go O (valuation_nat_mul_eq_one_left v))) j)) (sh F _).1
  exact ⟨L, _, ‹_›, _, g', rk.trans quarterMin, fun α => normExponent routing_lower_bound (s α)⟩
end SmoothHypersurfaces2
