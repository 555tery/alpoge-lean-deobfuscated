/- Reading edition
Represents integral rational functions with denominators of valuation one and uses frame
valuation bounds to establish integrality of coordinates and minimal polynomial
coefficients.
-/

module
public import P.Arithmetic.R.ResidueIndependentFrameValuations

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

variable {x : L}

theorem exists_integral_fraction_unit_denom (hx : Transcendental residueField6 (R.residueMap8 x)) {c : L} (hc : c ∈ k⟮x⟯)
    (hW : c ∈ R.W) : ∃ a b : R.baseValuationSubring[X], R.valuation4 (aeval x b) = 1 ∧ c = aeval x a / aeval x b := by
  classical
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k _).mp hc
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨-, i, hi⟩ := valuation_aeval_eq_max_coeff (R := R) hx s
  have hsi : s.coeff i ≠ 0 := by
    intro h0
    apply hs
    rw [← Valuation.zero_iff R.valuation4, hi, h0, map_zero, map_zero]
  have hu : algebraMap k L (s.coeff i)⁻¹ ≠ 0 := by simpa using hsi
  have hs' : R.valuation4 (aeval x (C (s.coeff i)⁻¹ * s)) = 1 := by
    rw [map_mul, aeval_C, map_mul, hi, ← map_mul, ← map_mul, inv_mul_cancel₀ hsi, map_one, map_one]
  have hq : aeval x r / aeval x s = aeval x (C (s.coeff i)⁻¹ * r) / aeval x (C (s.coeff i)⁻¹ * s) := by
    simp only [map_mul, aeval_C]
    rw [mul_div_mul_left _ _ hu]
  have hs0 : aeval x (C (s.coeff i)⁻¹ * s) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs'
    exact zero_ne_one hs'
  have hr' : R.valuation4 (aeval x (C (s.coeff i)⁻¹ * r)) ≤ 1 := by
    have : aeval x (C (s.coeff i)⁻¹ * r) = aeval x r / aeval x s * aeval x (C (s.coeff i)⁻¹ * s) := by
      rw [hq, div_mul_cancel₀ _ hs0]
    rw [this, map_mul, hs', mul_one]
    exact mem_iff_valuation_le_one.mp hW
  have hcoeff : ∀ p : k[X], R.valuation4 (aeval x p) ≤ 1 → ∀ j, p.coeff j ∈ R.baseValuationSubring := fun p hp j =>
    ValuationSubring.mem_comap.mpr
      (mem_iff_valuation_le_one.mpr (((valuation_aeval_eq_max_coeff (R := R) hx p).1 j).trans hp))
  obtain ⟨a, ha, -⟩ := exists_poly_lift_of_coeff_mem (hcoeff _ hr')
  obtain ⟨b, hb, -⟩ := exists_poly_lift_of_coeff_mem (hcoeff _ hs'.le)
  refine ⟨a, b, ?_, ?_⟩
  · rw [← aeval_map_algebraMap k, hb, hs']
  · rw [hq, ← ha, ← hb, aeval_map_algebraMap, aeval_map_algebraMap]

theorem reduce_mem_simple_field (hx : Transcendental residueField6 (R.residueMap8 x)) {c : L} (hc : c ∈ k⟮x⟯) :
    R.residueMap8 c ∈ residueField6⟮R.residueMap8 x⟯ := by
  by_cases hW : c ∈ R.W
  · obtain ⟨a, b, hb, rfl⟩ := exists_integral_fraction_unit_denom hx hc hW
    have hxW : x ∈ R.W := mem_iff_valuation_le_one.mpr (valuation_eq_one_of_transcendental hx).le
    rw [(div_mem_and_reduce_div (aeval_mem_and_reduce_aeval hxW a).1 hb).2, (aeval_mem_and_reduce_aeval hxW a).2, (aeval_mem_and_reduce_aeval hxW b).2]
    have hmem : ∀ p : residueField6[X], aeval (R.residueMap8 x) p ∈ residueField6⟮R.residueMap8 x⟯ := fun p =>
      algebra_adjoin_le_adjoin residueField6 _ (aeval_mem_adjoin_singleton residueField6 _)
    exact div_mem (hmem _) (hmem _)
  · rw [reduce_of_not_mem hW]
    exact zero_mem _

variable {ι : Type} [Fintype ι] {y : ι → L}

theorem IsFrame2.valuation_coeff_le_valuation_sum (h : R.IsFrame2 x y) (c : ι → k⟮x⟯) (j : ι) :
    R.valuation4 (c j : L) ≤ R.valuation4 (∑ j, c j • y j) := by
  refine valuation_coeff_le_of_residue_indep (M := k⟮x⟯) h.mem (fun s d hd i hi => ?_) Finset.univ c
    (Finset.mem_univ j)
  have hmem : ∀ i, R.residueMap8 (d i : L) ∈ residueField6⟮R.residueMap8 x⟯ := fun i =>
    reduce_mem_simple_field h.regular4.transcendental (d i).2
  have := linearIndependent_iff'.mp h.linearIndependent s (fun i => ⟨_, hmem i⟩) hd i hi
  exact congrArg Subtype.val this

theorem IsFrame2.sum_mem_iff (h : R.IsFrame2 x y) (c : ι → k⟮x⟯) :
    ∑ j, c j • y j ∈ R.W ↔ ∀ j, (c j : L) ∈ R.W := by
  constructor
  · intro hs j
    exact mem_iff_valuation_le_one.mpr ((h.valuation_coeff_le_valuation_sum c j).trans (mem_iff_valuation_le_one.mp hs))
  · intro hc
    refine R.W.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hc j) (h.mem j)

theorem IsFrame2.exists_coeffs_of_fibrewise_span [hasGraphSizeBound k L] (h : R.IsFrame2 x y) {f : L} (hf : f ∈ R.W) :
    ∃ c : ι → k⟮x⟯, (∀ j, (c j : L) ∈ R.W) ∧ f = ∑ j, c j • y j := by
  have hmem : f ∈ Submodule.span k⟮x⟯ (Set.range y) := by
    rw [h.span_eq_top3]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮x⟯).mp hmem
  exact ⟨c, (h.sum_mem_iff c).mp (hc ▸ hf), hc.symm⟩

theorem IsFrame2.minpoly_coeff_mem [hasGraphSizeBound k L] (h : R.IsFrame2 x y) {f : L} (hf : f ∈ R.W) (i : ℕ) :
    ((minpoly k⟮x⟯ f).coeff i : L) ∈ R.W := by
  set O : ValuationSubring k⟮x⟯ := R.W.comap (algebraMap k⟮x⟯ L)
  let N : Submodule O L := Submodule.span O (Set.range y)
  have hN : ∀ g ∈ R.W, g ∈ N := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := h.exists_coeffs_of_fibrewise_span hg
    refine Submodule.sum_mem _ fun j _ => ?_
    have : c j • y j = (⟨c j, ValuationSubring.mem_comap.mpr (hc j)⟩ : O) • y j := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hSubschemeNoetherian : ∀ g ∈ N, g ∈ R.W := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      exact h.mem j
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a g _ hg =>
      rw [Algebra.smul_def]
      exact mul_mem (ValuationSubring.mem_comap.mp a.2) hg
  have hint : IsIntegral O f := by
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range y)) f fun g hg => ?_
    · intro hb
      have h1 := hN 1 R.W.one_mem
      rw [hb, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · exact hN _ (mul_mem hf (hSubschemeNoetherian g hg))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hint, coeff_map]
  exact ValuationSubring.mem_comap.mp ((minpoly O f).coeff i).2

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
