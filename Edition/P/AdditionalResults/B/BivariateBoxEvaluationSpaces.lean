/- Reading edition
Studies the span of evaluation functions of bivariate polynomials of bounded bidegree,
computing restricted dimensions on grids and lines, and instantiates closure, generic
fibre, interpolation and curve intersection count statements.
-/

import Mathlib
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements
import P.AdditionalResults.D.DivisibilityAndRestrictionToCurves

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

namespace C

section Helpers

variable {L : Type} [Field L]

noncomputable def evalLinearMap2 : L[X][X] →ₗ[L] (L × L → L) where
  toFun G := TwoEmbeddingInterpolation.ev G
  map_add' G H := by
    funext z
    exact evalEval_add _ _ G H
  map_smul' c G := by
    funext z
    simp [TwoEmbeddingInterpolation.ev, evalEval_smul]

theorem evalLinearMap_apply (G : L[X][X]) : evalLinearMap2 G = TwoEmbeddingInterpolation.ev G := rfl

theorem boxEvalSpan_eq_map (p q : ℕ) : TwoEmbeddingInterpolation.boxEvalSpan L p q = (boxSubmodule (L := L) p q).map evalLinearMap2 := by
  unfold TwoEmbeddingInterpolation.boxEvalSpan
  have : (TwoEmbeddingInterpolation.ev '' (box p q : Set L[X][X])) =
      (evalLinearMap2 : L[X][X] →ₗ[L] (L × L → L)) '' ((boxSubmodule (L := L) p q : Set L[X][X])) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]

theorem mem_boxEvalSpan_iff {p q : ℕ} {φ : L × L → L} :
    φ ∈ TwoEmbeddingInterpolation.boxEvalSpan L p q ↔ ∃ G ∈ box p q, TwoEmbeddingInterpolation.ev G = φ := by
  rw [boxEvalSpan_eq_map, Submodule.mem_map]
  exact Iff.rfl

theorem growthRate_eq_finrank_restricted (Z : Finset (L × L)) (p q : ℕ) :
    TwoEmbeddingInterpolation.growthRate (TwoEmbeddingInterpolation.boxEvalSpan L p q) Z = Module.finrank L (restrictedBoxSpace (Z : Set (L × L)) p q) := by
  unfold TwoEmbeddingInterpolation.growthRate
  rw [boxEvalSpan_eq_map, ← Submodule.map_comp]
  rfl

theorem finrank_restricted_of_unisolvent (S : Set (L × L)) (p q : ℕ)
    (h : ∀ G ∈ box p q, (∀ z ∈ S, G.evalEval z.1 z.2 = 0) → G = 0) :
    Module.finrank L (restrictedBoxSpace S p q) = (p + 1) * (q + 1) := by
  obtain ⟨T, hT, hrange⟩ : ∃ T : boxSubmodule (L := L) p q →ₗ[L] (S → L),
      (∀ G, T G = evalOnLinearMap S (G : L[X][X])) ∧ LinearMap.range T = restrictedBoxSpace S p q :=
    ⟨(evalOnLinearMap S).comp (boxSubmodule p q).subtype, fun G => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    apply Subtype.ext
    exact h G (mem_boxSubmodule_iff.mp G.2) (fun z hz => by
      have := congrFun hG ⟨z, hz⟩
      rw [hT] at this
      exact this)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, TwoEmbeddingInterpolation.finrank_bidegree_space]

theorem evalEval_eq_swap_eval (G : L[X][X]) (x y : L) :
    G.evalEval x y = ((Bivariate.swap G).map (evalRingHom y)).eval x := by
  rw [eval_map_eq_eval_eval, evalEval_swap]

theorem swap_eval_natDegree_le (G : L[X][X]) (y : L) :
    ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ degreeInX G :=
  natDegree_map_le

theorem finrank_restricted_line {p q : ℕ} (A : Finset L) (hA : p < A.card) (y : L) :
    Module.finrank L (restrictedBoxSpace ((A ×ˢ {y} : Finset (L × L)) : Set (L × L)) p q) = p + 1 := by
  set S : Set (L × L) := ((A ×ˢ {y} : Finset (L × L)) : Set (L × L))
  obtain ⟨T, hT, hrange⟩ : ∃ T : degreeLT L (p + 1) →ₗ[L] (S → L),
      (∀ g, T g = evalOnLinearMap S (C (g : L[X]))) ∧
        LinearMap.range T = (degreeLT L (p + 1)).map ((evalOnLinearMap S).comp constCoeffLinear) :=
    ⟨((evalOnLinearMap S).comp constCoeffLinear).comp (degreeLT L (p + 1)).subtype, fun g => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]⟩
  have hS : ∀ z ∈ S, z.2 = y ∧ z.1 ∈ A := by
    intro z hz
    simp only [S, Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Finset.mem_coe,
      Set.mem_singleton_iff] at hz
    exact ⟨hz.2, hz.1⟩
  have heq : restrictedBoxSpace S p q = (degreeLT L (p + 1)).map ((evalOnLinearMap S).comp constCoeffLinear) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨(Bivariate.swap G).map (evalRingHom y), ?_, ?_⟩
      · rw [mem_degreeLT]
        have hd : ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ p :=
          (swap_eval_natDegree_le G y).trans (mem_boxSubmodule_iff.mp hG).1
        exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
      · funext z
        obtain ⟨hz2, -⟩ := hS z z.2
        show (C ((Bivariate.swap G).map (evalRingHom y))).evalEval (z : L × L).1 (z : L × L).2 =
          G.evalEval (z : L × L).1 (z : L × L).2
        rw [evalEval_C, evalEval_eq_swap_eval G _ _, hz2]
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨C g, ?_, rfl⟩
      exact box_mono le_rfl (Nat.zero_le q) (C_mem_box_natDegree (natDegree_le_of_mem_degreeLT hg))
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
    · intro x hx
      have hxS : (x, y) ∈ S := by
        simp [S, hx]
      have := congrFun hg ⟨(x, y), hxS⟩
      rw [hT] at this
      change (C (g : L[X])).evalEval x y = 0 at this
      rwa [evalEval_C] at this
    · exact (natDegree_le_of_mem_degreeLT g.2).trans_lt hA
  rw [heq, ← hrange, LinearMap.finrank_range_of_inj hinj,
    (Polynomial.degreeLTEquiv L (p + 1)).finrank_eq, Module.finrank_fin_fun]

end Helpers

theorem box_closure_properties : TwoEmbeddingInterpolation.Resultant3.BoxPolynomialBasics := by
  intro L _ p q p' q' G H
  refine ⟨fun hG hH => mul_mem_box hG hH, fun hG hH => (boxSubmodule p q).add_mem hG hH,
    fun c hG => (boxSubmodule p q).smul_mem c hG, swap_mem_box_iff.symm,
    fun hG hH => ⟨xDegree_mul hG hH, yDegree_mul hG hH⟩,
    ⟨fun h => ⟨h.2, xDegree_le_iff.mp h.1⟩, fun h => ⟨xDegree_le_iff.mpr h.2, h.1⟩⟩,
    fun z => evalEval_swap _ _ G, xDegree_swap G, yDegree_swap G, fun m h => isCurve_swap_iff.mpr h, ?_,
    fun φ => mem_boxEvalSpan_iff⟩
  have : Submodule.span L (box p q : Set L[X][X]) = boxSubmodule p q :=
    Submodule.span_eq (boxSubmodule p q)
  rw [this, TwoEmbeddingInterpolation.finrank_bidegree_space]

theorem generic_fiber_properties : TwoEmbeddingInterpolation.Resultant3.CurveFiberRootFacts := by
  intro L _ m SampleDomain x hPointProp
  classical
  have hNonzero : TwoEmbeddingInterpolation.eval2 SampleDomain x ≠ 0 := map_eval_ne_zero hPointProp x
  refine ⟨hNonzero, ?_, ?_⟩
  · unfold TwoEmbeddingInterpolation.periodPoints2
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  · intro y
    unfold TwoEmbeddingInterpolation.periodPoints2
    simp only [Multiset.mem_toFinset]
    rw [mem_roots hNonzero, IsRoot.def]
    exact eval_map_eq_eval_eval x y SampleDomain ▸ Iff.rfl

theorem grid_interpolation_properties : TwoEmbeddingInterpolation.Resultant3.ProductGridVanishing := by
  intro L _ p q A B hA
  refine ⟨fun hB => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · intro G hG h
    exact eq_zero_of_vanish_on_grid hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩))
  · rw [growthRate_eq_finrank_restricted]
    apply finrank_restricted_of_unisolvent
    intro G hG h
    exact eq_zero_of_vanish_on_grid hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (by
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨hx, hy⟩))
  · rw [growthRate_eq_finrank_restricted]
    exact finrank_restricted_line A hA y
  · intro G hG h x
    have hg : (Bivariate.swap G).map (evalRingHom y) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
      · intro x' hx'
        rw [← evalEval_eq_swap_eval]
        exact h x' hx'
      · exact ((swap_eval_natDegree_le G y).trans hG.1).trans_lt hA
    show G.evalEval x y = 0
    rw [evalEval_eq_swap_eval, hg, eval_zero]

theorem product_basis_span_eq_box : TwoEmbeddingInterpolation.Resultant3.ProductBasisSpansBox := by
  intro L ι _ k g g' hg hg'
  rw [boxEvalSpan_eq_map, ← span_product_basis_eq_box g g' hg hg', Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a z
  simp [evalLinearMap_apply, TwoEmbeddingInterpolation.ev, evalEval_mul, evalEval_C, evalEval_map_C]

end C

theorem C.exists_ne_zero_dvd_of_finrank_lt : TwoEmbeddingInterpolation.Resultant3.exists_ne_zero_dvd_of_finrank_lt2 := by
  intro L W _ _ _ _ SampleDomain p q ψ hPointProp hp hq hps hW
  refine TwoEmbeddingInterpolation.exists_ne_zero_dvd_of_finrank_lt2 hPointProp hp hq ψ hps ?_
  have hYX : (p + 1 - degreeInX SampleDomain) * (q + 1 - yDegree SampleDomain) ≤ (p + 1) * (q + 1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  generalize (p + 1) * (q + 1) = X at hW hYX ⊢
  generalize (p + 1 - degreeInX SampleDomain) * (q + 1 - yDegree SampleDomain) = Y at hW hYX ⊢
  generalize Module.finrank L W = F at hW ⊢
  omega

theorem C.curve_intersection_count_bound : TwoEmbeddingInterpolation.Resultant3.card_common_zeros_le_of_not_dvd := by
  intro L _ m p q SampleDomain G Z hPointProp hG hdvd hDataZ
  exact TwoEmbeddingInterpolation.card_common_zeros_le_of_not_dvd hPointProp hG hdvd Z hDataZ

theorem C.fibre_interpolation_transfer : TwoEmbeddingInterpolation.Resultant3.curve_evaluation_finrank := by
  intro L _ m k SampleDomain Z hPointProp hk hDataZ hcard
  have h := (TwoEmbeddingInterpolation.curve_evaluation_finrank hPointProp (Z := (Z : Set (L × L))) (fun z hz => hDataZ z hz) Z subset_rfl hcard hk).2
  have hab : degreeInX SampleDomain * yDegree SampleDomain ≤ (degreeInX SampleDomain + yDegree SampleDomain) * (k + 1) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (by have := hPointProp.2.2.2.2; omega)
  rw [C.growthRate_eq_finrank_restricted, h]
  exact Nat.sub_add_cancel hab

end TwoEmbeddingInterpolation
