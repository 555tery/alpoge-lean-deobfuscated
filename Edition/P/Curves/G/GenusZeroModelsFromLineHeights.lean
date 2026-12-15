/- Reading edition
Uses distinct roots of a split polynomial and a generating rational parameter to construct
degree-one marked plane models with height controlled by root differences.
-/

import P.GeometricBounds.D.DiskMeanValueAndAreaFormula
import P.Curves.V.ValuationPointsOnRationalCurves
import P.Curves.M.MarkedNodalFamiliesAndHeightInputs

noncomputable section
namespace ArithmeticCore.SmoothCurveData.MainAssembly
open Polynomial IntermediateField NumberField Height MilnorWood2 Module ProjectiveLineIndex

variable (b : WeightedCopyFamily.BaseIngredients) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
include b

theorem ProjectiveLineIndex.exists_split_generator {P : Pair F} (σ : P.Split2 E n) {u : P.C.field} {f : F[X]} (h : P.IsPolynomial2 u f) :
    ∃ (U : σ.C.field) (α : Fin n → E), f.map (algebraMap F E) = ∏ j, (.X - C (α j)) ∧ Function.Injective α ∧ E⟮U⟯ = ⊤ ∧
      U ∉ localRing2 σ.x.centre2 ∧ ∀ j, VanishesAt2 (σ.y j).centre2 (U - algebraMap E _ (α j)) := by
  obtain ⟨e, he, hWitness, hp, inj, ht⟩ := exists_point_valuation_equiv b σ.C
  obtain ⟨i, hi, top, hr⟩ := b.baseChange7 F E P.C σ.C σ.p σ.change
  have ev (p : F[X]) : i (aeval u p) = aeval (i u) (p.map (algebraMap F E)) :=
    map_aeval_eq_aeval_map (RingHom.ext fun a => (hi a).symm) p u
  have hg : E⟮i u⟯ = ⊤ := eq_top_iff.2 (top ▸ adjoin_le_iff.2 (by
    rintro _ ⟨g, rfl⟩
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F g).1 (h.1 ▸ mem_top)
    exact (mem_adjoin_simple_iff E _).2 ⟨_, _, by rw [map_div₀, ev, ev]⟩))
  have hx : i u ∉ localRing2 σ.x.centre2 := fun c => h.2.1 (σ.point ▸ (hr _ _).1.1 c)
  have m := h.2.2.1.map (algebraMap F E)
  have ignoreExtra (j) : (e (σ.y j).centre2).1.valuation (aeval (i u) (f.map (algebraMap F E))) < 1 := ev f ▸ (hWitness _ _).1
    ((hr _ _).2.2 ((h.2.2.2 f).1 dvd_rfl _ (σ.divisor.ge ⟨j, rfl⟩)))
  have mu (j) := mem_of_monic_valuation_lt_one (e _).2 m (ignoreExtra j)
  choose α hα using fun j => (hp (σ.y j)).2 _ (mu j)
  have hα' (j) : (e (σ.y j).centre2).1.valuation (aeval (i u) (.X - C (α j) : E[X])) < 1 := by simpa using hα j
  have le (j l) (c : α j = α l) := val_le_exp_neg_one_of_lt_one hg (e _).2 (mu j) (e _).2 (mu l) (irreducible_X_sub_C _) (hα' j) (c ▸ hα' l)
  have alphaEmb : Function.Injective α := fun j l c =>
    σ.injective (inj (e.injective (Subtype.ext (le_antisymm (le j l c) (le l j c.symm)))))
  refine ⟨i u, α, eq_of_monic_of_associated m (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    (associated_of_dvd_dvd ?_ (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C alphaEmb) fun j =>
      dvd_iff_isRoot.2 (eval_eq_zero_of_valuation_lt_one (e _).2 (hα j) (ignoreExtra j)))), alphaEmb, hg, hx, fun j => (hWitness _ _).2 (hα j)⟩
  obtain ⟨N, hN⟩ := dvd_pow_of_irreducible_dvd (p := ∏ j, (.X - C (α j))) m.ne_zero fun r hr' ⟨s, hs⟩ => by
    obtain ⟨W, hW, hWMeasurable, l⟩ := exists_refinement4 (ht _ _ hx) hr'.not_isUnit
    obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
    obtain rfl : (e z).1 = W := congrArg _ hz
    obtain ⟨j, rfl⟩ := σ.divisor.le (mem_delta_of_vanishes_polynomial b h ((hr z _).2.1 ((hWitness _ _).2 (by
      rw [ev, hs, mul_comm, map_mul]; exact valuation_mul_lt_one8 (aeval_mem hW hWMeasurable s) l))))
    exact (irreducible_dvd_of_aeval_val_lt_one hW hWMeasurable hr' l (hα' j)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  exact (((b.genus_zero_monic_model F).1 P).2 u f h).1.map.squarefree.isRadical N _ hN

theorem ProjectiveLineIndex.line_model_of_diff_height_le {C : SmoothCurveData E} {x : C.RationalPoint2} {y : Fin n → C.RationalPoint2} {U : C.field} {α : Fin n → E}
    {i j : Fin n} {H : ℝ} (hα : α j ≠ α i) (hU : E⟮U⟯ = ⊤) (hx : U ∉ localRing2 x.centre2)
    (hy : ∀ l, VanishesAt2 (y l).centre2 (U - algebraMap E _ (α l))) (hH : diffHeight2 α ≤ H) :
    BoundedMarkedPlaneModel (insert x (Set.range y)) 1 H := by
  obtain ⟨e, he, hWitness, -, -, ht⟩ := exists_point_valuation_equiv b C
  have h0 := (_root_.map_ne_zero (algebraMap E C.field)).2 (sub_ne_zero.2 hα)
  obtain ⟨z, rfl⟩ : ∃ z, U = algebraMap E _ (α j - α i) * z + algebraMap E _ (α i) :=
    ⟨(U - algebraMap E _ (α i)) / algebraMap E _ (α j - α i), by field_simp; ring⟩
  have hz : z ∉ (e x.centre2).1 := fun c => hx ((he _ _).1 (add_mem (mul_mem ((e _).2 _) c) ((e _).2 _)))
  refine ⟨E, C.field, _, inferInstance, _, inferInstance, inferInstance, .id _, ![z, 0], .X 1, fun _ => rfl, by simp,
    ⟨eq_top_of_mem hU (add_mem (mul_mem (_root_.algebraMap_mem _ _) (subset_adjoin _ _ ⟨0, rfl⟩))
      (_root_.algebraMap_mem _ _)), MvPolynomial.X_ne_zero _, by simp, (MvPolynomial.totalDegree_X _).le⟩,
    ht _ _ (mt (he _ _).2 hz), ?_, ?_⟩
  · simpa [coefficientHeightSum3, MvPolynomial.support_X] using (logHeight_nonneg _).trans hH
  · rintro _ (rfl | ⟨l, rfl⟩)
    · exact ⟨_, he _, .inl hz⟩
    refine ⟨_, he _, .inr ⟨(α l - α i) / (α j - α i), ?_, ?_⟩⟩
    · convert valuation_mul_lt_one8 ((e _).2 (α j - α i)⁻¹) ((hWitness _ _).1 (hy l)) using 2
      rw [map_div₀, map_inv₀, map_sub _ (α l)]; field_simp; simp; ring
    · rw [finrank_self, Nat.cast_one, one_mul, logHeight₁_div_eq_logHeight]
      convert (logHeight_comp_le ![(l, i), (j, i)] _).trans hH using 2
      exact List.ofFn_injective rfl

omit b in
theorem genus_zero_bounds_of_line_height : WeightedCopyFamily.BaseIngredients → GenusZeroBoundsOfLineHeight := fun b n hn => by
  have ne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, two_pos.trans_le hn⟩ := by simp
  refine ⟨fun d ε B h F E _ _ _ _ _ P σ S hd g good m hm => ?_, fun h d => ?_⟩
  · obtain ⟨u, f, hf⟩ := ((b.genus_zero_monic_model F).1 P).1.1 g
    obtain ⟨U, α, e, inj, hU, hx, hy⟩ := exists_split_generator b σ hf
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 (h F E P u f α S hd hf e good)
    intro t s a s' a' h1 h2 h3 h4
    rw [σ.divisor] at h2 h3
    refine (canonical_le_of_shift_vanishing b Approximation3.area_mean_value_inequalities (inj.ne ne) hm hU hx hy t s a s' a' h1 h2 h3 h4).trans ?_
    rw [mul_assoc]
    gcongr
    refine this.trans ?_
    unfold bound
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨B, h⟩ := h d
    refine ⟨1, max 2 B, fun F E _ _ _ _ _ P σ S hd g good => ?_⟩
    obtain ⟨u, f, hf⟩ := ((b.genus_zero_monic_model F).1 P).1.1 g
    obtain ⟨U, α, e, inj, hU, hx, hy⟩ := exists_split_generator b σ hf
    refine line_model_of_diff_height_le b (inj.ne ne) hU hx hy
      (((div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 (h F E P u f α S hd hf e good)).trans ?_)
    unfold bound
    rw [Real.log_abs]
    gcongr <;> simp

end ArithmeticCore.SmoothCurveData.MainAssembly
