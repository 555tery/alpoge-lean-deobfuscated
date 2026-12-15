/- Reading edition
Bounds the number of smooth curve points where a product of linear factors is a nonzero
square, by attaching to each such point a place of the square root extension and invoking
a uniform place count.
-/

module

public import P.Consequences.H.HyperellipticSquareProductReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Polynomial IntermediateField
open ArithmeticResults.Curves2 ArithmeticResults.ConjugateSquareBounds

variable {F : Type} [Field F]

private lemma valuation_algebra_map_eq_one4 {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {c : F} (hc : c ≠ 0) :
    O.valuation (algebraMap F E c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have h3 : O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc 1 = O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) := h3.symm
    _ ≤ O.valuation (algebraMap F E c) * 1 := by gcongr
    _ = O.valuation (algebraMap F E c) := mul_one _

private lemma eq_of_valuation_sub_lt_one {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {x : E} {a b : F}
    (ha : O.valuation (x - algebraMap F E a) < 1) (hb : O.valuation (x - algebraMap F E b) < 1) :
    a = b := by
  by_contra hab
  have h : O.valuation (algebraMap F E (a - b)) < 1 := by
    rw [map_sub, show algebraMap F E a - algebraMap F E b =
      (x - algebraMap F E b) - (x - algebraMap F E a) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hb ha)
  exact h.ne (valuation_algebra_map_eq_one4 hO (sub_ne_zero.2 hab))

private lemma algebraMap_laurent_eq_C (c : F) :
    algebraMap F (LaurentSeries F) c = ((PowerSeries.C c : PowerSeries F) : LaurentSeries F) := by
  change HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) c) = _
  rw [PowerSeries.algebraMap_eq]

private lemma exists_place_over_square_point [CharZero F] {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] (hsmooth : LocalLaurentSeriesEmbedding)
    (hlift : SquareRootLaurentExtension) (hConstExists : LaurentEmbeddingPlace) {G : F[X][X]} {t y : K}
    (hG : importedIsModel G t y) {b : ℕ} (p : Fin b → F × F) {r : E} (hr : K⟮r⟯ = ⊤)
    (hR5 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)))
    {z : F × F} (hz : G.evalEval z.1 z.2 = 0) (hz' : G.derivative.evalEval z.1 z.2 ≠ 0) {q : F}
    (hq : q ≠ 0) (hzEq2 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2) :
    (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ points2 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
  obtain ⟨φ, s, hs, hPhiS, hφt⟩ := hsmooth F K G t y z.1 z.2 hG hz hz'
  let P : PowerSeries F := ∏ i, (PowerSeries.C z.1 + PowerSeries.X - PowerSeries.C (p i).1) *
    (s - PowerSeries.C (p i).2)
  have hPhiProd : φ (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)) =
      (P : LaurentSeries F) := by
    simp only [P, map_prod, map_mul, map_sub, AlgHom.commutes, hφt, hPhiS,
      algebraMap_laurent_eq_C]
  have hP : PowerSeries.constantCoeff P = q ^ 2 := by
    simp [P, map_prod, hs, hzEq2]
  obtain ⟨ψ, hψ⟩ := hlift F K E φ _ r P q hr hR5 hPhiProd hP hq
  obtain ⟨hconst, O, hOSpec5, hO⟩ := hConstExists F E ψ
  refine ⟨hconst, O, hOSpec5, ?_, ?_⟩
  · have h := hO (algebraMap K E t) _ (by rw [hψ, hφt])
    rwa [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at h
  · simpa [hs] using hO (algebraMap K E y) s (by rw [hψ, hPhiS])

private lemma eval_product_linear_factors {K : Type} [Field K] [Algebra F K] {b : ℕ} (p : Fin b → F × F)
    (t y : K) :
    evalBivariate4 (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) t y =
      ∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2) := by
  have hC : (aeval t : F[X] →ₐ[F] K).toRingHom.comp C = algebraMap F K := by
    ext; simp
  rw [evalBivariate4, eval₂_mul, eval₂_C, eval₂_map, hC, Finset.prod_mul_distrib]
  simp [eval₂_finsetProd, map_prod]

private lemma product_linear_factors_degree_le {b : ℕ} (p : Fin b → F × F) :
    DegreeLe2 (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) b := by
  refine ⟨?_, fun i => ?_⟩
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    rw [natDegree_map_eq_of_injective C_injective]
    refine natDegree_prod_le _ _ |>.trans ?_
    simp
  · rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_C_le _ _ |>.trans ?_
    refine natDegree_prod_le _ _ |>.trans ?_
    simp

private lemma square_points_encard_le {n d U : ℕ} (hsmooth : LocalLaurentSeriesEmbedding) (hlift : SquareRootLaurentExtension)
    (hConstExists : LaurentEmbeddingPlace) (hSpan : DoubleCoverSpanningSet) (hGenusAux : DoubleCoverGenusAtLeastTwo)
    (hGrowthLin : DoubleCoverGenusBound) (hRootBound6 : CurvePointCountBound (4 * (4 * n + 1) ^ 3) d U)
    [NumberField F] (hd : finrank ℚ F = d) {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] {G : F[X][X]} {t y : K} (hG : importedIsModel G t y)
    (hirr : Irreducible G) (h2 : 2 ≤ G.natDegree) (hn : DegreeLe2 G n)
    {p : Fin (4 * n + 1) → F × F} (hp : HasGeneralPositionPoints G p) {r : E} (hr : K⟮r⟯ = ⊤)
    (hR5 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) :
    {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U := by
  set S := {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
    ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  have key : ∀ z ∈ S, (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ points2 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
    rintro z ⟨hz, hz', q, hq, hzEq2⟩
    exact exists_place_over_square_point hsmooth hlift hConstExists hG p hr hR5 hz hz' hq hzEq2
  obtain ⟨hSubalg, hSpanEq⟩ := hSpan F K E G t y _ r n hG hn.1 hr hR5
  have hStruct : IsCurveFunctionField F E :=
    ⟨⟨_, hSubalg, Module.finite_def.2 (hSpanEq ▸ Submodule.fg_span (Set.finite_range _))⟩,
      (key z₀ hz₀).1⟩
  have hGenus := hGenusAux n F K E G t y r p hG hirr h2 hn.1 hp hStruct hr hR5
  have hle : genus2 F E ≤ 4 * (4 * n + 1) ^ 3 :=
    hGrowthLin (4 * n + 1) F K E G _ t y r hG
      ⟨hn.1.trans (by omega), fun i => (hn.2 i).trans (by omega)⟩ (product_linear_factors_degree_le p) hr
      (by rw [eval_product_linear_factors]; exact hR5)
  choose! O hOSpec5 hTMem8 hOrbit2 using fun z hz => (key z hz).2
  refine (Set.encard_le_encard_of_injOn (fun z hz => hOSpec5 z hz) fun z hz w hw h => ?_).trans
    (hRootBound6 F hd E hStruct hGenus hle)
  have hw1 : (O z).valuation (algebraMap K E t - algebraMap F E w.1) < 1 := h ▸ hTMem8 w hw
  have hValLtOne : (O z).valuation (algebraMap K E y - algebraMap F E w.2) < 1 := h ▸ hOrbit2 w hw
  exact Prod.ext (eq_of_valuation_sub_lt_one (hOSpec5 z hz).1 (hTMem8 z hz) hw1)
    (eq_of_valuation_sub_lt_one (hOSpec5 z hz).1 (hOrbit2 z hz) hValLtOne)

theorem square_value_points_bound : SquareProductReduction := by
  intro hBase hsmooth hlift hConstExists hSpan hGenusAux hGrowthLin n d U hRootBound6 F _ _ G p hd hirr h2 hn hp
  obtain ⟨K, _, _, t, y, hG⟩ := hBase F G hirr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K)
    (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) two_pos
  have : IsScalarTower F K K⟮r⟯ := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) x)
  have hgen : K⟮AdjoinSimple.gen K r⟯ = ⊤ :=
    lift_injective _ (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  exact square_points_encard_le hsmooth hlift hConstExists hSpan hGenusAux hGrowthLin hRootBound6 hd hG hirr h2 hn hp
    hgen (Subtype.ext (by simpa using hr))

end ArithmeticResults.HyperellipticHeights
