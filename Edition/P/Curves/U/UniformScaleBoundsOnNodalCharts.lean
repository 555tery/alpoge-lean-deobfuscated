/- Reading edition
Combines specialization height estimates, bounded set arithmetic and uniqueness of point
values to obtain uniform scale bounds on nodal family charts.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace UniformChartScaleBounds
open CategoryTheory AlgebraicGeometry

theorem has_value_at_unique2 (hGramIntegral : PointEvaluationProperties) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    {p : Spec (.of L) ⟶ X} {f : X.functionField} {z z' : L} (h : HasValueAt p f z) (h' : HasValueAt p f z') :
    z = z' := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := hGramIntegral X L p
  obtain ⟨a, rfl⟩ := (hψ f z).1 h
  obtain ⟨b, rfl⟩ := (hψ f z').1 h'
  rfl

theorem function_field_transcendental (hG : BaseIngredients) {E : Type} [Field E] [NumberField E] (C : SmoothCurveData E) :
    Algebra.Transcendental E C.field := by
  obtain ⟨⟨x, hx, -⟩, -⟩ := (hG.words' E C).1
  exact Algebra.transcendental_def.mpr ⟨x, hx⟩

theorem finite_type_chart_algebra {Φ : NodalFamily2} (P : Φ.AffineChartData) : Algebra.FiniteType P.A P.B :=
  HasRingHomProperty.appLE @LocallyOfFiniteType Φ.π inferInstance ⟨P.V, P.affineV⟩
    ⟨P.U, P.affine⟩ P.le

theorem mul_pow_div_pow_cancel2 {K : Type} [Field K] (x y d ε κ : K) (m : ℕ) (hd : d ≠ 0) (hε : ε ≠ 0)
    (hκ : κ ≠ 0) :
    x * κ ^ m * (y / (d * ε * κ)) ^ m = x * ε⁻¹ ^ m * (y / d) ^ m := by
  rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]
  field_simp

end UniformChartScaleBounds

theorem uniform_chart_scale_bounds : UniformChartScaleStep := by
  intro hG hCD hMBound8 hL hVLoc hResidueLift hSL hFBound hNLe2 hF3 Φ P n m N hStep12
  classical
  have hdeg : ∀ l, ∃ eventuallyDivisible, HasBoundedFiberDegree P.A (P.u l) (P.δ (P.u l)) eventuallyDivisible :=
    fun l => hCD P.A P.B P.δ P.dualising (P.u l)
  choose boxTensor hNBound2 using hdeg
  have hGenAux : ∀ a : P.g, FiniteTranscendentalFiberMapsAway P.B (a : P.A) := fun a => hF3 Φ P.toAffineChartData a hStep12 fun τ hτ =>
    (P.smooth τ (Φ.T.basicOpen_le _ hτ)).2 ⟨a, a.2, hτ⟩
  have hHeight := fun (l : Fin P.n) (a : P.g) => hMBound8 P.A P.B a a (P.u l) (P.δ (P.u l)) (boxTensor l) n
    (UniformChartScaleBounds.finite_type_chart_algebra P.toAffineChartData) (hNBound2 l) (hGenAux a)
  choose ch hch using hHeight
  obtain ⟨M', hM'⟩ := hL P.n m N
  have : Fintype P.g := P.finite.fintype
  refine ⟨P.n * Fintype.card P.g + ∑ l, boxTensor l, ∑ l, ∑ a : P.g, ch l a, M', ?_⟩
  intro E _ _ φ τ κ z G hEvalEq6 hSizeBound29
  by_cases hU : pointImage φ.q ∈ P.U
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro β η η' _ hb _
    exact absurd hb.1 hU
  obtain ⟨t, ρ, hres⟩ := (hFBound Φ E φ P.toAffineChartData).1 hU
  obtain ⟨hgen, -⟩ := (hFBound Φ E φ P.toAffineChartData).2 t ρ hres
  obtain ⟨⟨ψ, hψ, hImageUnit⟩, -⟩ := hVLoc Φ.X φ.C.field φ.q
  have hc : Φ.c (pointImage φ.q) ≠ 0 := (hSL Φ _).1
  have huAux2 : IsUnitAt2 (pointImage φ.q) (P.e / Φ.c (pointImage φ.q)) := P.unit _ hU
  set ε := ψ ⟨P.e / Φ.c (pointImage φ.q), huAux2.2.1⟩ with hEpsDef
  have hε : ε ≠ 0 := (hImageUnit _).2 huAux2
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hEvalEq6.1 (zero_smul _ _)
  have hWitness : ∀ b, ∃ h, ψ ⟨P.ι b, h⟩ = ρ b := fun b => (hψ _ _).1 (hres.2.2 b)
  have hD : ∀ l, KaehlerDifferential.D E φ.C.field (ρ (P.u l)) =
      (ρ (P.δ (P.u l)) * ε * κ) • KaehlerDifferential.D E φ.C.field τ := by
    intro l
    obtain ⟨h1, e1⟩ := hWitness (P.δ (P.u l))
    have hFactor : Φ.WittWeightAtLeast (Φ.c (pointImage φ.q)) (P.ι (P.u l))
        (P.ι (P.δ (P.u l)) * (P.e / Φ.c (pointImage φ.q))) := by
      unfold NodalFamily2.WittWeightAtLeast
      rw [P.slope (P.u l)]
      congr 1
      field_simp
    have hVal2 : HasValueAt φ.q (P.ι (P.δ (P.u l)) * (P.e / Φ.c (pointImage φ.q))) (ρ (P.δ (P.u l)) * ε) :=
      (hψ _ _).2 ⟨mul_mem h1 huAux2.2.1, by
        rw [show (⟨_, mul_mem h1 huAux2.2.1⟩ : localRing2 (pointImage φ.q)) =
          ⟨_, h1⟩ * ⟨_, huAux2.2.1⟩ from rfl, map_mul, e1]⟩
    rw [hEvalEq6.2 _ _ _ _ hFactor (hres.2.2 _) hVal2, smul_smul]
  have hStepError := UniformChartScaleBounds.function_field_transcendental hG φ.C
  let cell : Fin P.n × P.g → φ.C.field × φ.C.field × E := fun p =>
    (ρ (P.u p.1), ρ (P.δ (P.u p.1)) * ε * κ, t p.2)
  let S := (Finset.univ : Finset (Fin P.n × P.g)).filter
    (fun p => ρ (P.δ (P.u p.1)) ≠ 0 ∧ t p.2 ≠ 0)
  refine ⟨S.image cell, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_add_right _ _
  · intro w hw
    obtain ⟨⟨l, a⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, hd, hPowAux4⟩ := Finset.mem_filter.1 hp
    refine ⟨hD l, mul_ne_zero (mul_ne_zero hd hε) hκ, ?_, hPowAux4, ?_⟩
    · refine ((hNBound2 l E φ.C.field t ρ hgen hd).2).trans ?_
      refine (Finset.single_le_sum (f := boxTensor) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans ?_
      exact Nat.le_add_left _ _
    · refine (hch l a E φ.C.field t ρ z G hStepError hgen hd hPowAux4 hSizeBound29).trans ?_
      have h0 : (0 : ℝ) ≤ coefficientHeightSum3 G + Module.finrank ℚ E := by
        unfold coefficientHeightSum3
        have := Finset.sum_nonneg (s := G.support) fun m _ => Height.zero_le_logHeight₁ (G.coeff m)
        positivity
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : ch l a ≤ ∑ l, ∑ a : P.g, ch l a :=
        (Finset.single_le_sum (f := fun a => ch l a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun l => ∑ a : P.g, ch l a) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l))
      exact_mod_cast this
  · intro β η η' hβ hb hHalf
    obtain ⟨w, hBetaVal, hw⟩ := hb.2 _ (Set.mem_insert _ _)
    have hBounded3 : ∀ b, P.ι b ∈ P.regularFunctionSpan → ρ b ∈ β N := by
      intro b hb'
      obtain ⟨y, hy, hvy⟩ := hb.2 _ (Set.mem_insert_of_mem _ hb')
      rwa [UniformChartScaleBounds.has_value_at_unique2 hVLoc (hres.2.2 b) hvy]
    have hwe : w = η' * ε⁻¹ ^ m := by
      obtain ⟨h1, e1⟩ := (hψ _ _).1 hHalf
      obtain ⟨h2, e2⟩ := (hψ _ _).1 hw
      have he : P.e ≠ 0 := by
        intro h0
        exact huAux2.1 (by rw [h0, zero_div])
      have hinv : ψ ⟨(P.e / Φ.c (pointImage φ.q))⁻¹, huAux2.2.2⟩ = ε⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [hEpsDef, ← map_mul, ← map_one ψ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ huAux2.1)
      have hsplit : (⟨η / P.e ^ m, h2⟩ : localRing2 (pointImage φ.q)) =
          ⟨η / Φ.c (pointImage φ.q) ^ m, h1⟩ * ⟨(P.e / Φ.c (pointImage φ.q))⁻¹, huAux2.2.2⟩ ^ m := by
        apply Subtype.ext
        change η / P.e ^ m = η / Φ.c (pointImage φ.q) ^ m * ((P.e / Φ.c (pointImage φ.q))⁻¹) ^ m
        rw [inv_div, div_pow]
        field_simp
      rw [← e2, hsplit, map_mul, map_pow, e1, hinv]
    obtain ⟨hResidue6, -⟩ := hres.2.1 0
    obtain ⟨a, ha, hab⟩ := (P.smooth _ hResidue6).1 (hNLe2 Φ E φ).2
    obtain ⟨χ, hχ⟩ := ((hResidueLift Φ.T P.V E).1 φ.t).1 hResidue6
    have hPowAux4 : t a ≠ 0 := by
      rw [← ((hχ a).1 (t a)).1 (hres.2.1 a)]
      exact (hχ a).2.2 hab
    have hRho7 : ∀ x : P.A, ρ (algebraMap P.A P.B x) = algebraMap E φ.C.field (t x) :=
      fun x => RingHom.congr_fun hgen.1 x
    set e : Fin P.n → φ.C.field := fun l => ρ (P.δ (P.u l)) with heDef
    have hsa : algebraMap E φ.C.field (t a) = ∑ l, ρ (P.h a l) * e l := by
      rw [← hRho7, P.eq' a ha, map_sum]
      simp only [map_mul, heDef]
    have hsu : ∀ l, ρ (P.u l) = ∑ l', ρ (P.γ l l') * e l' := by
      intro l
      conv_lhs => rw [P.eq l]
      rw [map_sum]
      simp only [map_mul, heDef]
    have hNonzero : e ≠ 0 := by
      intro h0
      apply hPowAux4
      apply (algebraMap E φ.C.field).injective
      rw [hsa, map_zero]
      simp [h0]
    obtain ⟨l, heAux, hl⟩ := (hM' φ.C.field β e hβ).2 hNonzero
    refine ⟨cell (l, ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, heAux, hPowAux4⟩), ?_, ?_, ?_⟩
    · exact hβ.mono N M' (hBounded3 _ ⟨_, Or.inl (Or.inl ⟨l, rfl⟩), rfl⟩)
    · have key := hl (fun l' => ρ (P.γ l l')) w
        (fun l' => hBounded3 _ ⟨_, Or.inl (Or.inr ⟨(l, l'), rfl⟩), rfl⟩) hBetaVal
      rw [← hsu, hwe] at key
      convert key using 1
      exact UniformChartScaleBounds.mul_pow_div_pow_cancel2 _ _ _ _ _ _ heAux hε hκ
    · have key := hl (fun l' => ρ (P.h a l')) w
        (fun l' => hBounded3 _ ⟨_, Or.inr ⟨a, ha, l', trivial, rfl⟩, rfl⟩) hBetaVal
      rw [← hsa, hwe] at key
      convert key using 1
      exact UniformChartScaleBounds.mul_pow_div_pow_cancel2 _ _ _ _ _ _ heAux hε hκ

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
