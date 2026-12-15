/- Reading edition
Combines explicit bounds for finite sums with preservation of sums of products under
evaluation at field-valued points of integral schemes.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace bounded_sum_product_evaluation
open AlgebraicGeometry CategoryTheory

theorem mem_of_dvd3 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : IsHomogeneousGauge β) {M M' : ℕ+}
    (h : M ∣ M') {x : L} (hx : x ∈ β M) : x ∈ β M' := by
  obtain ⟨k, rfl⟩ := h
  exact hβ.mono M k hx

theorem sum_aeval_mul_mem_gen {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : IsHomogeneousGauge β) (K : ℕ+) :
    ∀ (n : ℕ) (x : Fin n → L), (∀ l, x l ∈ β K) → ∑ l, x l ∈ β ((2 * K) ^ n)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    rcases hβ.total 0 with h | h
    · exact h
    · simpa using h
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ, pow_succ']
    exact hβ.add K _ (x 0) (hx 0) _ (sum_aeval_mul_mem_gen hβ K n (fun l => x l.succ) fun l => hx l.succ)

theorem has_value_at_sum_mul {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (p : Spec (.of L) ⟶ X) {n : ℕ} (x y : Fin n → X.functionField) (zx zy : Fin n → L)
    (hx : ∀ l, HasValueAt p (x l) (zx l)) (hy : ∀ l, HasValueAt p (y l) (zy l)) :
    HasValueAt p (∑ l, x l * y l) (∑ l, zx l * zy l) := by
  choose a ha ha' using hx
  choose b hb hb' using hy
  refine ⟨∑ l, a l * b l, ?_, ?_⟩
  · simp [map_sum, map_mul, ha, hb]
  · simp [map_sum, map_mul, ha', hb']

end bounded_sum_product_evaluation

open AlgebraicGeometry CategoryTheory bounded_sum_product_evaluation

theorem bounded_sum_product_evaluation : FiberCoverBoundStep := by
  intro _ hUnitAux3 hLargePrime hDetControl _ hAux10 hProduct10 Φ ι κ _ _ W V U S S' hWCover hUCover hIndepW hUNondeg2
  have hDecomp : ∀ i j f, ∃ (n : ℕ) (a g' : Fin n → Φ.X.functionField),
      (f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i) →
      (∀ l, IsRegularOn2 (U j) (a l) ∧ ∃ g : Γ(Φ.T, V i), IsGenericPullback Φ.π g (g' l)) ∧
        f = ∑ l, a l * g' l := by
    intro i j f
    by_cases h : f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i
    · obtain ⟨n, a, g', g, hg, hf⟩ := hProduct10 Φ.X Φ.T Φ.π Φ.b (U j) (V i) f (hUNondeg2 i j).1
        (hIndepW i).2.1 h.2 ((hUNondeg2 i j).2.2 f h.1)
      exact ⟨n, a, g', fun _ => ⟨fun l => ⟨(hg l).1, g l, (hg l).2⟩, hf⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩
  choose len coef pull hP using hDecomp
  let D : ι → κ → Set Φ.X.functionField := fun i j =>
    {f | f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i}
  have hD : ∀ i j, (D i j).Finite := fun i j => (hUNondeg2 i j).2.1.subset fun _ hf => hf.1
  let A : κ → Set Φ.X.functionField := fun j => ⋃ i, ⋃ f ∈ D i j, Set.range (coef i j f)
  let G : ι → Set Φ.X.functionField := fun i => ⋃ j, ⋃ f ∈ D i j, Set.range (pull i j f)
  have hA : ∀ j, (A j).Finite ∧ ∀ a ∈ A j, IsRegularOn2 (U j) a := by
    refine fun j => ⟨Set.finite_iUnion fun i => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨i, f, hf, l, rfl⟩ := ha
    exact ((hP i j f hf).1 l).1
  have hG : ∀ i, (G i).Finite ∧ ∀ g ∈ G i, IsRegularOn2 (W i) g := by
    refine fun i => ⟨Set.finite_iUnion fun j => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [G, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, f, hf, l, rfl⟩ := ha
    obtain ⟨g, h, hh⟩ := ((hP i j f hf).1 l).2
    intro z hz
    rw [← hh]
    exact ((hUnitAux3 Φ.X).2.2 _ h _ z ((hIndepW i).1 hz)).1
  obtain ⟨maxLen, hLenBound⟩ : BddAbove (⋃ i, ⋃ j, len i j '' D i j) :=
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hD i j).image _).bddAbove
  obtain ⟨hNPos4, hN1⟩ := hAux10 Φ.X (Φ.π ≫ Φ.b) ι W (fun i => S i ∪ G i) hWCover fun i =>
    ⟨(hIndepW i).2.2.1.union (hG i).1, fun f hf => hf.elim ((hIndepW i).2.2.2 f) ((hG i).2 f)⟩
  obtain ⟨N2, hN2⟩ := hAux10 Φ.X (Φ.π ≫ Φ.b) κ U A hUCover hA
  refine ⟨hNPos4 * N2 * (2 * (hNPos4 * N2 * (hNPos4 * N2))) ^ maxLen, fun E _ p β hβ => ?_⟩
  obtain ⟨i, hpi, hpS⟩ := hN1 E p β hβ
  have hNBound10 : hNPos4 ∣ hNPos4 * N2 * (2 * (hNPos4 * N2 * (hNPos4 * N2))) ^ maxLen :=
    (dvd_mul_right hNPos4 N2).trans (dvd_mul_right _ _)
  refine ⟨i, ⟨hpi, fun f hf => ?_⟩, fun L _ σ q β' hβ' hmaps hq => ?_⟩
  · obtain ⟨z, hz, hWitness⟩ := hpS f (Or.inl hf)
    exact ⟨z, mem_of_dvd3 hβ hNBound10 hz, hWitness⟩
  obtain ⟨j, hJZero, hProduct⟩ := hN2 L q β' hβ'
  have hpV : pointImage p ∈ Φ.π ⁻¹ᵁ V i := (hIndepW i).1 hpi
  have hqV : pointImage q ∈ Φ.π ⁻¹ᵁ V i := by
    have e1 : pointImage (q ≫ Φ.π) = pointImage (spec σ ≫ p ≫ Φ.π) := by rw [hq]
    have e2 : pointImage (q ≫ Φ.π) = Φ.π (pointImage q) := rfl
    have e3 : pointImage (spec σ ≫ p ≫ Φ.π) = Φ.π (pointImage (spec σ ≫ p)) := rfl
    have hEstimate12 : pointImage (spec σ ≫ p) = pointImage p := ((hLargePrime Φ.X E p).2.2 L σ).1
    show Φ.π (pointImage q) ∈ V i
    rw [← e2, e1, e3, hEstimate12]
    exact hpV
  refine ⟨j, hJZero, fun f hf => ?_⟩
  have hDeg4 : f ∈ D i j := ⟨hf, ((genericPoint_spec Φ.X).mem_open_set_iff
    (U j ⊓ Φ.π ⁻¹ᵁ V i).isOpen).2 ⟨pointImage q, trivial, hJZero, hqV⟩⟩
  obtain ⟨hreg, hfeq⟩ := hP i j f hDeg4
  have ha : ∀ l, ∃ z ∈ β' N2, HasValueAt q (coef i j f l) z := fun l =>
    hProduct _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨f, hDeg4, Set.mem_range_self l⟩⟩)
  have hg : ∀ l, ∃ z ∈ β' hNPos4, HasValueAt q (pull i j f l) z := by
    intro l
    obtain ⟨z, hz, hWitness⟩ := hpS _ (Or.inr
      (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨f, hDeg4, Set.mem_range_self l⟩⟩))
    obtain ⟨g, h, hh⟩ := (hreg l).2
    refine ⟨σ z, hmaps hNPos4 hz, ?_⟩
    rw [← hh] at hWitness ⊢
    have s1 := ((hLargePrime Φ.X E p).2.1 _ h _ z hpV).1 hWitness
    rw [Scheme.Hom.app_eq_appLE] at s1
    have s2 := (((hDetControl Φ.X _ E).1 p).2.2 Φ.T Φ.π (V i) le_rfl g z hpV).1 s1
    have hSumEstimate3 := (((hDetControl Φ.T (V i) E).1 (p ≫ Φ.π)).2.1 L σ g z s2)
    rw [← hq] at hSumEstimate3
    have hFrame6 := (((hDetControl Φ.X _ L).1 q).2.2 Φ.T Φ.π (V i) le_rfl g (σ z) hqV).2 hSumEstimate3
    rw [← Scheme.Hom.app_eq_appLE] at hFrame6
    exact ((hLargePrime Φ.X L q).2.1 _ h _ _ hqV).2 hFrame6
  choose coeffA5 hza hva using ha
  choose coeffB7 hGoodAll hValG using hg
  have hWitness := has_value_at_sum_mul q _ _ _ _ hva hValG
  rw [← hfeq] at hWitness
  refine ⟨∑ l, coeffA5 l * coeffB7 l, ?_, hWitness⟩
  have hlen : len i j f ≤ maxLen :=
    hLenBound (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨f, hDeg4, rfl⟩⟩⟩)
  refine mem_of_dvd3 hβ' ((pow_dvd_pow _ hlen).trans (dvd_mul_left _ _))
    (sum_aeval_mul_mem_gen hβ' _ _ _ fun l => hβ'.mul _ _ _ ?_ _ ?_)
  · exact mem_of_dvd3 hβ' (dvd_mul_left N2 hNPos4) (hza l)
  · exact mem_of_dvd3 hβ' (dvd_mul_right hNPos4 N2) (hGoodAll l)

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
