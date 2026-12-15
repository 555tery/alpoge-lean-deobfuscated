/- Reading edition
Establishes growth iteration estimates, monotonicity of polynomial and coordinate data
bounds, and bounded quotient representations for evaluations of bounded integer
polynomials.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.B.BoundedAlgebraicElementsCount
public import P.Consequences.S.SpecialisationPlaceBounds
public import P.Consequences.C.ChartRatioAlgebraicSizeBounds
public import P.Consequences.I.IteratedLogDerivativeHeightEstimate
public import P.Consequences.A.ArithmeticSmallnessClosure
public import P.Consequences.L.LiftIterateAndBoundaryCount
public import P.Vojta.P.PeriodRepresentationSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace CoordinateDataReduction
open NumberField Height Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

variable {G : ℕ → ℕ}

theorem lt_growth2 (hG : Good G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

theorem le_growth_iterate (hG : Good G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (lt_growth2 hG _).le

theorem add_le_iterate (hG : Good G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; have := lt_growth2 hG (G^[i] b); omega

theorem iterate_le_iterate_of_le_of_le2 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact (Monotone.iterate hG.1 i hb).trans (le_growth_iterate hG t _)

theorem add_mul_le_next_iterate (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  set X := G^[i] b
  have hsq : (X + 2) ^ 2 ≤ (X + 2) ^ (X + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (X + 2) ^ (X + 2) ≤ G^[i + 1] b := by rw [Function.iterate_succ_apply']; exact hG.2 X
  have hxy : x * y ≤ X * X := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

theorem iterate_le_lift_of_le_99_2 {G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := hIndexJ.2 b
  simp only [Function.iterate_one, jump2] at h
  refine le_trans (iterate_le_iterate_of_le_of_le2 hIndexJ.1 ?_ le_rfl) h
  have := add_le_iterate hIndexJ.1 99 b
  omega

theorem alg_of_size_zero {τ R : Type} [CommRing R] (y : τ → R) {m : ℕ} (hm : 1 ≤ m) : AlgOfSize2 m y 0 := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hm, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp only [Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem bounded_one {σ : Type} (m : ℕ) : Bounded2 m (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one, Finset.sum_singleton, coeff_zero_one]
  exact Nat.one_le_two_pow


theorem bounded_mono23 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem data_and_laws_of_size_mono {Φ : ω.GenericFrame o ξ} {g g' : ℕ} (h : g ≤ g') (hΦ : Φ.DataAndLawsOfSize g c U T) : Φ.DataAndLawsOfSize g' c U T :=
  ⟨hΦ.1, hΦ.2.1.trans h, fun a b l => let ⟨q, hq, hq'⟩ := hΦ.2.2.1 a b l; ⟨q, bounded_mono23 h hq, hq'⟩,
    hΦ.2.2.2.1, hΦ.2.2.2.2.1, fun j => orthogonalCore.alg_of_size_mono2 h (hΦ.2.2.2.2.2.1 j),
    fun l => ⟨orthogonalCore.alg_of_size_mono2 h (hΦ.2.2.2.2.2.2 l).1, fun i => orthogonalCore.alg_of_size_mono2 h ((hΦ.2.2.2.2.2.2 l).2 i)⟩⟩

theorem quot_of_size_aeval {τ R : Type} [CommRing R] [Nontrivial R] (w : τ → R) {m : ℕ} {p : MvPolynomial τ ℤ}
    (hp : Bounded2 m p) : QuotOfSize2 m w (aeval w p) :=
  ⟨p, 1, hp, bounded_one _, by simp, by simp⟩

end CoordinateDataReduction

open NumberField Height Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta CoordinateDataReduction

theorem coordinate_data_reduction_holds : CoordinateDataReduction := by
  intro G G' hIndexJ hT hBControl hLocalAux2 hLP g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ hExpandEq ι' _ σ e hSigmaEq8 hcard hSigmaAux5 hNO F _ _ z
    hz V
  classical
  have hG : Good G := hIndexJ.1
  set y := combinedParameters c U ξ T
  have hind : AlgebraicIndependent ℚ y := hΦ.2.2.2.2.1
  have hcg := hΦ.2.1
  have hIndexCard3 : Fintype.card (U ⊕ T) ≤ g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_le_univ U
    have h2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h2
    omega
  have hnle : Φ.n ≤ g := by
    have h := Φ.independent.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  have hRLe10 : r + 1 ≤ g := by omega
  have hGammaLe2 : Fintype.card γ ≤ g := by omega
  have hPowLe : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => iterate_le_lift_of_le_99_2 hIndexJ hi g
  have CanMatch : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hExpansion : ∀ m a, m ≤ G' g → AlgOfSize2 m y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun m a hm ha =>
    hz a (orthogonalCore.alg_of_size_mono2 hm ha)
  obtain ⟨S₀, hSZeroBound4, hSZero⟩ := BoundedAlgebraicCount.finite_algOfSize_card_le hG y hind (G g)
    (hIndexCard3.trans (by simpa using le_growth_iterate hG 1 g))
  let S : Finset K := S₀.filter fun u => AlgOfSize2 (G g) y u
  have hSpMem : ∀ u, AlgOfSize2 (G g) y u → u ∈ S := fun u hu => Finset.mem_filter.2 ⟨hSZero u hu, hu⟩
  have hCardS : S.card ≤ G^[4] g :=
    (Finset.card_filter_le _ _).trans (hSZeroBound4.trans (le_of_eq (Function.iterate_succ_apply G 3 g).symm))
  let s : Fin (r + 1) → ι' → K := fun b i => aeval (fun l => ξ l / ξ b) (σ i)
  let c' : γ → K := fun j => algebraMap k K (c j)
  let E : IndependentParameterField := orthogonalCore.combinedParameterField hΦ
  let m₂ : ℕ := G^[6] g
  let g₁ : ℕ := G^[8] g
  let chartFamily : Fin (r + 1) → ι' → Fin (r + 1) ⊕ ι' ⊕ (S × Fin Φ.n) → K := fun b i₀ =>
    Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => s b i / s b i₀) fun p => Φ.D p.2 p.1.1 / p.1.1)
  have hXi5 : ∀ l, AlgOfSize2 g y (ξ l) := fun l => (hΦ.2.2.2.2.2.2 l).1
  have hRecover : ∀ b, ξ b ≠ 0 → ∀ l, AlgOfSize2 (G g) y (ξ l / ξ b) := fun b hb l =>
    orthogonalCore.alg_of_size_coord_ratio2 hT hΦ hb l
  have hss : ∀ b, ξ b ≠ 0 → ∀ i, AlgOfSize2 (G^[2] g) y (s b i) := fun b hb i => by
    simpa using orthogonalCore.alg_of_size_aeval_coord_ratios hT hG hΦ hb (hSigmaAux5 i)
  have hMAux8 : Size2.ArithmeticSizeBounds G := hT.1.1
  have hInvMem2 : ∀ b, ξ b ≠ 0 → ∀ i, AlgOfSize2 (G^[3] g) y (s b i)⁻¹ := fun b hb i => by
    have h := (hMAux8 E (G^[2] g) (s b i) (s b i) (hss b hb i) (hss b hb i)).2.2.2.1
    rw [CanMatch] at h; exact h
  have hquot : ∀ b, ξ b ≠ 0 → ∀ i i₀, AlgOfSize2 (G^[4] g) y (s b i / s b i₀) := fun b hb i i₀ => by
    have h := (hMAux8 E (G^[3] g) (s b i) (s b i₀)⁻¹
      (orthogonalCore.alg_of_size_mono2 (iterate_le_iterate_of_le_of_le2 hG (by norm_num) le_rfl) (hss b hb i)) (hInvMem2 b hb i₀)).2.1
    rw [CanMatch] at h
    rw [div_eq_mul_inv]; exact h
  have hc' : ∀ j, AlgOfSize2 g y (c' j) := fun j => orthogonalCore.alg_of_size_algebra_map_parameter hΦ j
  have hDerivationAux : Size2.DerivationSizeBound G := hT.1.2.2.2.2.2.2.2.1
  have hgLe : g ≤ G g := (lt_growth2 hG g).le
  have hEst : ∀ u ∈ S, ∀ i, AlgOfSize2 (G^[3] g) y (Φ.D i u / u) := fun u hu i => by
    have hScaleBound7 : AlgOfSize2 (G g) y u := (Finset.mem_filter.1 hu).2
    let D : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ
    have product_le_saturatedFamily : E.StructuralData (G g) fun j => D (E.y j) := by
      refine ⟨hIndexCard3.trans hgLe, hIndexCard3.trans hgLe, ?_⟩
      rintro (j | t)
      · show AlgOfSize2 (G g) y (Φ.D i (algebraMap k K (c j)))
        rw [Derivation.map_algebraMap]
        exact alg_of_size_zero y ((Nat.zero_le g).trans_lt (lt_growth2 hG g))
      · exact orthogonalCore.alg_of_size_mono2 hgLe ((hΦ.2.2.2.2.2.2 t).2 i)
    have hD : AlgOfSize2 (G (G g)) y (Φ.D i u) := hDerivationAux E (G g) D u product_le_saturatedFamily hScaleBound7
    have hinv : AlgOfSize2 (G (G g)) y u⁻¹ := (hMAux8 E (G g) u u hScaleBound7 hScaleBound7).2.2.2.1
    have h := (hMAux8 E (G (G g)) _ _ hD hinv).2.1
    rw [div_eq_mul_inv]; exact h
  have hm₂ : ∀ i ≤ 6, G^[i] g ≤ m₂ := fun i hi => iterate_le_iterate_of_le_of_le2 hG hi le_rfl
  have hGradedFamily5 : E.StructuralData m₂ c' :=
    ⟨hIndexCard3.trans (hm₂ 0 (by norm_num)), hGammaLe2.trans (hm₂ 0 (by norm_num)),
      fun j => orthogonalCore.alg_of_size_mono2 (hm₂ 0 (by norm_num)) (hc' j)⟩
  have hChartFamily : ∀ b, ξ b ≠ 0 → ∀ i₀, E.StructuralData m₂ (chartFamily b i₀) := by
    intro b hb i₀
    refine ⟨hIndexCard3.trans (hm₂ 0 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have h5 : ∀ x ≤ G^[4] g, x ≤ G^[5] g := fun x hx => hx.trans (iterate_le_iterate_of_le_of_le2 hG (by norm_num) le_rfl)
      have hIterBound2 : g ≤ G^[4] g := le_growth_iterate hG 4 g
      have hSn : S.card * Φ.n ≤ G^[5] g := (add_mul_le_next_iterate hG hCardS (hnle.trans hIterBound2)).2
      have h2 : r + 1 + Fintype.card ι' ≤ G^[5] g := (add_mul_le_next_iterate hG (hRLe10.trans hIterBound2) (hcard.trans hIterBound2)).1
      have h6 : r + 1 + Fintype.card ι' + S.card * Φ.n ≤ G^[6] g := (add_mul_le_next_iterate hG h2 hSn).1
      omega
    · rintro (l | i | p)
      · exact orthogonalCore.alg_of_size_mono2 (hm₂ 1 (by norm_num)) (hRecover b hb l)
      · exact orthogonalCore.alg_of_size_mono2 (hm₂ 4 (by norm_num)) (hquot b hb i i₀)
      · exact orthogonalCore.alg_of_size_mono2 (hm₂ 3 (by norm_num)) (hEst p.1.1 p.1.2 p.2)
  have hgen : ∀ a : k, algebraMap k K a ∈ gen c' := by
    intro a
    have ha : a ∈ gen c := by rw [hΦ.1]; exact IntermediateField.mem_top
    have h := (IntermediateField.mem_map (gen c) (f := (algebraMap k K).toRatAlgHom)).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  have hint : ∀ b (hb : ξ b ≠ 0) i₀, s b i₀ ≠ 0 → ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) →
      (∀ q, chartFamily b i₀ q ∈ O) → (s b i₀)⁻¹ ∈ O := by
    intro b hb i₀ hs O hCAux8 hY5
    by_contra hf
    have hk : ∀ a, algebraMap k K a ∈ O := fun a => hCAux8 _ (hgen a)
    have hsMem : s b i₀ ∈ O := by
      rcases O.mem_or_inv_mem (s b i₀)⁻¹ with h | h
      · exact absurd h hf
      · simpa using h
    have hlt : O.valuation (s b i₀) < 1 := by
      rcases ((O.valuation_le_one_iff _).2 hsMem).lt_or_eq with h | h
      · exact h
      · exfalso; apply hf
        rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have hLt4 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1 := fun i => by
      have hq : O.valuation (s b i / s b i₀) ≤ 1 := (O.valuation_le_one_iff _).2 (hY5 (Sum.inr (Sum.inl i)))
      have he : aeval (fun l => ξ l / ξ b) (σ i) = (s b i / s b i₀) * s b i₀ := by rw [div_mul_cancel₀ _ hs]
      rw [he, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hlt
    obtain ⟨u, i, hu, hnot⟩ := hLP g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ hExpandEq ι' σ hSigmaAux5 hNO O b hk hb
      (fun l => hY5 (Sum.inl l)) hLt4
    exact hnot (hY5 (Sum.inr (Sum.inr (⟨u, hSpMem u hu⟩, i))))
  have hGrowth6 : QuotientHeightBound G := hT.2.2.2.2.2.1
  obtain ⟨ν, hLower3, hν, hNuSpec3⟩ := ValuationHeightBound.exists_place_bounds_for_specialisation hG hGrowth6 (G m₂) c' z
    (fun j => (hExpansion g _ (by simpa using hPowLe 0 (by norm_num)) (hc' j)).1)
    (fun bp hDistSwap hNonzero => (hExpansion _ _ (show G (G (G^[6] g)) ≤ G' g by rw [CanMatch, CanMatch]; exact hPowLe 8 (by norm_num))
      ((hT.1.2.1 E (G m₂) γ).1 c' (aeval c' bp) (fun l => orthogonalCore.alg_of_size_mono2
        ((hm₂ 0 (by norm_num)).trans (lt_growth2 hG _).le) (hc' l))
        (quot_of_size_aeval c' hDistSwap))).2 hNonzero)
  let B : Type := Option {β : K × Fin Φ.n // AlgOfSize2 g₁ y β.1 ∧ Φ.D β.2 β.1 ≠ 0}
  let evalMap9 : B → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  have hPick : ∀ v : AbsoluteValue F ℝ, ∃ β : B, 1 ≤ v (evalMap9 β) ∧
      ∀ u ∈ S, ∀ i, v (z.val (Φ.D i u / u)) ≤ v (evalMap9 β) := by
    intro v
    let isWindowWeight : Finset (K × Fin Φ.n) := (S ×ˢ Finset.univ).filter fun p => Φ.D p.2 p.1 ≠ 0
    have hPrimeMem : ∀ u ∈ S, ∀ i, Φ.D i u ≠ 0 → (u, i) ∈ isWindowWeight := fun u hu i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩, hi⟩
    have hZeroTerm : ∀ u i, Φ.D i u = 0 → v (z.val (Φ.D i u / u)) = 0 := fun u i h => by
      rw [h, zero_div, importedCharts.AdmissibleBounds.val_zero2, map_zero]
    by_cases hP : ∃ p ∈ isWindowWeight, 1 ≤ v (z.val (Φ.D p.2 p.1 / p.1))
    · obtain ⟨p, hp, hp1⟩ := hP
      obtain ⟨q, hq, hQMax⟩ := Finset.exists_max_image isWindowWeight (fun p => v (z.val (Φ.D p.2 p.1 / p.1))) ⟨p, hp⟩
      have hq2 := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
      refine ⟨some ⟨q, orthogonalCore.alg_of_size_mono2 (le_growth_iterate hG 7 (G g)) (Finset.mem_filter.1 hq2).2,
        (Finset.mem_filter.1 hq).2⟩, (hp1.trans (hQMax p hp)), fun u hu i => ?_⟩
      by_cases hNondeg4 : Φ.D i u = 0
      · rw [hZeroTerm u i hNondeg4]; exact (zero_le_one.trans hp1).trans (hQMax p hp)
      · exact hQMax (u, i) (hPrimeMem u hu i hNondeg4)
    · push_neg at hP
      refine ⟨none, by simp [evalMap9], fun u hu i => ?_⟩
      have h1 : v (evalMap9 none) = 1 := by simp [evalMap9]
      rw [h1]
      by_cases hNondeg4 : Φ.D i u = 0
      · rw [hZeroTerm u i hNondeg4]; exact zero_le_one
      · exact (hP (u, i) (hPrimeMem u hu i hNondeg4)).le
  choose pick hMuGeOne hPlaceBound6 using hPick
  have hAux : ∀ v : AbsoluteValue F ℝ,
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (G m₂) + Real.log (ν v) + G m₂ * Real.log (v (evalMap9 (pick v))) ∧
      (IsNonarchimedean v → Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (ν v) + G m₂ * Real.log (v (evalMap9 (pick v)))) := by
    intro v
    set μ := v (evalMap9 (pick v)) with hMuDef2
    have hμ1 : 1 ≤ μ := hMuGeOne v
    have hOneAux6 : (1 : ℝ) ≤ G m₂ := by exact_mod_cast (Nat.zero_le m₂).trans_lt (lt_growth2 hG m₂)
    have hLogEq6 : 0 ≤ Real.log μ := Real.log_nonneg hμ1
    have hLogNu : 0 ≤ Real.log (ν v) := Real.log_nonneg (hLower3 v)
    have hLogLe8 : 0 ≤ Real.log (G m₂) := Real.log_nonneg hOneAux6
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have hBase4 : z.val (ξ o) = 1 := by rw [Φ.inChart.2.1]; exact importedCharts.AdmissibleBounds.val_one2 z
    have hNonneg6 : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [hBase4, h, map_zero, map_one] at this
      linarith
    have hXiAux2 : ξ b ≠ 0 := fun h => hNonneg6 (by rw [h]; exact importedCharts.AdmissibleBounds.val_zero2 z)
    have hg' : g ≤ G' g := by simpa using hPowLe 0 (by norm_num)
    have hXiMemA2 : ξ b ∈ z.A := (hExpansion g _ hg' (hXi5 b)).1
    have hsA : ∀ i, s b i ∈ z.A := fun i => (hExpansion _ _ (hPowLe 2 (by norm_num)) (hss b hXiAux2 i)).1
    have hScaleEq11 : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
      le_antisymm (ciSup_le fun l => hbmax l (Finset.mem_univ _)) (le_ciSup (f := fun l => v (z.val (ξ l))) (Finite.bddAbove_range _) b)
    have hVal2 : ∀ i, v (z.val (aeval ξ (σ i))) = v (z.val (s b i)) * v (z.val (ξ b)) ^ e := fun i => by
      rw [ValuationWitnessHeightReduction.aeval_eq_chart_eval_mul_pow σ (hSigmaEq8 i) hXiAux2]
      show v (z.val (s b i * ξ b ^ e)) = _
      rw [importedCharts.AdmissibleBounds.mem_and_val_mul z (hsA i) (pow_mem hXiMemA2 e), importedCharts.AdmissibleBounds.val_pow_of_mem4 z hXiMemA2, map_mul, map_pow]
    have hMPos : 0 < v (z.val (ξ b)) ^ e := pow_pos (v.pos hNonneg6) e
    have hPointwise : Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) =
        Real.log (⨆ i, v (z.val (s b i)))⁻¹ := by
      rw [hScaleEq11, show (⨆ i, v (z.val (aeval ξ (σ i)))) = (⨆ i, v (z.val (s b i))) * v (z.val (ξ b)) ^ e by
        rw [Real.iSup_mul_of_nonneg hMPos.le]; exact iSup_congr hVal2]
      rw [div_mul_cancel_right₀ hMPos.ne']
    rw [hPointwise]
    by_cases hNonzero : ∃ i, z.val (s b i) ≠ 0
    swap
    · push_neg at hNonzero
      have h0 : (⨆ i, v (z.val (s b i))) = 0 := by
        simp only [hNonzero, map_zero]; exact Real.iSup_const_zero
      rw [h0, inv_zero, Real.log_zero]
      constructor
      · positivity
      · intro _; positivity
    obtain ⟨i₁, hi₁⟩ := hNonzero
    haveI : Nonempty ι' := ⟨i₁⟩
    obtain ⟨i₀, -, hMax5⟩ := Finset.exists_max_image Finset.univ (fun i => v (z.val (s b i))) Finset.univ_nonempty
    have hs0 : z.val (s b i₀) ≠ 0 := fun h => by
      have := hMax5 i₁ (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hi₁ (v.eq_zero.1 (le_antisymm this (v.nonneg _)))
    have hsK : s b i₀ ≠ 0 := fun h => hs0 (by rw [h]; exact importedCharts.AdmissibleBounds.val_zero2 z)
    have hFactorEq11 : (⨆ i, v (z.val (s b i))) = v (z.val (s b i₀)) :=
      le_antisymm (ciSup_le fun i => hMax5 i (Finset.mem_univ _)) (le_ciSup (f := fun i => v (z.val (s b i))) (Finite.bddAbove_range _) i₀)
    have hfA : (s b i₀)⁻¹ ∈ z.A := (hExpansion _ _ (hPowLe 3 (by norm_num)) (hInvMem2 b hXiAux2 i₀)).1
    have hValEq17 : z.val (s b i₀)⁻¹ = (z.val (s b i₀))⁻¹ := (importedCharts.AdmissibleBounds.val_inv_and_ne_zero3 z (hsA i₀) hfA hsK).1
    have hylt : ∀ q, v (z.val (chartFamily b i₀ q)) ≤ μ := by
      rintro (l | i | p)
      · refine le_trans ?_ hμ1
        have hlAux : ξ l / ξ b ∈ z.A := (hExpansion _ _ (hPowLe 1 (by norm_num)) (by simpa using hRecover b hXiAux2 l)).1
        have h := importedCharts.AdmissibleBounds.mem_and_val_mul z hlAux hXiMemA2
        rw [div_mul_cancel₀ _ hXiAux2] at h
        have hl := hbmax l (Finset.mem_univ _)
        show v (z.val (ξ l / ξ b)) ≤ 1
        rw [h, map_mul] at hl
        nlinarith [v.pos hNonneg6, v.nonneg (z.val (ξ l / ξ b))]
      · refine le_trans ?_ hμ1
        show v (z.val (s b i / s b i₀)) ≤ 1
        rw [div_eq_mul_inv, importedCharts.AdmissibleBounds.mem_and_val_mul z (hsA i) hfA, hValEq17, map_mul, map_inv₀]
        rw [mul_inv_le_iff₀ (v.pos hs0), one_mul]
        exact hMax5 i (Finset.mem_univ _)
      · exact hPlaceBound6 v p.1.1 p.1.2 p.2
    have hUpperBound2 : HasFiniteFieldModel (G m₂) E.y z := fun a ha => hz a (orthogonalCore.alg_of_size_mono2 (by
      rw [← Function.iterate_succ_apply' G 6 g]; exact hPowLe 7 (by norm_num)) ha)
    have hChartBound2 := hBControl E m₂ γ _ c' (chartFamily b i₀) (s b i₀)⁻¹ hGradedFamily5 (hChartFamily b hXiAux2 i₀)
      (orthogonalCore.alg_of_size_mono2 (iterate_le_iterate_of_le_of_le2 hG (by norm_num) le_rfl) (hInvMem2 b hXiAux2 i₀))
      (hint b hXiAux2 i₀ hsK) F z hUpperBound2 v μ (ν v) hμ1 (hLower3 v) hylt (fun a ha hAbsLe => hν v a ha hAbsLe)
    have hStrictPos2 : 0 < v (z.val (s b i₀)⁻¹) := by rw [hValEq17]; exact v.pos (inv_ne_zero hs0)
    have hinv : Real.log (⨆ i, v (z.val (s b i)))⁻¹ = Real.log (v (z.val (s b i₀)⁻¹)) := by
      rw [hFactorEq11, hValEq17, map_inv₀]
    rw [hinv]
    have hMuPos : 0 < μ ^ G m₂ := pow_pos (by linarith) _
    constructor
    · calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (G m₂ * ν v * μ ^ G m₂) := Real.log_le_log hStrictPos2 hChartBound2.1
        _ = _ := by
          rw [Real.log_mul (ne_of_gt (mul_pos (by linarith) (by linarith [hLower3 v]))) hMuPos.ne',
            Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith [hLower3 v])), Real.log_pow]
    · intro hna
      calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (ν v * μ ^ G m₂) := Real.log_le_log hStrictPos2 (hChartBound2.2 hna)
        _ = _ := by rw [Real.log_mul (ne_of_gt (by linarith [hLower3 v])) hMuPos.ne', Real.log_pow]
  have hΦ₁ : Φ.DataAndLawsOfSize g₁ c U T := data_and_laws_of_size_mono (le_growth_iterate hG 8 g) hΦ
  have hFiniteFieldModel : HasFiniteFieldModel (G g₁) y z := fun a ha => hz a (orthogonalCore.alg_of_size_mono2 (by
    rw [← Function.iterate_succ_apply' G 8 g]; exact hPowLe 9 (by norm_num)) ha)
  let a : InfinitePlace F → B := fun v => pick v.1
  let b' : FinitePlace F → B := fun w => if w ∈ V then pick w.1 else none
  have hframe := hLocalAux2 g₁ γ k c r ι ρ hρ ω K o ξ Φ U T hΦ₁ F z hFiniteFieldModel a b'
  have hPlaceSum : ∑ v : InfinitePlace F, v.mult * Real.log (v.1 (evalMap9 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (evalMap9 (pick w.1))) - ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      placeLogSum (B := B) evalMap9 (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b' := by
    have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
      Real.log_natCast_nonneg _
    unfold placeLogSum
    rw [finsum_eq_sum_of_support_subset _ (s := V) (fun w hw => by
      by_contra hV
      apply hw
      have h1 : w (1 : F) = 1 := AbsoluteValue.map_one w.1
      have hV' : w ∉ V := fun h => hV (Finset.mem_coe.2 h)
      simp [b', hV', evalMap9, h1])]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    refine add_le_add (le_of_eq rfl) (Finset.sum_le_sum fun w hw => ?_)
    simp only [b', if_pos hw]
    have hLogPlaceEq : Real.log (w.1 (evalMap9 (pick w.1))) = Real.log (w (evalMap9 (pick w.1))) := rfl
    split_ifs
    · exact le_rfl
    · linarith [hN w]
  have hSupCoeffLe : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w x y => FinitePlace.add_le w x y
  have hPAux3 : placeLogHeightRatioSum e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (evalMap9 (pick v.1)))) +
      ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (evalMap9 (pick w.1)))) := by
    unfold placeLogHeightRatioSum
    exact add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hAux v.1).1 (by positivity))
      (Finset.sum_le_sum fun w _ => (hAux w.1).2 (hSupCoeffLe w))
  have hSumMultEqFinrank : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (evalMap9 (pick v.1)))) =
      (∑ v : InfinitePlace F, (v.mult : ℝ)) * Real.log (G m₂) + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
        G m₂ * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (evalMap9 (pick v.1))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (evalMap9 (pick w.1)))) =
      ∑ w ∈ V, Real.log (ν w.1) + G m₂ * ∑ w ∈ V, Real.log (w.1 (evalMap9 (pick w.1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hν' := hNuSpec3 V
  have hHEstimate : ∑ j, logHeight₁ (z.val (c' j)) = ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) := rfl
  have hgd : g ≤ g + finrank ℚ F := Nat.le_add_right _ _
  have n1 : G m₂ ≤ G' g := by rw [CanMatch]; exact hPowLe 7 (by norm_num)
  have hGIterateEq : G m₂ = G^[7] g := CanMatch 6
  have hIterateCardBound : G^[3] (G m₂ + Fintype.card γ) ≤ G^[11] g := by
    have hAuxBound : G m₂ + Fintype.card γ ≤ G^[8] g :=
      (add_mul_le_next_iterate hG hGIterateEq.le (hGammaLe2.trans (le_growth_iterate hG 7 g))).1
    have := Monotone.iterate hG.1 3 hAuxBound
    rwa [← Function.iterate_add_apply] at this
  have hFirstBound4 : G m₂ * (g + 1) ≤ g₁ + 1 := by
    have := (add_mul_le_next_iterate hG hGIterateEq.le ((lt_growth2 hG g).trans_le (iterate_le_iterate_of_le_of_le2 hG (i := 1) (by norm_num) le_rfl))).2
    exact this.trans (Nat.le_succ _)
  have sampleDegrees : G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) ≤ G' g := by
    have hGIterate : G g₁ = G^[9] g := CanMatch 8
    have hp : G m₂ * G g₁ ≤ G^[10] g :=
      (add_mul_le_next_iterate hG (hGIterateEq.le.trans (iterate_le_iterate_of_le_of_le2 hG (by norm_num) le_rfl)) hGIterate.le).2
    have := (add_mul_le_next_iterate hG (hp.trans (iterate_le_iterate_of_le_of_le2 hG (by norm_num) le_rfl)) hIterateCardBound).1
    exact this.trans (hPowLe 12 (by norm_num))
  have hPeriod2 : finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    set b := g + finrank ℚ F
    have up : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun h hij =>
      h.trans (iterate_le_iterate_of_le_of_le2 hG hij le_rfl)
    have gb : ∀ i, G^[i] g ≤ G^[i] b := fun i => iterate_le_iterate_of_le_of_le2 hG le_rfl hgd
    have hdb : ∀ i, finrank ℚ F ≤ G^[i] b := fun i => (Nat.le_add_left _ _).trans (le_growth_iterate hG i b)
    have hGAux2 : G m₂ ≤ G^[7] b := hGIterateEq.le.trans (gb 7)
    have x1 : finrank ℚ F * G m₂ ≤ G^[8] b := (add_mul_le_next_iterate hG (hdb 7) hGAux2).2
    have scaled_C_zero_add_beta_le_C_zero_aux : G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F ≤ G^[12] b :=
      (add_mul_le_next_iterate hG (hIterateCardBound.trans (gb 11)) (hdb 11)).2
    have hs : g₁ + finrank ℚ F ≤ G^[9] b := (add_mul_le_next_iterate hG (gb 8) (hdb 8)).1
    have hLeGTenth : G (g₁ + finrank ℚ F) ≤ G^[10] b := by
      exact (hG.1 hs).trans_eq (Function.iterate_succ_apply' G 9 b).symm
    have cubic_constant_bound_le_n : G m₂ * G (g₁ + finrank ℚ F) ≤ G^[11] b := (add_mul_le_next_iterate hG (up hGAux2 (by norm_num)) hLeGTenth).2
    have hPairAux11 := (add_mul_le_next_iterate hG (up x1 (by norm_num)) scaled_C_zero_add_beta_le_C_zero_aux).1
    have hPair13 := (add_mul_le_next_iterate hG hPairAux11 (up cubic_constant_bound_le_n (by norm_num))).1
    exact hPair13.trans (iterate_le_lift_of_le_99_2 hIndexJ (by norm_num) b)
  unfold importedLogForms.localHeightAllowance at hframe ⊢
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hHStep : 0 ≤ logHeight fun l => z.val (ξ l) := logHeight_nonneg _
  have hBoundaryCountNonneg : 0 ≤ ω.boundaryCount2 fun l => z.val (ξ l) := importedLogForms.boundaryCount_nonneg ω _
  have hHeightNonneg16 : 0 ≤ ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) :=
    Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hEvalMem : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have hGNonneg6 : (0 : ℝ) ≤ G m₂ := Nat.cast_nonneg _
  have hLogGLe4 : Real.log (G m₂) ≤ G m₂ := (Real.log_le_sub_one_of_pos (by
    exact_mod_cast (Nat.zero_le m₂).trans_lt (lt_growth2 hG m₂))).trans (by linarith)
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hCNonneg : (0 : ℝ) ≤ (G^[3] (G m₂ + Fintype.card γ) : ℕ) := Nat.cast_nonneg _
  have hEstimate42 := hPlaceSum.trans hframe
  have r1 : (finrank ℚ F : ℝ) * Real.log (G m₂) ≤ finrank ℚ F * G m₂ * (1 + Real.log |(discr F : ℝ)|) := by
    exact (mul_le_mul_of_nonneg_left hLogGLe4 hFinrankNonneg).trans (le_mul_of_one_le_right (mul_nonneg hFinrankNonneg hGNonneg6) hL)
  have r2 : (G m₂ : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (evalMap9 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (evalMap9 (pick w.1)))) ≤ G m₂ * ((1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) +
      G g₁ * ((ω.boundaryCount2 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) +
      G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
      ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :=
    mul_le_mul_of_nonneg_left (by linarith) hGNonneg6
  have hImageEq2 : ((finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (by exact_mod_cast hPeriod2) (by linarith)
  have evalFour : (G m₂ : ℝ) * (1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) ≤ 1 / ((g : ℝ) + 1) * (logHeight fun l => z.val (ξ l)) := by
    refine mul_le_mul_of_nonneg_right ?_ hHStep
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hFirstBound4
  have hRAux2 : ((G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * ((ω.boundaryCount2 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ G' g * ((ω.boundaryCount2 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast sampleDegrees) (by linarith)
  have hGrowth4 : (G m₂ : ℝ) * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ G' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_le_mul_of_nonneg_right (by exact_mod_cast n1) hEvalMem
  have hCoordEq2 : ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F ≤
      ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
    exact le_mul_of_one_le_right (mul_nonneg hCNonneg hFinrankNonneg) hL
  have hThetaEstimate2 : (0 : ℝ) ≤ ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * (ω.boundaryCount2 fun l => z.val (ξ l)) := mul_nonneg hCNonneg hBoundaryCountNonneg
  push_cast at hImageEq2 hRAux2
  rw [hHEstimate] at hν'
  rw [hA, hB, hSumMultEqFinrank] at hPAux3
  linarith [hPAux3, hν', r1, r2, hImageEq2, evalFour, hRAux2, hGrowth4, hCoordEq2, hThetaEstimate2]

end ArithmeticResults.LogCotangent2
