/- Reading edition
Bounds absolute values at infinite places by the house and its logarithm, proves triangle
inequalities, and finds a small integer shift α′ + jα that stays large at every place.
-/

module
public import P.Roth.D.DiscriminantControlledArithmeticBounds
public import P.Roth.M.MinkowskiIntegralVectorScaling
public import P.Roth.I.IntegralApproximationAtInfinitePlaces
public import P.Roth.H.HeightAndFrameNormFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField ArithmeticCore

namespace HouseBounds

variable {F : Type} [Field F] [NumberField F]

theorem house_le_of_forall_place_le3 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem infinite_place_le_house12 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem infinite_place_le_exp_log_house5 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (HeightElimination.logHouse x) := by
  unfold HeightElimination.logHouse
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (infinite_place_le_house12 w _).trans (le_max_right _ _)

theorem log_house_le_of_forall_place_le_exp (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : HeightElimination.logHouse x ≤ A := by
  unfold HeightElimination.logHouse
  have hh := house_le_of_forall_place_le3 (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

theorem log_house_nonneg6 (x : 𝓞 F) : 0 ≤ HeightElimination.logHouse x :=
  Real.log_nonneg (le_max_left _ _)

theorem infinite_place_add_le (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem infinite_place_sub_le (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem infinite_place_nat_cast6 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem embedding_im_eq_zero_of_is_real {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

theorem false_of_two_small_linear_combinations (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) : False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have hDenPos : (0 : ℝ) < 2 * d + 2 := by positivity
  have hMEq : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have hQPos : 0 < q := div_pos hm hDenPos
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, infinite_place_nat_cast6]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := infinite_place_sub_le w _ _
  have hDiffGeOne : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have hMLe : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have hTriangle : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := infinite_place_sub_le w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, infinite_place_nat_cast6]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

theorem exists_shift_weighted_dist_le (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ shiftCoeff2 : ℕ, shiftCoeff2 ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + shiftCoeff2 * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (false_of_two_small_linear_combinations w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (false_of_two_small_linear_combinations w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have hCardLe : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨shiftCoeff2, hMem, hNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨shiftCoeff2, by simpa [Nat.lt_succ_iff] using hMem, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact hNotMem (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hMem, hlt⟩⟩)

theorem lower_bound_of_weighted_sum_and_upper_bound (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (hhLeU : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) hDNonneg) (sub_nonneg.2 hhLeU)]
  exact le_of_mul_le_mul_left key (by linarith)

theorem infinite_norm_pair_eq_max (w : InfinitePlace F) (x : Fin 2 → F) : infiniteNorm2 w x = max (w (x 0)) (w (x 1)) := by
  unfold infiniteNorm2
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

theorem exists_scaled_pair_with_bezout_bounds (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ absoluteLogProjectiveHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (absoluteLogProjectiveHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * absoluteLogProjectiveHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with hXDef4
  have hXiCastNeZero : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => hXiCastNeZero (by simpa [hXDef4] using congrFun h 0)
  obtain ⟨μ, hμ, hint, hScaleBound30, hfin⟩ := integral_vector_scaling_bound 2 d F hd X hX
  have hC : ((integralPointScalingConstant d : ℕ) : ℝ) = 2 * d + 2 := by simp [integralPointScalingConstant]
  rw [hC] at hScaleBound30 hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have hSmulNeZero : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have hVecNeZero : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ hXiCastNeZero h1
  have hProdFormula := NumberField.absNorm_mul_finprod_finitePlace_eq_one hVecNeZero
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with hNSpec
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, finiteNorm2 v (μ • X) with hPEq
  have hFinprodEq : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [hPEq]
    congr 1
    funext v
    unfold finiteNorm2
    rw [← hY]
  rw [hFinprodEq] at hProdFormula
  have hP0 : 0 ≤ P := finprod_nonneg fun v => MinkowskiScaling.finite_norm_nonneg v _
  have hNNeZero : N ≠ 0 := by
    intro h
    rw [h] at hProdFormula
    simp at hProdFormula
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 hNNeZero
  have hOneLeNCast : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNLeExp : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← hProdFormula]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have hLogNLe : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) hNLeExp
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hOneLeNCast hP0]
  have hPPos : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at hProdFormula; simp at hProdFormula)
  have hrel := (height_basic_facts.2.2.1 F 2 (μ • X) hSmulNeZero).1
  have hHeightBound28 := (height_basic_facts.2.2.1 F 2 X hX).2
  have hHeightSmul := height_basic_facts.1 F 2 X μ hμ
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hLogHeight : Real.log (relativeMultiplicativeHeight (μ • X)) = d * absoluteLogProjectiveHeight X := by
    rw [← hHeightSmul]
    unfold absoluteLogProjectiveHeight
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, infiniteNorm2 w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [infinite_norm_pair_eq_max]
    rfl
  have hMaxPos : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact MinkowskiScaling.infinite_norm_pos3 w _ hSmulNeZero
  have hHeightScale : relativeMultiplicativeHeight (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult) * P := by
    unfold relativeMultiplicativeHeight
    rw [hPEq]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, hLogNLe, hHeightBound28, fun w => by rw [← hm]; exact hScaleBound30 w, ?_⟩
  have hProdPos2 : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hMaxPos w) _
  have hsplit : Real.log (relativeMultiplicativeHeight (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F)))) + Real.log P := by
    rw [hHeightScale, Real.log_mul hProdPos2.ne' hPPos.ne',
      Real.log_prod (fun w _ => (pow_pos (hMaxPos w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have hLogPNonpos : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end HouseBounds

set_option maxHeartbeats 1000000 in
open HouseBounds in
theorem two_variable_approximation_bound : BoundedShiftedPairFactorization := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, hLogNLe, hHeightBound28, hScaleBound30, hsum⟩ :=
    exists_scaled_pair_with_bezout_bounds d hd ξ₁ ξ₂ hξ
  set h := absoluteLogProjectiveHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with hDef2
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have hSGeOne : 1 ≤ s0 := by
    have := Real.log_nonneg (MinkowskiScaling.one_le_abs_discr (K := F))
    linarith
  have hDGeOne : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : discriminantHeightBound F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [discriminantHeightBound, discriminantHeightConstant]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with hSum14
  have hCPos : 0 < C := by positivity
  have hOneLeNCast : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNLeExp : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 hLogNLe
  have hXiCastNeZero : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hANeZero : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ hXiCastNeZero
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with hMDef
  have hMPos : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 hANeZero) (le_max_left _ _)
  have hALeM : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have hAPrimeLeM : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have hMUpper : ∀ w, M w ≤ Real.exp (h + C * s0) := hScaleBound30
  have hLogMLower : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := lower_bound_of_weighted_sum_and_upper_bound d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (hMPos w) (hMUpper w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have hMLower : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (hMPos w)]
    exact Real.exp_le_exp.2 (hLogMLower w)
  obtain ⟨shiftCoeff2, hJ, hGood⟩ := exists_shift_weighted_dist_le d hd (a : F) (a' : F) hMPos
  set cc : 𝓞 F := a' + (shiftCoeff2 : 𝓞 F) * a with hCcDef
  have hCCEq : (cc : F) = a' + (shiftCoeff2 : F) * a := by rw [hCcDef]; push_cast; ring
  have hCCLower : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [hCCEq]; exact hGood w
  have hPlacePos : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (hMPos w) hCPos) (hCCLower w)
  have hCCNeZero : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (hPlacePos w)
  have hCCNeZeroInt : cc ≠ 0 := fun h => hCCNeZero (by rw [h]; simp)
  have hJLeD : (shiftCoeff2 : ℝ) ≤ d := by exact_mod_cast hJ
  have hCCUpper : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [hCCEq]
    calc w ((a' : F) + shiftCoeff2 * a) ≤ w (a' : F) + w ((shiftCoeff2 : F) * a) := infinite_place_add_le w _ _
      _ = w (a' : F) + shiftCoeff2 * w (a : F) := by rw [map_mul, infinite_place_nat_cast6]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), hALeM w, hAPrimeLeM w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * shiftCoeff2, c₁, by rw [← hc, hCcDef]; ring⟩
  have hBezout : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, hBetaInt, hβ⟩ := archimedean_integer_approximation d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => embedding_im_eq_zero_of_is_real hw _)
  have hK : ((integralApproximationDegreeFactor d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [integralApproximationDegreeFactor]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with hKEq
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, hBetaInt⟩, rfl⟩
  have hApproxLe : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, hGEq⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * shiftCoeff2) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * shiftCoeff2) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [hGEq]
    rw [hCCEq, ha, ha'] at hBezout
    linear_combination hBezout
  have hSDiffEq : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ hCCNeZero]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination hBezout
  have hTSumEq : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have hDExp : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hCSLe : C * s0 ≤ discriminantHeightBound F d := by rw [hS, hSum14]; nlinarith
  have hCSDLe : C * s0 + d ≤ discriminantHeightBound F d := by rw [hS, hSum14]; nlinarith
  have hKCSLe : K * s0 + d + C * s0 ≤ discriminantHeightBound F d := by rw [hS, hSum14, hKEq]; nlinarith
  have hKCSumLe : (K + C) * s0 + (2 * d + 2) ≤ discriminantHeightBound F d := by rw [hS, hSum14, hKEq]; nlinarith
  have hDCSLe : (d : ℝ) * (C * s0) ≤ discriminantHeightBound F d := by rw [hS, hSum14]; nlinarith
  have hS0 : 0 ≤ discriminantHeightBound F d := le_trans (by positivity) hCSLe
  have hA : 0 ≤ h + discriminantHeightBound F d := by linarith
  have hCCExpLe : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := hCCUpper w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul hDExp (hMUpper w) (hMPos w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have hHeightsLe : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], HeightElimination.logHouse x ≤ h + discriminantHeightBound F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine log_house_le_of_forall_place_le_exp _ hA fun w => ?_
      exact (hALeM w).trans ((hMUpper w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine log_house_le_of_forall_place_le_exp _ hA fun w => ?_
      exact (hCCExpLe w).trans (Real.exp_le_exp.2 (by linarith))
    · refine log_house_le_of_forall_place_le_exp _ hA fun w => ?_
      rw [hSDiffEq, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (hApproxLe w) (hCCExpLe w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + discriminantHeightBound F d) := Real.exp_le_exp.2 (by linarith)
    · refine log_house_le_of_forall_place_le_exp _ hA fun w => ?_
      rw [hTSumEq]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have hProdLeE : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (hApproxLe w) ((hALeM w).trans (hMUpper w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have hNDivLe : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, infinite_place_nat_cast6, div_le_iff₀ (hPlacePos w)]
        have hCLeExp : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [hSum14]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul hCLeExp hNLeExp (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [hKEq, hSum14]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := hCCLower w
          rw [div_le_iff₀ hCPos] at this
          linarith [hMLower w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 hCPos
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) * a) :=
            infinite_place_sub_le w _ _
        _ ≤ E + E := add_le_add hNDivLe hProdLeE
        _ ≤ Real.exp 1 * E := by nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + discriminantHeightBound F d) := Real.exp_le_exp.2 (by linarith)
  have hgBound : HeightElimination.logHouse g ≤ max (HeightElimination.logHouse ξ₁) (HeightElimination.logHouse ξ₂) +
      discriminantHeightBound F d := by
    set L := max (HeightElimination.logHouse ξ₁) (HeightElimination.logHouse ξ₂) with hL
    have hLNonneg : 0 ≤ L := le_trans (log_house_nonneg6 ξ₁) (le_max_left _ _)
    refine log_house_le_of_forall_place_le_exp _ (by linarith) fun w => ?_
    have hMuPos : 0 < w μ := w.pos_iff.2 hμ
    have hMaxLeExpL : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((infinite_place_le_exp_log_house5 w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((infinite_place_le_exp_log_house5 w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have hMFactor : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [hMDef, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ hMuPos.le).symm
    have hgMulMUpper : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [hMFactor, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, infinite_place_nat_cast6]
      rw [e]
      exact mul_le_mul hNLeExp hMaxLeExpL (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have hMLower2 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (hMLower w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(hMPos w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) hgMulMUpper (Real.exp_pos _) hMLower2
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + discriminantHeightBound F d) := Real.exp_le_exp.2 (by linarith)
  have hLogNormLower : (d : ℝ) * h - discriminantHeightBound F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have hProdEqAbsNorm : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← hProdEqAbsNorm, Real.log_prod (fun w _ => (pow_pos (hPlacePos w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (hMPos w).ne' hCPos.ne']
      exact Real.log_le_log (div_pos (hMPos w) hCPos) (hCCLower w)
    have hSumMultEqD : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hSumMultEqD]
    have hLogCUpper : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos hCPos
      rw [hSum14] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ discriminantHeightBound F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left hLogCUpper (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), shiftCoeff2, hJ, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, hCCNeZeroInt, hHeightsLe, hgBound, hLogNormLower⟩
  · unfold integerLogHeight
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right hOneLeNCast]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + shiftCoeff2 * ξ₁) = (g : F) * cc := by
      rw [hCCEq, ha, ha']
      linear_combination (-((ξ₂ : F) + shiftCoeff2 * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

end ArithmeticCore.Roth2.Subspace2
