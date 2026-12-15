/- Reading edition
Collects monotonicity facts for size and auxiliary-polynomial predicates and elementary
real inequalities, then combines them to prove the height iteration step for
characteristic polynomial coefficients.
-/

import P.Arithmetic.T.TangentSystemHeightIteration
import P.Arithmetic.I.InvariantSizeAndLevelGrowthBounds

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (ht)

namespace HeightComparison

theorem ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height2 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤ height2 c := by
  unfold height2
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (c k)]

theorem bounded_mono140 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : ArithmeticCore.V.Vojta.Bounded2 g P) (hg : g ≤ g') :
    ArithmeticCore.V.Vojta.Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem system_size_mono {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : RationalPolynomialData σ r} {g g' : ℕ} (h : 𝓛.Size2 g)
    (hg : g ≤ g') : 𝓛.Size2 g' :=
  ⟨h.1.trans hg, fun i => bounded_mono140 (h.2.1 i) hg, fun i => bounded_mono140 (h.2.2 i) hg⟩

theorem relation_height_bound_mono {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : HasBoundedRelation e r t) (he : e ≤ e') (hr : r ≤ r') : HasBoundedRelation e' r' t := by
  obtain ⟨H, hH, hHRel, hc, hHSpec⟩ := h
  exact ⟨H, hH, hHRel.trans he, fun α => (hc α).trans hr, hHSpec⟩

theorem relation_of_zero_coordinate {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ} {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : HasBoundedRelation e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [StatementData.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem tangent_rows_linear_independent {k : Type} [Field k] {d : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (hWitness : IsCompatible4 𝓛 c a v) : LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hWitness.1, Pi.zero_apply] at h0
  simpa using h0

theorem half_quotient_le_mul_sub {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJNonneg : 0 ≤ J) (hWitness : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hANonneg : 0 ≤ A := le_trans (div_nonneg hJNonneg (by positivity)) hWitness
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hANonneg hs1
  have hDivJHalves : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeHalfQuotient : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_le_cube_mul_height {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (hValLe7 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C) (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (hIndexJ : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hCardReal : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have hBoundNonneg : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have hCubeBound18 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := Finset.sum_le_sum fun i _ => hValLe7 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right hCardReal hBoundNonneg
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem growth_mul_le_height_div {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hIndexJ : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast mul_le_pow_double_exp hG
  push_cast at h1 hIndexJ
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := hIndexJ

theorem parameter_and_one_le_height {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (hIndexJ : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast self_le_pow_double_exp Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end HeightComparison

theorem height_estimate_of_lifting_data : HeightIterationStep := by
  intro hSL hFAux hTB hA hAuxiliaryBound hCAux hGM hTranslate hPeriodAux k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize hCoeffCondition hs hL hNoPair
    hIndexJ
  have hSixLe : 6 ≤ factorialBound d := HeightComparison.six_le_invariantSizeBound d
  have hSixteenDSq : 16 * d ^ 2 ≤ factorialBound d := HeightComparison.sixteen_mul_sq_le_invariantSizeBound d
  have hSizeLe : 4 * (n + 2) * factorialBound d ≤ factorialTowerBound d n L := (HeightComparison.levelParameter_lower_bounds d n L).2
  have hS0 : 0 ≤ logDegreeDiscScale (2 ^ 2 ^ factorialTowerBound d n L) k := le_trans zero_le_one ((hSL k).2 _).1
  obtain ⟨hJ0, hJ1⟩ := HeightComparison.parameter_and_one_le_height (HeightComparison.one_le_height2 c) hS0 hIndexJ
  have hJNonneg : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, lmulCharpolyCoeffs k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact HeightComparison.relation_of_zero_coordinate (t := lmulCharpolyCoeffs k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg hJNonneg (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, hWitness⟩ := hTB k d 𝓛 c _ hCoeffCondition
  obtain ⟨N, ξ, hN, hξ, hTranslateSpec⟩ := hTranslate d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (factorialBound d) := le_max_left _ _
  have hg2 : factorialBound d ≤ max (2 ^ 2 ^ L) (factorialBound d) := le_max_right _ _
  have hsize' := HeightComparison.system_size_mono hsize hg1
  rcases hA d k d _ N 𝓛 c _ v ξ le_rfl hsize' hCoeffCondition hWitness fun i => HeightComparison.bounded_mono140 (hξ i) hg2 with
    hrel | hLocal9
  ·
    have hFAuxInst := HeightComparison.projective_level_le_double_exp hFAux d n L
    exact HeightComparison.relation_height_bound_mono hrel hFAuxInst
      (HeightComparison.growth_mul_le_height_div hFAuxInst (by linarith [HeightComparison.one_le_height2 c]) hS0 hIndexJ)
  have hG := hTranslateSpec k F x₀ 𝓛.s v hd hx0 hx1 (HeightComparison.tangent_rows_linear_independent hWitness) hLocal9
  obtain ⟨r, extendedSystem, c', x, V, A, f, hr, hsr, hSystemSpec, hSystemSize, hc', hApprox, hfAux, hxf, hxP⟩ :=
    hAuxiliaryBound k d _ (factorialBound d) N 𝓛 c _ v ξ (by omega) hg2 hsize' hCoeffCondition hWitness hξ hz
  have hHeightLower : 2 * ((n : ℝ) + 2) * (factorialBound d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * factorialBound d : ℕ) : ℝ) ≤ (factorialTowerBound d n L : ℝ) := by exact_mod_cast hSizeLe
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (factorialBound d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * symmetricTowerExcess x₀ - factorialBound d :=
    HeightComparison.half_quotient_le_mul_sub hs hJNonneg hNoPair hHeightLower
  have hG' : HasHeightGap x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine hGM k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (lmulCharpolyCoeffs k d x₀) (ξ i) ≠ 0} => aeval (lmulCharpolyCoeffs k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (lmulCharpolyCoeffs k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (lmulCharpolyCoeffs k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have hValLe7 : ∀ l, ht (x l) ≤ (factorialBound d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + factorialBound d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (hCAux k F d x₀ hd).2 _ P hP
  have hDLeSq : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * factorialBound d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := HeightComparison.sum_le_cube_mul_height _ hValLe7 hcard hSixLe hSixteenDSq hJ1
  have hCubeBound18 : 2 * factorialBound d ≤ factorialBound d ^ 3 := by
    have e : factorialBound d ^ 3 = factorialBound d * factorialBound d * factorialBound d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul hSixLe hSixLe))
  have hrel := hPeriodAux k (factorialBound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r extendedSystem c' x V A (ht x₀) (by omega)
    (HeightComparison.two_mul_add_two_le_pow d n L hL) hs hr (by omega) hSystemSpec
    (HeightComparison.system_size_mono hSystemSize (HeightComparison.twice_max_factorial_add_one_le d L)) hApprox (by rw [hc']; exact hIndexJ) hsum hG'
  rw [hfAux] at hrel
  exact hrel

end ArithmeticCore.UniformExplicitBoundsForm
