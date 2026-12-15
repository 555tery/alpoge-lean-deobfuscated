/- Reading edition
Constructs nonsingular column choices by descending induction, analyzes rectangle matrices
at finite places, and derives the unindexed beta log sum lower bound from the product
configuration.
-/

import P.Arithmetic.P.PairedTorsionStageConstruction
import P.Arithmetic.R.RelativeHeightInequalityAndDescent
import P.Arithmetic.L.LocalExponentChoicesAndModelBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

namespace LargeCoordinateOfNoSmallTangent

theorem base_growth_zero_mono : Monotone (baseGrowth 0) := fun a b h => by
  unfold baseGrowth
  exact Nat.pow_le_pow_left (by omega) _

theorem le_base_growth_zero (b : ℕ) : b ≤ baseGrowth 0 b := by
  unfold baseGrowth
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem base_growth_iterate_mono {i j : ℕ} (b : ℕ) (h : i ≤ j) : (baseGrowth 0)^[i] b ≤ (baseGrowth 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map base_growth_zero_mono (le_base_growth_zero b) h

theorem succ_cube_le_base_growth_zero (g : ℕ) : (g + 1) ^ 3 ≤ baseGrowth 0 g := by
  unfold baseGrowth
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem level_one_cube_le_ten_iterates (g : ℕ) : importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) ≤ (baseGrowth 0)^[10] g := by
  unfold importedProjectiveLevelBound
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact base_growth_zero_mono.iterate 9 (succ_cube_le_base_growth_zero g)

theorem nested_quartic_le_base_growth_zero (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ baseGrowth 0 X := by
  unfold baseGrowth
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem scaled_level_one_le_level_two {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ importedProjectiveLevelBound 0 2 g := by
  set X := (baseGrowth 0)^[10] g with hX
  have hXAction : g ≤ X := base_growth_iterate_mono (i := 0) g (Nat.zero_le 10)
  have h₁ : importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) ≤ X := level_one_cube_le_ten_iterates g
  calc k * (N * (importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ baseGrowth 0 X := nested_quartic_le_base_growth_zero X
    _ = (baseGrowth 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ importedProjectiveLevelBound 0 2 g := base_growth_iterate_mono g (by norm_num)

theorem finite_place_integer_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem infinite_place_le_exp_log_house6 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (HeightElimination.logHouse t) := by
  unfold HeightElimination.logHouse
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem ht_div_le {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold StatementData.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem number_field_constant_nonneg3 (F : Type) [Field F] [NumberField F] : 0 ≤ fieldConstant2 F := by
  unfold fieldConstant2
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold StatementData.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end LargeCoordinateOfNoSmallTangent

open LargeCoordinateOfNoSmallTangent in
theorem exists_coordinate_height_lower_bound : LargeCoordinateOfNoSmallTangent := by
  intro _ exists_common_denominator3 hQuot F _ _ k s r g 𝓛 c x V A J hk hs hkLeG2 hsr _ hV hIndexJ hUpper
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply hUpper
  have hkLe4 : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (importedProjectiveLevelBound 0 2 g : ℕ) := by exact_mod_cast scaled_level_one_le_level_two hkLeG2 hsr
  have hGPos : 0 < ((importedProjectiveLevelBound 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < baseGrowth 0 g := by unfold baseGrowth; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (base_growth_iterate_mono (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((importedProjectiveLevelBound 0 2 g : ℕ) : ℝ) with hGEq2
  set G₁ : ℝ := ((importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with hRewrite14
  set N : ℝ := ((s + r : ℕ) : ℝ) with hNSpec
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := number_field_constant_nonneg3 F
  have hFunAux : 1 ≤ parameterHeight c := by
    unfold parameterHeight
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (c k)]
  rw [mul_add] at hIndexJ
  have hHeightLeJ : G * parameterHeight c ≤ J := by nlinarith
  have hProductLeJ : G * fieldConstant2 F ≤ J := by nlinarith
  have hJNonneg : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [hNSpec]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (parameterHeight c + ∑ l, ht (x l)) := by
    intro l
    have h := hQuot ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← hRewrite14] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (parameterHeight c + ∑ l, ht (x l)) := by unfold parameterHeight; ring
  have general_type_specialization_of_inputs : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := ht_div_le (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (parameterHeight c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * parameterHeight c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => general_type_specialization_of_inputs l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [hNSpec]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F) ≤ J := by
    have hGEstimate3 : G * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * fieldConstant2 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ hGPos
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have hkMul : ∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := exists_common_denominator3 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have hCoord : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [hCoord, zero_mul, sub_zero]
    exact finite_place_integer_le_one w _
  · intro w l
    rw [hCoord]
    exact le_trans (infinite_place_le_exp_log_house6 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 hkMul))

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

private theorem ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_nonneg20 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ parameterHeight c := by
  unfold parameterHeight
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)]

private theorem fieldConstant_nonneg3 (K : Type) [Field K] [NumberField K] : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem number_field_constant_nonneg3 (K : Type) [Field K] [NumberField K] : 0 ≤ fieldConstant2 K := by
  unfold fieldConstant2
  linarith [Real.log_natCast_nonneg (finrank ℚ K), fieldConstant_nonneg3 K]

private theorem le_succ_pow_self (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem le_derivative_threshold (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem local_derivative_bounds : ParameterBoundStatement := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK hApproximation hKW hT hNatDeg2 hIndexJ
  refine ⟨(le_derivative_threshold k K s y).trans (hT.trans (hApproximation.trans hNatDeg2)),
    hK.trans ((le_succ_pow_self K).trans (hKW.trans hNatDeg2)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (height_nonneg20 c) (number_field_constant_nonneg3 F))).trans hIndexJ

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open Matrix

namespace NonsingularColumnChoicesExist
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem last_column_choice_det_ne_zero (d : HeightSetup F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = logTangentMatrix d.x V * C) :
    ((d.eventual_base_mem finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have hUniform2 : ((d.eventual_base_mem finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [HeightSetup.eventual_base_mem, hν, logTangentMatrix, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [HeightSetup.eventual_base_mem]
    · simp [HeightSetup.eventual_base_mem]
    · simp [HeightSetup.eventual_base_mem, one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, hUniform2, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC

theorem exists_nonsingular_choice_of_succ (d : HeightSetup F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.eventual_base_mem π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.eventual_base_mem π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.eventual_base_mem π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.eventual_base_mem (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, HeightSetup.eventual_base_mem, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, HeightSetup.eventual_base_mem, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi

end NonsingularColumnChoicesExist

open NonsingularColumnChoicesExist in
theorem nonsingular_column_choices_exist : NonsingularColumnChoicesExist := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.eventual_base_mem π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using last_column_choice_det_ne_zero d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact exists_nonsingular_choice_of_succ d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.UniformExplicitBoundsForm ArithmeticCore.UniformExplicitBoundsForm.LocalModelEstimates

namespace RectanglePlaceMatrixConditions
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def columnUpdateInverse (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem update_col_one_mul_vec_apply (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l =
        (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem update_col_mul_column_inverse {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * columnUpdateInverse i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => columnUpdateInverse i₀ e u k j) i = _
  rw [update_col_one_mul_vec_apply]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [columnUpdateInverse]
      field_simp
    · simp [columnUpdateInverse, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [columnUpdateInverse, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem order_eq_of_mutual_norm_bounds {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (hOrderOne5 : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := log_prime_norm_pos w
  have projectiveDenominator : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul projectiveDenominator.ne' (by positivity), Real.log_zpow, log_place_eq_neg_order_mul w hy, log_place_eq_neg_order_mul w hu, hOrderOne5] at a₁
  rw [Real.log_div (by positivity) projectiveDenominator.ne', Real.log_zpow, log_place_eq_neg_order_mul w hy, log_place_eq_neg_order_mul w hu, hOrderOne5] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem norm_eq_inv_abs_norm_of_order_one {w : FinitePlace F} {u : F} (hu : u ≠ 0) (hOrderOne5 : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have shiftedPoint : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := log_place_eq_neg_order_mul w hu
  rw [hOrderOne5, Int.cast_one, one_mul, logPrimeNorm, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 shiftedPoint) h

end RectanglePlaceMatrixConditions
open RectanglePlaceMatrixConditions

theorem finite_place_rectangle_condition : RectanglePlaceMatrixConditions := by
  intro F ι _ _ _ _ K D W x J u integerShift κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, hPointwise2⟩, -, hS, huw, hExp, hBase4⟩ := h₁ w
  have hAux4 := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (hPointwise2 hk)
    obtain ⟨hOrderOne5, hwe⟩ := hBase4 hk
    have hM := update_col_mul_column_inverse he hAux4
    show (rectanglePlaceMatrix (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [rectanglePlaceMatrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v hWitness => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [columnUpdateInverse, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) :
            F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact int_cast_place_le_one w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (columnUpdateInverse (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t
          (κ₁ w).i₀ := by
        intro l
        rw [← update_col_one_mul_vec_apply (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, norm_eq_inv_abs_norm_of_order_one hAux4 hOrderOne5, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hWitness _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          order_eq_of_mutual_norm_bounds (hx l) hAux4 hOrderOne5 (hExp l).1 (by simpa [hk] using (hExp l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact hWitness l
  · have h1 : rectanglePlaceMatrix (κ₁ w) (u false) = 1 := by simp [rectanglePlaceMatrix, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v hWitness =>
        ⟨0, by simp, fun l => by simpa using hWitness l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

theorem unindexed_beta_log_sum_lower_bound : UnindexedBetaLogSumLowerBound := by
  intro productConfig F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hApprox, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have hKey6 : ∀ κ, κ.IsAdmissible12 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := productConfig F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.integerShift d.κ₁ S ch.shape
    (d.infinitePlaceClass ch) (d.finitePlaceClass ch) ch.l₁ e d.t hApprox.ne_zero hK
    (fun w => hKey6 _ (hK.2.1 w).1 _) (fun w => hKey6 _ (hK.2.2.1 w).1 _)
  have hIndexJ : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left hIndexJ hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end ArithmeticCore.FixedDegree2

end
