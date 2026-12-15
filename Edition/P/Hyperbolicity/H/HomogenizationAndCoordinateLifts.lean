/- Reading edition
Defines homogenization using a chosen coordinate and constructs homogeneous coordinate
lifts that preserve a nonvanishing boundary equation at the given complex point.
-/

import P.Hyperbolicity.A.ArithmeticChartData
import P.Hyperbolicity.C.ComplexEvaluationOnLocalizedCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

section Auxiliary52

variable {k : Type} [Field k] {N : ℕ}

def homogenizeAt6 (b : Fin N) (T : ℕ) (P : MvPolynomial (Fin N) k) : MvPolynomial (Fin N) k :=
  ∑ j ∈ Finset.range (T + 1), homogeneousComponent j P * X b ^ (T - j)

theorem homogenizeAt_isHomogeneous2 (b : Fin N) (T : ℕ) (P : MvPolynomial (Fin N) k) :
    (homogenizeAt6 b T P).IsHomogeneous T := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hj : j ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simpa [Nat.add_sub_cancel' hj] using
    (homogeneousComponent_isHomogeneous j P).mul (isHomogeneous_X_pow (R := k) b (T - j))

theorem aeval_homogenizeAt {L : Type} [Field L] [Algebra k L] (b : Fin N) {T : ℕ}
    {P : MvPolynomial (Fin N) k} (hT : P.totalDegree ≤ T) (v : Fin N → L) (hb : v b ≠ 0) :
    aeval v (homogenizeAt6 b T P) = v b ^ T * aeval (fun i => v i / v b) P := by
  have hWitness : v = v b • fun i => v i / v b := by
    funext i
    simp [mul_div_cancel₀ _ hb]
  have hP : P = ∑ j ∈ Finset.range (T + 1), homogeneousComponent j P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j hj hj' => ?_
    refine homogeneousComponent_eq_zero _ _ ?_
    simp only [Finset.mem_range, not_lt] at hj'
    omega
  conv_rhs => rw [hP]
  rw [homogenizeAt6, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_pow, aeval_X]
  have hc : aeval v (homogeneousComponent j P) =
      v b ^ j * aeval (fun i => v i / v b) (homogeneousComponent j P) := by
    conv_lhs => rw [hWitness]
    exact JacobianRankCriterion.aeval_smul_of_is_homogeneous10 (homogeneousComponent_isHomogeneous j P) _ _
  have : v b ^ T = v b ^ j * v b ^ (T - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [hc, this]
  ring

end Auxiliary52

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ImportedModel k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem exists_homogeneous_coordinate_lift (hS : ProductCompatibility Y₀ Y g d n b₀) (D : DualLatticeSpanData Y₀ Y g d b₀) (y : ComplexVec (Y.M + 1))
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) (hy0 : y ≠ 0)
    (hB : ∃ l, MvPolynomial.eval y (map (algebraMap k ℂ) (D.B l)) ≠ 0) :
    ∃ (a : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ) (c : K),
      (∀ i, (a i).IsHomogeneous e ∧ aeval Y.x (a i) = c * Y₀.x i) ∧ (fun i => aeval y (a i)) ≠ 0 ∧
        ∃ l, aeval (fun i => aeval y (a i)) (g l) ≠ 0 := by
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
  obtain ⟨φ, hφ⟩ := exists_chart_eval_hom Y hy hb
  set c₀ := b₀ b
  have hw : ∀ i, Y₀.x i / Y₀.x c₀ ∈ Y.chart2 b := fun i => hS.hChartLe2 b (coord_ratio_mem_chart2 Y₀ c₀ i)
  let w : Fin (Y₀.M + 1) → Y.chart2 b := fun i => ⟨_, hw i⟩
  have hP : ∀ i, ∃ P : MvPolynomial (Fin (Y.M + 1)) k,
      aeval (fun j => Y.x j / Y.x b) P = (w i : K) := by
    intro i
    have : (w i : K) ∈ (aeval (R := k) fun j => Y.x j / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (w i).2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  choose P hGeneratedAux using hP
  set T := Finset.univ.sup fun i => (P i).totalDegree
  have hT : ∀ i, (P i).totalDegree ≤ T := fun i => Finset.le_sup (f := fun i => (P i).totalDegree)
    (Finset.mem_univ i)
  have hxb : Y.x b ≠ 0 := Y.x_ne b
  have hay : ∀ i, aeval y (homogenizeAt6 b T (P i)) = y b ^ T * φ (w i) := by
    intro i
    rw [aeval_homogenizeAt b (hT i) y hb, hφ (P i) (w i) (hGeneratedAux i).symm]
  refine ⟨fun i => homogenizeAt6 b T (P i), T, Y.x b ^ T / Y₀.x c₀,
    fun i => ⟨homogenizeAt_isHomogeneous2 b T _, ?_⟩, ?_, ?_⟩
  · rw [aeval_homogenizeAt b (hT i) Y.x hxb, hGeneratedAux i]
    simp only [w]
    field_simp [Y₀.x_ne c₀]
  · intro h
    have := congrFun h c₀
    simp only [Pi.zero_apply] at this
    rw [hay c₀] at this
    have hw1 : w c₀ = 1 := Subtype.ext (by simp [w, div_self (Y₀.x_ne c₀)])
    rw [hw1, map_one, mul_one] at this
    exact pow_ne_zero _ hb this
  ·
    obtain ⟨L, hL⟩ := hB
    rw [eval_map, ← aeval_def] at hL
    have hβ : (Y.x b ^ D.eB)⁻¹ • D.β L ∈ chartFunctionSpan Y₀ Y g d c₀ b := by
      rw [D.hSpanBeta b]
      exact Submodule.subset_span ⟨L, rfl⟩
    have hBetaLe2 : aeval Y.x (D.B L) / Y.x b ^ D.eB ∈ Y.chart2 b :=
      homogeneous_ratio_mem_chart Y b (D.hBHom L)
    have hyL := aeval_eq_coord_pow_mul_chart_eval Y hb hφ (D.hBHom L) ⟨_, hBetaLe2⟩ rfl
    rw [hyL] at hL
    have hPhiBeta : φ ⟨_, hBetaLe2⟩ ≠ 0 := right_ne_zero_of_mul hL
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hβ
    let f : Fin s → Y.chart2 b := fun l => ⟨_, chartFunction_mem_chart hS.homogeneous (hS.hChartLe2 b) l⟩
    have hsum : (⟨_, hBetaLe2⟩ : Y.chart2 b) = ∑ l, r l * f l := by
      apply Subtype.ext
      change aeval Y.x (D.B L) / Y.x b ^ D.eB = ((∑ l, r l * f l : Y.chart2 b) : K)
      rw [D.hBEval, div_eq_inv_mul, ← smul_eq_mul, ← hr]
      push_cast
      rfl
    rw [hsum, map_sum] at hPhiBeta
    simp only [map_mul] at hPhiBeta
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPhiBeta
    refine ⟨l, ?_⟩
    have hgl : aeval (fun i => aeval y (homogenizeAt6 b T (P i))) (g l) = (y b ^ T) ^ d * φ (f l) := by
      have h1 : (fun i => aeval y (homogenizeAt6 b T (P i))) = y b ^ T • fun i => φ (w i) := by
        funext i
        rw [hay i]
        rfl
      rw [h1, JacobianRankCriterion.aeval_smul_of_is_homogeneous10 (hS.homogeneous l)]
      congr 1
      have h2 : (fun i => φ (w i)) = φ ∘ w := rfl
      rw [h2]
      have h3 : aeval (⇑φ ∘ w) (g l) = φ (aeval w (g l)) := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rfl
      rw [h3]
      congr 1
      apply Subtype.ext
      have h4 : ((aeval w (g l) : Y.chart2 b) : K) = aeval (fun i => Y₀.x i / Y₀.x c₀) (g l) := by
        change (Y.chart2 b).val (aeval w (g l)) = _
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rfl
      have h5 := JacobianRankCriterion.aeval_smul_of_is_homogeneous10 (hS.homogeneous l) (Y₀.x c₀)⁻¹ Y₀.x
      have h6 : (Y₀.x c₀)⁻¹ • Y₀.x = fun i => Y₀.x i / Y₀.x c₀ := by
        funext i
        simp [div_eq_inv_mul]
      rw [h4, ← h6, h5]
      simp only [f, chartFunction, inv_pow, div_eq_inv_mul]
      rfl
    rw [hgl]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hb)) (right_ne_zero_of_mul hl)

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
