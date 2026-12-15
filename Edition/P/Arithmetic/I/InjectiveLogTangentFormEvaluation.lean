/- Reading edition
Uses the identity block and nonzero coordinates to prove injectivity of the logarithmic
tangent matrix and relates its matrix products to scaled form evaluations.
-/

import P.Arithmetic.T.TangentBasesAndStageConstruction

noncomputable section
namespace ArithmeticCore.FixedDegree2
namespace InjectiveFormEvaluation

variable {F : Type} [Field F] {s r : ℕ}

theorem scaled_matrix_mulVec_injective (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (logTangentMatrix x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, logTangentMatrix, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem vecMul_div_eq_scaled_mul (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (logTangentMatrix x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, logTangentMatrix, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end InjectiveFormEvaluation

open InjectiveFormEvaluation in
theorem injective_form_evaluation_holds : InjectiveFormEvaluation := by
  intro hMin F _ _ k s r x V Φ S J _ hx hV hVAux hns
  obtain ⟨C, L, hC, hmono, hBounded, hsum, hProdBound⟩ := hMin F (Fin s ⊕ Fin r) s (logTangentMatrix x V) Φ S
    (scaled_matrix_mulVec_injective x V hx hV) fun w => ⟨(hVAux w).1, (hVAux w).2.1, (hVAux w).2.2.1⟩
  refine ⟨logTangentMatrix x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, hBounded, hsum, hProdBound⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (hVAux w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have hVecMulEq : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (logTangentMatrix x V * C) l a := funext (vecMul_div_eq_scaled_mul x V C a)
    rw [hVecMulEq]
    exact (hBounded l a).1 w
  · rw [vecMul_div_eq_scaled_mul]
    exact ((hBounded l a).2 w).trans (Real.exp_le_exp.mpr hle)

end ArithmeticCore.FixedDegree2
