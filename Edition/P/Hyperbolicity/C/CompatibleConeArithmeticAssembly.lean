/- Reading edition
Combines the idempotence hypothesis and compatible arithmetic data with a cone presented
by homogeneous equations vanishing at the model coordinates.
-/

import P.Hyperbolicity.A.ArithmeticChartData
import P.Hyperbolicity.L.LocalLogarithmicDerivationBasis
import P.Hyperbolicity.C.ComplexEvaluationOnLocalizedCharts
import P.Hyperbolicity.L.LocalMatrixFactorizationAndRank
import P.Hyperbolicity.P.PolynomialFieldsTangentToCone

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2
open scoped Matrix

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ImportedModel k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem assemble_compatible_cone_data (hCover57 : ConeGeometry3) (hS : ProductCompatibility Y₀ Y g d n b₀) (D : DualLatticeSpanData Y₀ Y g d b₀)
    (C₀ : Cone (Y.M + 1) n) (G : Fin C₀.count → MvPolynomial (Fin (Y.M + 1)) k)
    (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (hGZero8 : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0)
    (hC₀ : IsHomogeneousRelationLocus (k := k) Y.x C₀.periodPoints2) (y : ComplexVec (Y.M + 1)) (hy : y ∈ C₀.periodPoints2) :
    (∀ c, C₀.IsTangent2 y (evalFieldCombination (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))).rank = n + 1 ∧
    (∀ c, evalFieldCombination (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c = 0 →
      evalFieldCombination (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = 0) ∧
    (∃ c, evalFieldCombination (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = y ∧
      evalFieldCombination (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
        fun a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.u a))) ∧
    ((∀ V, C₀.IsTangent2 y V → ∃ c, evalFieldCombination (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = V) ↔
      ∃ l, MvPolynomial.eval y (map (algebraMap k ℂ) (D.B l)) ≠ 0) := by
  have : CharZero k := ⟨fun a c h => by
    have := congrArg (algebraMap k ℂ) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩
  obtain ⟨hy0, hcone⟩ := (hC₀ y).mp hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨A, Q, W, L, Q', hL, hQ, hσ, hθ, hu, hWNeZero, hind⟩ := exists_local_eval_matrix_factors hS D hcone hb
  have htan : ∀ c, C₀.IsTangent2 y (evalFieldCombination (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c) :=
    eval_field_combination_tangent C₀ G hG hGZero8 hcone D.hSigmaHom D.hSigmaEval2
  have hSigmaEval : ∀ c, evalFieldCombination (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c =
      y b ^ D.e • (c ᵥ* A ᵥ* W) := by
    intro c
    funext l
    simp only [evalFieldCombination, complex_eval_map_eq_aeval, hσ, Matrix.vecMul_vecMul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hThetaLe3 : (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))) =
      y b ^ (D.e + D.kf) • (A * Q) := by
    ext i a
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, complex_eval_map_eq_aeval, hθ]
  have hThetaEval5 : ∀ c, evalFieldCombination (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
      c ᵥ* (y b ^ (D.e + D.kf) • (A * Q)) := by
    intro c
    rw [← hThetaLe3]
    funext a
    simp [evalFieldCombination, Matrix.vecMul, dotProduct]
  have hAction4 : ∀ i : Fin (n + 1),
      ∃ c, evalFieldCombination (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = W i := by
    intro i
    obtain ⟨c, hc⟩ := vec_mul_surjective_of_left_inverse hL ((y b ^ D.e)⁻¹ • Pi.single i 1)
    refine ⟨c, ?_⟩
    rw [hSigmaEval, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
    funext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨htan, ?_, ?_, ?_, ?_⟩
  · rw [hThetaLe3]
    exact rank_smul_mul_of_one_sided_inverses A Q hL hQ (pow_ne_zero _ hb)
  · intro c hc
    rw [hThetaEval5] at hc
    have h0 := vec_mul_eq_zero_of_smul_mul_eq_zero hQ (pow_ne_zero _ hb) hc
    rw [hSigmaEval, h0, Matrix.zero_vecMul, smul_zero]
  · obtain ⟨c, hc⟩ := vec_mul_surjective_of_left_inverse hL ((y b ^ (D.e - 1))⁻¹ • Pi.single 0 1)
    have hs : y b ^ (D.e - 1) ≠ 0 := pow_ne_zero _ hb
    refine ⟨c, ?_, ?_⟩
    · rw [hSigmaEval, hc]
      funext l
      have he : y b ^ D.e = y b ^ (D.e - 1) * y b := by
        rw [← pow_succ, Nat.sub_add_cancel D.hOneLeE7]
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        hWNeZero, he]
      field_simp
    · rw [hThetaEval5, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hc]
      funext a
      have he : y b ^ (D.e + D.kf) = y b ^ (D.e - 1) * y b ^ (D.kf + 1) := by
        rw [← pow_add]
        congr 1
        have := D.hOneLeE7
        omega
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        complex_eval_map_eq_aeval, hu, he]
      field_simp
  · obtain ⟨-, -, hClosed4⟩ := hCover57 _ _ C₀
    obtain ⟨-, ⟨V₀, hVAux3⟩, hSpan, -⟩ := hClosed4 y hy
    have hWAux2 : ∀ i, C₀.IsTangent2 y (W i) := by
      intro i
      obtain ⟨c, hc⟩ := hAction4 i
      rw [← hc]
      exact htan c
    have key := spans_iff_linear_independent (T := C₀.IsTangent2 y)
      ⟨_, hVAux3.2.1, hVAux3.2.2⟩ (fun B hMulT hBi V hV => hSpan B ⟨hy, hMulT, hBi⟩ V hV) hWAux2
    simp only [complex_eval_map_eq_aeval]
    rw [← hind]
    refine Iff.trans ?_ key
    refine forall_congr' fun V => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨y b ^ D.e • (c ᵥ* A), ?_⟩
      rw [hSigmaEval, ← Matrix.smul_vecMul]
      funext l
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    · rintro ⟨r, rfl⟩
      obtain ⟨c, hc⟩ := vec_mul_surjective_of_left_inverse hL ((y b ^ D.e)⁻¹ • r)
      refine ⟨c, ?_⟩
      rw [hSigmaEval, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
