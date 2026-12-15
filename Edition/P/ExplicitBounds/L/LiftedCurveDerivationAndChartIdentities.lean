/- Reading edition
Relates a derivation on lifted curve coordinates to ordinary partial differentiation and
uses affine chart scaling to establish discriminant and derivative nonvanishing
conditions.
-/

import P.ExplicitBounds.W.WittEmbeddingEvaluationAndWeightBounds
import P.ExplicitBounds.W.WittTaylorOperatorHomogeneity
import P.ExplicitBounds.D.DehomogenizedCurveDerivativeBounds
import P.ExplicitBounds.H.HomogeneousBinaryFormDivision

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

section Level
variable {K : Type} [Field K]

private theorem is_weighted_homogeneous_rename2 {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra hNonzero
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact hNonzero (by rw [← hu, weight_mapDomain]; exact h hu0)

private theorem weighted_homogeneous_lift_int {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (curveWeights a j : ℤ)) e) :
    (renameToZerothCoordinates2 K h).IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ)) e := by
  have hw : (fun v => (curveWittWeights a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (curveWeights a j : ℤ) := by
    funext j
    simp [curveWittWeights]
  exact is_weighted_homogeneous_rename2 (hw ▸ hh)

private theorem pderiv_zero_coordinate_lift (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (renameToZerothCoordinates2 K h) =
      renameToZerothCoordinates2 K (MvPolynomial.pderiv i h) := by
  unfold renameToZerothCoordinates2
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

private theorem pderiv_one_coordinate_lift (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (renameToZerothCoordinates2 K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [renameToZerothCoordinates2]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [renameToZerothCoordinates2, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

private theorem witt_derivation_lift (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    correctedWittSDerivation p K (renameToZerothCoordinates2 K h) = renameToZerothCoordinates2 K (MvPolynomial.pderiv 1 h) := by
  rw [witt_derivation_apply, pderiv_zero_coordinate_lift, pderiv_one_coordinate_lift, mul_zero, sub_zero]

private theorem witt_derivation_second_coordinate (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (hPderiv2 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1)
      - f ^ (p - 1) * MvPolynomial.pderiv j f) :
    correctedWittSDerivation p K (∑ j, renameToZerothCoordinates2 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
      renameToZerothCoordinates2 K C0) = -(renameToZerothCoordinates2 K f ^ (p - 1) * correctedWittSDerivation p K
          (renameToZerothCoordinates2 K f)) := by
  have hPDerivPowZero (u : CurveWittPolynomial K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [witt_derivation_lift, witt_derivation_apply]
  simp only [map_add, Derivation.leibniz, pderiv_zero_coordinate_lift, pderiv_one_coordinate_lift, hPderiv2,
    map_pow, MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, hPDerivPowZero]
  simp [renameToZerothCoordinates2]
  ring

end Level

section Point
variable {K : Type} [Field K]

theorem derivative_coeff_eq_zero_of_weight_lt {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]}
    (hG : ArithmeticCore.D.WeightedMonicForm a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 :=
  derivative_coeff_eq_zero_of_weight_lt2 hG hi

private theorem eval_homogeneous_binary_chart {φ : ArithmeticCore.D.BinaryPolynomial K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (weight_one_fin_two d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

private theorem eval_weighted_curve_chart {H : (ArithmeticCore.D.BinaryPolynomial K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K}
    (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [eval_homogeneous_binary_chart hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

private theorem eval_comp_binary_dehomogenization (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

theorem eval_dehomogenized_binary (Δ : ArithmeticCore.D.BinaryPolynomial K) (t0 : K) : (dehomogenizeBinaryForm Δ).eval t0
    = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (eval_comp_binary_dehomogenization t0) Δ

private theorem chart_eval_dehomogenize (H : (ArithmeticCore.D.BinaryPolynomial K)[X]) (t0 s0 : K) :
    evalBivariate2 (dehomogenize H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [evalBivariate2, dehomogenize, eval_map, ← coe_evalRingHom, hom_eval₂, eval_comp_binary_dehomogenization,
    coe_evalRingHom, eval_C]

private theorem eval_lift_curve_embedding (ξ : Fin 3 × Fin 2 → K) (H : (ArithmeticCore.D.BinaryPolynomial K)[X]) :
    MvPolynomial.eval ξ (renameToZerothCoordinates2 K (threeVariableEmbedding H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [renameToZerothCoordinates2, MvPolynomial.eval_rename, threeVariableEmbedding, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

private theorem pderiv_one_rename_binary (c : ArithmeticCore.D.BinaryPolynomial K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

private theorem pderiv_one_curve_embedding (H : (ArithmeticCore.D.BinaryPolynomial K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (threeVariableEmbedding H) = threeVariableEmbedding (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [threeVariableEmbedding, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [threeVariableEmbedding, threeVariableEmbedding, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_one_rename_binary, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

theorem lifted_curve_chart_nonvanishing {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N : ℕ}
    {wittPoly2 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : WittCurveData p K a N wittPoly2 C0)
    (hw : (threeVariableEmbedding wittPoly2).IsWeightedHomogeneous (curveWeights a) (a * N))
    (hA : TowerCurveData p a N (dehomogenize (wittPoly2.map (MvPolynomial.map wittReduction))) b
      (dehomogenizeTernaryForm C0)
      (dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map (MvPolynomial.map wittReduction)) (derivative
        (wittPoly2.map (MvPolynomial.map wittReduction))))))
    (hΔ : (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map (MvPolynomial.map wittReduction)) (derivative (wittPoly2.map
      (MvPolynomial.map wittReduction)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    correctedWittSDerivation p K (curveWittCoefficient p K wittPoly2 1) = -(renameToZerothCoordinates2 K
        (threeVariableEmbedding (wittPoly2.map
      (MvPolynomial.map wittReduction))) ^ (p - 1) *
      correctedWittSDerivation p K (renameToZerothCoordinates2 K (threeVariableEmbedding (wittPoly2.map
          (MvPolynomial.map wittReduction))))) ∧
    (correctedWittSDerivation p K (renameToZerothCoordinates2 K (threeVariableEmbedding (wittPoly2.map
      (MvPolynomial.map wittReduction))))).IsWeightedHomogeneous
      (curveWittWeights a p) (a * (N - 1)) ∧
    (renameToZerothCoordinates2 K (threeVariableEmbedding (wittPoly2.map
      (MvPolynomial.map wittReduction)))).IsWeightedHomogeneous (curveWittWeights a p) (a * N) ∧
    (curveWittCoefficient p K wittPoly2 1).IsWeightedHomogeneous (curveWittWeights a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (renameToZerothCoordinates2 K (threeVariableEmbedding (wittPoly2.map
      (MvPolynomial.map wittReduction)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map
        (MvPolynomial.map wittReduction)) (derivative (wittPoly2.map (MvPolynomial.map wittReduction))))
          ≠ 0 →
      evalBivariate2 (dehomogenize (wittPoly2.map (MvPolynomial.map wittReduction))) (ξ (2, 0) / ξ (0, 0)) (ξ
        (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map (MvPolynomial.map wittReduction)) (derivative
        (wittPoly2.map (MvPolynomial.map wittReduction))))).eval (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (correctedWittSDerivation p K (renameToZerothCoordinates2 K (threeVariableEmbedding (wittPoly2.map
        (MvPolynomial.map wittReduction))))) ≠ 0) := by
  set G := wittPoly2.map (MvPolynomial.map wittReduction)
  obtain ⟨_, _, _, hD⟩ := hL.exists_decomp
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.polyData
  have hMapAux := map_curve_embedding (wittReduction (p := p) (K := K)) wittPoly2
  have hf : (MvPolynomial.map wittReduction (threeVariableEmbedding wittPoly2)).IsWeightedHomogeneous
      (fun j => (curveWeights a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (isWeightedHomogeneous_intCast_weights_iff _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have hFirstCoordSum : curveWittCoefficient p K wittPoly2 1 = ∑ j, renameToZerothCoordinates2 K (MvPolynomial.pderiv j
      (MvPolynomial.map wittReduction (threeVariableEmbedding wittPoly2)) ^ p) * MvPolynomial.X (j, 1) +
      renameToZerothCoordinates2 K C0 := hL.witt_eval_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hMapAux, hFirstCoordSum]
    exact witt_derivation_second_coordinate p _ C0 hL.pderiv_eq
  · rw [← hMapAux, witt_derivation_lift, ← isWeightedHomogeneous_intCast_weights_iff]
    convert weighted_homogeneous_lift_int (p := p) (isWeightedHomogeneous_pderiv hf 1) using 1
    simp [curveWeights, Nat.cast_sub hN]
    ring
  · rw [← hMapAux, ← isWeightedHomogeneous_intCast_weights_iff]
    exact weighted_homogeneous_lift_int hf
  · rw [hFirstCoordSum, ← isWeightedHomogeneous_intCast_weights_iff]
    refine (isWeightedHomogeneous_sum _ _ fun j _ => ?_).add
      (weighted_homogeneous_lift_int ((isWeightedHomogeneous_intCast_weights_iff _ _ _).2
        hL.isWeightedHomogeneous_of_exactWeight))
    convert (weighted_homogeneous_lift_int (p := p)
      ((isWeightedHomogeneous_pderiv hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (curveWittWeights a p v : ℤ)) (j, 1))
      using 1
    simp [curveWittWeights]
    ring
  · intro h0 hx hXiAux
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have hCoeffHomogeneous : ∀ i, G.coeff i ≠ 0 → (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have hILeN : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i hILeN, Nat.mul_le_mul_left a hILeN⟩
    have hDerivCoeffHomogeneous : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨is_homogeneous_derivative_coeff hG i,
        not_lt.1 fun h => hi (derivative_coeff_eq_zero_of_weight_lt2 hG h)⟩
    have hat : evalBivariate2 (dehomogenize G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [eval_lift_curve_embedding, hy, eval_weighted_curve_chart hCoeffHomogeneous hx] at h0
      rw [chart_eval_dehomogenize]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [eval_dehomogenized_binary]
      rw [eval_homogeneous_binary_chart hΔ hx] at hXiAux
      exact right_ne_zero_of_mul hXiAux
    refine ⟨hat, hd, ?_⟩
    rw [witt_derivation_lift, pderiv_one_curve_embedding, eval_lift_curve_embedding, hy,
      eval_weighted_curve_chart hDerivCoeffHomogeneous hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← chart_eval_dehomogenize, dehomogenize, ← derivative_map, ← dehomogenize]
    obtain ⟨q, hq⟩ := hA.hGDvdDeltaSub
    have hE := congrArg (fun u : K[X][X] => evalBivariate2 u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [evalBivariate2, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end ArithBounds.Curves2
