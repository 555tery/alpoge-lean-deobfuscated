/- Reading edition
Bounds the height of determinants of bounded algebraic matrices and uses this to find
small valuation solutions of linear systems, combining bounds into a matrix lifting
statement for valuations.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.V.ValuationIntegralSolutionsOfPolynomialSystems

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K.TriBits
open Matrix MvPolynomial AlgebraicHeight

variable {N : ℕ} {a ι : Type} [Fintype ι] {V : ValuationSubring ℂ}
theorem flagWeightsSatisfy_det [DecidableEq ι] (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {M : Matrix ι ι ℂ} (h : ∀ i j, flagWeightsSatisfy N (M i j)) : flagWeightsSatisfy (scale2^[12] N) M.det := by
  rw [det_apply', Function.iterate_add_apply scale2 4 8]
  refine bounded_sum4 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (c.trans (Nat.le_add_right N 2))).trans ((Nat.factorial_le_pow _).trans (iterated_scale_mono (by norm_num : 1 ≤ 8) N))
  · have := t.trans (ground_le_iterated_scale 4 N)
    rw [Function.iterate_add_apply scale2 4 4]
    exact bounded_mul6 (of_int_cast_abs_le (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; omega) (by omega)) (bounded_prod3 c fun i _ => h _ i) this
theorem small (algebraic_height_properties : algebraicHeightProperties) (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {T : Matrix a ι ℂ} (h : ∀ i j, flagWeightsSatisfy N (T i j))
    (hV : ∀ z, flagWeightsSatisfy (scale2^[20] N) z → z ∈ V) (v : ι → ℂ) (l : ∀ i, V.valuation ((T *ᵥ v) i) < 1) :
    ∃ w, T *ᵥ w = T *ᵥ v ∧ ∀ j, V.valuation (w j) < 1 := by
  obtain ⟨κ, _, _, f, k, e⟩ := exists_row_submatrix_pseudoinverse T
  have s : ∀ i j, flagWeightsSatisfy N ((T.submatrix f id)ᴴ i j) := fun i j => (algebraic_height_properties N _ (h (f j) i)).2.2.2.1 starRingAut
  have g : ∀ i j, flagWeightsSatisfy (scale2^[8] N) ((T.submatrix f id * (T.submatrix f id)ᴴ) i j) := fun i j => by
    rw [Function.iterate_add_apply scale2 4 4]
    exact bounded_sum4 (c.trans (ground_le_iterated_scale 4 N)) fun x _ => bounded_mul6 (h (f i) x) (s x j) t
  refine ⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) e), ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine valuation_mulVec_lt_one (fun i j => hV _ (alg_bound_mono (s i j) (ground_le_iterated_scale 20 N))) (valuation_mulVec_lt_one (fun i j => ?_) fun i => l (f i))
  generalize T.submatrix f id * (T.submatrix f id)ᴴ = G at g
  have t' := t.trans (ground_le_iterated_scale 8 N)
  have d := fun {M : Matrix κ κ ℂ} => flagWeightsSatisfy_det t' (k.trans (c.trans (ground_le_iterated_scale 8 N))) (M := M)
  rw [Function.iterate_add_apply scale2 12 8] at hV
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine mul_mem (hV _ (bounded_inv (d g))) (hV _ (d fun x y => ?_))
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using of_int_cast_abs_le (K := ℂ) (c := 1) (by rw [abs_one]; omega) (one_le_two.trans t'), bounded_zero3 (one_le_two.trans t'), g x y]
theorem flat (he : polynomialMatrixDegreeBounds) (algebraic_height_properties : algebraicHeightProperties) : valuationIntegralMatrixLifting := fun σ μ ν _ _ R M g c c' h p pp l V hV2 => by
  have g' : 65536 ≤ R := g
  have d1 : R + 1 < A 1 (R + 1) := lt_ack_right 6 _
  have d2 : scale2^[20] (scale2 (A 1 (R + 1))) ≤ A 3 R := (iterate_le_A_one_of_large (k := 21) (R := A 1 (R + 1)) (le_trans (by omega) d1.le)).trans
    (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R)))
  have hV : ∀ z, flagWeightsSatisfy (scale2^[20] (scale2 (A 1 (R + 1)))) z → z ∈ V := fun z a => (algebraic_height_properties _ z a).2.2.2.2.2.1 p pp (d2.trans_lt l) V hV2
  replace he := fun N d => (he (IsLocalRing.ResidueField V) (Option σ) μ ν (R + 1) N (g'.trans R.le_succ)
    (by rw [Fintype.card_option]; omega) (by omega) d).1
  generalize A 1 (R + 1) = D at d1 hV he
  have r : R ≤ scale2 D := le_trans (by omega) (ground_le_iterated_scale 1 D)
  refine integral_solution_via_homogenization (P := flagWeightsSatisfy R) (bounded_zero3 (by omega)) h fun N hN => lift (fun i j => ⟨(hN i j).1, fun m =>
    hV _ (alg_bound_mono ((hN i j).2 m) (r.trans (ground_le_iterated_scale 20 _)))⟩) (fun N d => he N fun i j => (d i j).trans R.le_succ) fun v v1 v2 => ?_
  obtain ⟨s, s1, s2⟩ := box (K := ℂ) (Option σ) D
  obtain ⟨v, rfl⟩ := exists_supportPoly_eq fun j => s2 _ (v1 j)
  obtain ⟨w, hWidthBound, hTwoMulDist⟩ := small algebraic_height_properties (T := coeffMatrix5 N s) (by omega) (by
    rw [Fintype.card_prod, Fintype.card_coe, scale2, pow_succ' _ (D + 1)]
    rw [Fintype.card_option] at s1
    exact Nat.mul_le_mul (by omega) (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
    (fun i j => alg_bound_mono (by
      classical
      rw [coeffMatrix5, of_apply, coeff_mul_monomial', mul_one]
      split_ifs
      exacts [(hN _ _).2 _, bounded_zero3 (by omega)]) r) hV v fun i => coeffMatrix_mulVec_apply v i ▸ v2 _ _
  exact ⟨_, coeffMatrix_mulVec_eq_iff.1 hWidthBound, (coeffwise_supportPoly_iff (P := (V.valuation · < 1)) (by simp)).2 hTwoMulDist⟩

end PureShimuraBounds2.K.TriBits
