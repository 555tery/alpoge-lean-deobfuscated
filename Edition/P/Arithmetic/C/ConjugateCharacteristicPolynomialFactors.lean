/- Reading edition
Diagonalizes multiplication using the matrix of field embeddings to factor its
characteristic polynomial into linear factors indexed by conjugates.
-/

import P.Arithmetic.T.TangentHeightReductionFramework
import P.Arithmetic.C.ConjugateRootFactorization

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial ArithmeticCore.One
open ArithmeticCore.One.RootSeriesFactorizationReduction (monic_poly_monic_and_nat_degree map_monic_poly roots_prod_X_sub_C2 card_fiber_eq_count_map exists_equiv_of_multiset_map_eq
  powerSeriesToDual power_series_to_dual_apply snd_eval_dual_perturbation inr_eq_eps_mul_inl)

namespace RootSeriesFactorizationReduction

theorem coeff_poly_eq_lmul_charpoly {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {d : ℕ} (x₀ : F) (hd : Module.finrank k F = d) :
    monicOfCoeffs (lmulCharpolyCoeffs k d x₀) = (Algebra.lmul k F x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul k F x₀)
  have hn : (Algebra.lmul k F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [monicOfCoeffs, ← Fin.sum_univ_eq_sum_range (fun i => C ((Algebra.lmul k F x₀).charpoly.coeff i) * X ^ i) d]
  rfl

theorem embedding_matrix_mul_left_mul {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L] [Algebra k L]
    {d : ℕ} (σ : Fin d → (F →ₐ[k] L)) (e : Module.Basis (Fin d) k F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ l, σ i (e l) * algebraMap k L (e.repr (x * e j) l) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem embedding_matrix_det_ne_zero {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (e : Module.Basis (Fin d) k F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) = (Algebra.embeddingsMatrixReindex k L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap k L)] at h
  exact Algebra.discr_not_zero_of_basis k e ((algebraMap k L).injective h)

theorem lmul_charpoly_map_eq_prod {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (x : F)
    (hd : Module.finrank k F = d) :
    (Algebra.lmul k F x).charpoly.map (algebraMap k L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) k F := Module.finBasisOfFinrankEq k F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (embedding_matrix_det_ne_zero σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← embedding_matrix_mul_left_mul (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul k F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

end RootSeriesFactorizationReduction

open RootSeriesFactorizationReduction in
theorem root_series_factorization_reduction : RootSeriesFactorizationReduction := by
  intro hBase hExt k F L _ _ _ _ _ _ _ _ _ d x₀ σ u γ hd hRoots
  classical
  set t := lmulCharpolyCoeffs k d x₀ with ht
  set U : k[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := monicOfCoeffs (fun l => PowerSeries.map (algebraMap k L) (γ l)) with hG
  have hMinpolyMap : (monicOfCoeffs t).map (algebraMap k L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, coeff_poly_eq_lmul_charpoly x₀ hd, lmul_charpoly_map_eq_prod σ x₀ hd]
  have hsym : ∀ s ∈ rootInvariants2 d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries k →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap k L)).toRatAlgHom
    have hmem : s ∈ reflectedAuxiliaryList (φ ∘ γ) := List.mem_append_left _ hs
    rw [hBase.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have hCoeffZero : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap k L).injective
      simpa [φ] using h0
    rw [hRoots.2 f hf hCoeffZero, map_zero]
  obtain ⟨a, hASpec, -, hARoots⟩ := hExt L d G (monic_poly_monic_and_nat_degree _).1 (monic_poly_monic_and_nat_degree _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) hASpec
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap k L) (γ l)) = algebraMap k L (t l) :=
      fun l => by rw [← (hRoots.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    rw [hG, map_monic_poly] at h
    simp only [h1] at h
    rw [← hMinpolyMap, map_monic_poly, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← roots_prod_X_sub_C2, hconst, roots_prod_X_sub_C2]
  obtain ⟨e, he⟩ := exists_equiv_of_multiset_map_eq _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [hASpec]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((monicOfCoeffs t).map (algebraMap k F)) with hm
  have hMultCount : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← roots_prod_X_sub_C2, ← hMinpolyMap, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [hMultCount]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [hASpec, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [hARoots j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const, card_fiber_eq_count_map (fun j => PowerSeries.coeff 0 (a j)) y,
      hroots, ← hMultCount]
  have hDerivEval : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have hGNe : G ≠ 0 := (monic_poly_monic_and_nat_degree _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff hGNe).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h1
    have hFactNe : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left hFactNe
  have hGMap : G.map (powerSeriesToDual L) =
      ((monicOfCoeffs t).map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, powerSeriesToDual L (PowerSeries.map (algebraMap k L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap k L (t l)) + DualNumber.eps * TrivSqZeroExt.inl (algebraMap k L (u l)) :=
      fun l => by rw [power_series_to_dual_apply, PowerSeries.coeff_map, PowerSeries.coeff_map, (hRoots.1 l).1, (hRoots.1 l).2,
        inr_eq_eps_mul_inl]
    rw [hG, map_monic_poly, map_monic_poly, map_monic_poly, hU]
    simp only [h1, monicOfCoeffs, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, C_add, C_mul,
      Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (powerSeriesToDual L z).snd) hDerivEval
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, hGMap, power_series_to_dual_apply, he i, map_add, ← smul_eq_C_mul, map_smul,
    smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L), hasseDeriv_map (TrivSqZeroExt.inlHom L L), snd_eval_dual_perturbation,
    hasseDeriv_map, hasseDeriv_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : k[X], aeval (σ i x₀) P = σ i (aeval x₀ P) := fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (monicOfCoeffs t).map (algebraMap k F) ≠ 0 := ((monic_poly_monic_and_nat_degree t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (monicOfCoeffs t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1)) ((monicOfCoeffs t).map (algebraMap k F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (monicOfCoeffs t).map (algebraMap k F)) (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (monicOfCoeffs t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo

end ArithmeticCore.UniformExplicitBoundsForm
