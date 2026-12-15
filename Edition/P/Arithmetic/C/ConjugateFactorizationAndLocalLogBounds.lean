/- Reading edition
Factors multiplication characteristic polynomials over embeddings, computes first
coefficients of polynomial substitutions, and extends absolute values to derive a
conditional local bound for the logarithmic factor.
-/

import P.Arithmetic.C.CharpolyTangentHeightDescent
import P.Arithmetic.N.NonarchimedeanRootExponents
import P.Arithmetic.E.ExponentPropagationAtPlaces
import P.Arithmetic.U.UnitStepAndPowerSeriesRootEstimates
import P.Arithmetic.C.CriticalShiftAndRescaling
import P.Arithmetic.C.CompanionCharpolyAndEmbeddings
import P.Arithmetic.C.CoefficientBoundsAndValuationExtension

namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial ArithmeticCore.One ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

private theorem congruence_of_auxiliary_bounds (hU : NonzeroRootHasNonzeroConstantCoeff) (hT : TranslatedRootLogDerivIdentity) (hN : RootRescalingAtNearestCriticalPoint)
    (hP : HasseCenterOfInvariantsAndCharpoly)
    (hC : coprimeNatAbsValueOne) (h₂ : rootNormRationalExponent) (h₃ : weightedLogDerivCongruence) (hS : ValuationExponentPropagation) :
        rootLogDerivExponentReduction := by
  intro hBase hSp hB L _ _ _ w d n q N ρ g x hn hg hHomogMonic hx hx0 hsym hq hqAux hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp hBase hU) h₂ h₃
  have base : rootExponentConclusion w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, rootExponentConclusion w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg hHomogMonic (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem congruence2 : rootLogDerivExponentReduction :=
  congruence_of_auxiliary_bounds constant_coeff_ne_zero_of_nonzero_root taylor_log_ratio_identity rescaled_nearest_root shift_assembly natCast_eq_one_of_coprime root_exponent_q_integral
      tangent_ratio_congruence valuation_exponent_propagation

end ArithmeticCore.UniformExplicitBoundsForm

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial ArithmeticCore.One
open ArithmeticCore.One.ConjugateRootFactorization (monic_poly_monic_and_nat_degree map_monic_poly roots_prod_X_sub_C2 card_fiber_eq_count_map
  exists_equiv_of_multiset_map_eq powerSeriesToDual power_series_to_dual_apply snd_eval_dual_perturbation inr_eq_eps_mul_inl)

namespace ConjugateRootFactorization

theorem coeff_poly_eq_lmul_charpoly {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    {d : ℕ} (x₀ : F) (hd : Module.finrank k F = d) :
    monicOfCoeffs (lmulCharpolyCoeffs k d x₀) = (Algebra.lmul k F x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul k F x₀)
  have hn : (Algebra.lmul k F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [monicOfCoeffs, ← Fin.sum_univ_eq_sum_range
      (fun i => C ((Algebra.lmul k F x₀).charpoly.coeff i) * X ^ i) d]
  rfl

theorem embedding_matrix_mul_left_mul {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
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

theorem embedding_matrix_det_ne_zero {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L))
    (e : Module.Basis (Fin d) k F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex k L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap k L)] at h
  exact Algebra.discr_not_zero_of_basis k e ((algebraMap k L).injective h)

theorem lmul_charpoly_map_eq_prod {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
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
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]

end ConjugateRootFactorization

open ConjugateRootFactorization in
theorem conjugate_root_factorization : ConjugateRootFactorization := by
  intro hBase2 hExt k F L _ _ _ _ _ _ _ _ _ d x₀ σ u γ hd hRoots
  classical
  set t := lmulCharpolyCoeffs k d x₀ with ht
  set U : k[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := monicOfCoeffs (fun l => PowerSeries.map (algebraMap k L) (γ l)) with hG
  have hMinpolyMap : (monicOfCoeffs t).map (algebraMap k L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, coeff_poly_eq_lmul_charpoly x₀ hd, lmul_charpoly_map_eq_prod σ x₀ hd]
  have hsym : ∀ s ∈ recursiveCoeffs d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries k →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap k L)).toRatAlgHom
    have hmem : s ∈ reflectedAuxiliaryList (φ ∘ γ) := List.mem_append_left _ hs
    rw [hBase2.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have hCoeffZero : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap k L).injective
      simpa [φ] using h0
    rw [hRoots.2 f hf hCoeffZero, map_zero]
  obtain ⟨a, hASpec, -, hARoots⟩ := hExt L d G (monic_poly_monic_and_nat_degree _).1 (monic_poly_monic_and_nat_degree _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) hASpec
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap k L) (γ l)) =
        algebraMap k L (t l) :=
      fun l => by rw [← (hRoots.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
                    PowerSeries.coeff_map]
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
    rw [Finset.prod_congr rfl h, Finset.prod_const,
        card_fiber_eq_count_map (fun j => PowerSeries.coeff 0 (a j)) y,
      hroots, ← hMultCount]
  have hDerivEval : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have hGNe : G ≠ 0 := (monic_poly_monic_and_nat_degree _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff hGNe).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul,
        nsmul_eq_mul] at h1
    have hFactNe : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left hFactNe
  have hGMap : G.map (powerSeriesToDual L) =
      ((monicOfCoeffs t).map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, powerSeriesToDual L (PowerSeries.map (algebraMap k L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap k L (t l)) + DualNumber.eps * TrivSqZeroExt.inl
            (algebraMap k L (u l)) :=
      fun l => by rw [power_series_to_dual_apply, PowerSeries.coeff_map, PowerSeries.coeff_map, (hRoots.1 l).1,
                    (hRoots.1 l).2,
        inr_eq_eps_mul_inl]
    rw [hG, map_monic_poly, map_monic_poly, map_monic_poly, hU]
    simp only [h1, monicOfCoeffs, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X,
        map_C, C_add, C_mul,
      Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (powerSeriesToDual L z).snd) hDerivEval
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, hGMap, power_series_to_dual_apply, he i, map_add, ← smul_eq_C_mul,
      map_smul,
    smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L),
        hasseDeriv_map (TrivSqZeroExt.inlHom L L), snd_eval_dual_perturbation,
    hasseDeriv_map, hasseDeriv_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : k[X], aeval (σ i x₀) P = σ i (aeval x₀ P) :=
      fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (monicOfCoeffs t).map (algebraMap k F) ≠ 0 := ((monic_poly_monic_and_nat_degree t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (monicOfCoeffs t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1))
        ((monicOfCoeffs t).map (algebraMap k F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (monicOfCoeffs t).map (algebraMap k F))
        (t := x₀)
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

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial NumberField ArithmeticCore.One

namespace LocalLogFactorBound

theorem constantCoeff_aeval3 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem coeff_one_aeval_eq_sum_pderiv {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_aeval3]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite,
        mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem exists_symbol_poly_with_coeff_data (hS : ReflectedAuxiliaryListProperties) {k L : Type} [Field k] [NumberField k] [Field L]
    [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : IsRootInvariantTangentLift2 t u γ) {s : PowerSeries L}
    (hs : s ∈ reflectedAuxiliaryList (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s =
          algebraMap k L (MvPolynomial.aeval t f) ∧
        logDerivativeAtZero s = algebraMap k L (directionalLogDeriv2 t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have hCoeffZero2 : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval3, hc]
  have hLinearCoeffEval : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [coeff_one_aeval_eq_sum_pderiv, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom
      (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) :=
          fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, hCoeffZero2, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (hCoeffZero2.trans h0), map_zero]
  · rw [hm, hCoeffZero2]
  · rw [logDerivativeAtZero, hm, hm, hCoeffZero2, hLinearCoeffEval, directionalLogDeriv2, map_div₀]

theorem prod_linear_monic_degree_roots {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem prod_linear_comp_one_sub {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem exists_abs_extension_alg_closed (hE : ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound.NonarchimedeanExtensionToAlgClosed) {F : Type} [Field F]
    [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ,
        fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp

theorem bounds2 (hS : ReflectedAuxiliaryListProperties) (hA : RootSeriesFactorization2) (hR : RootValuationLogDerivativeTransfer) (hT : NonarchimedeanRootLogDerivativeBound)
    (hC : rootLogDerivRationalExponent) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
        [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (hAlong : IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (hExtend6 : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (hLogBound28 : ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) u f)) ≤ 1) :
    w (residueRatio x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (residueRatio x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (residueRatio x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => hExtend6 _
  let iotaAlg : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, hEta2⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd hAlong
  set i₀ := Fintype.equivFinOfCardEq hcard iotaAlg
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, iotaAlg]
  have hEtaConstCoeff : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(hEta2 i₀).1, hσ]
  have hCoeffOne : PowerSeries.coeff 1 (η i₀) = ι (residueRatio x₀ u) := by rw [(hEta2 i₀).2, hσ]
  have hsym : ∀ s ∈ reflectedAuxiliaryList (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (logDerivativeAtZero s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := exists_symbol_poly_with_coeff_data hS hAlong hs
    exact ⟨h0, by rw [hj, hk]; exact hLogBound28 f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := prod_linear_monic_degree_roots η
  obtain ⟨hm₂, hn₂, he₂⟩ := prod_linear_monic_degree_roots fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← prod_linear_comp_one_sub, ← hη] at hm₂ hn₂ he₂
  have hSymLeft := fun s hs => hsym s (List.mem_append_left _ hs)
  have hSymRight := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using hEtaConstCoeff
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (residueRatio x₀ u) := by
    simp [hCoeffOne, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← hEtaConstCoeff, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm
      (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (logDerivativeAtZero (η i₀)) = w (residueRatio x₀ u) / w x₀ := by
    rw [logDerivativeAtZero, hEtaConstCoeff, hCoeffOne, map_div₀, hExtend6, hExtend6]
  have hj₂ : w' (logDerivativeAtZero (1 - η i₀)) = w (residueRatio x₀ u) / w (1 - x₀) := by
    rw [logDerivativeAtZero, hy0, hy1, map_div₀, AbsoluteValue.map_neg, hExtend6, hExtend6]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, hExtend6]
  refine ⟨?_, fun q hq hqAux hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hSymLeft).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy hSymRight).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have hwqLt : w' (q : L) < 1 := by rw [← map_natCast ι, hExtend6]; exact hwq
  have hNonarch : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have hValFactorial : w' (d.factorial : L) = 1 :=
    natCast_eq_one_of_coprime L w' q d.factorial hq hNonarch hwqLt fun h =>
        absurd (hq.dvd_factorial.1 h) (not_le.2 hqAux)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hNonarch hValFactorial hSymLeft
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hNonarch hValFactorial hSymRight
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong hBound => ?_⟩
  have hRhoLe : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ recursiveCoeffs d (monicOfCoeffs fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧
          w' (logDerivativeAtZero s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := exists_symbol_poly_with_coeff_data hS hAlong (List.mem_append_left _ hs)
    have hWitness : MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 :=
        fun hWitness => hs0 (h0 (by rw [hc0, hWitness, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf hWitness
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁
      (he₁ i₀) hx hSymLeft hq hqAux
    hNonarch hwqLt hN hRhoLe hc
  rw [hEtaConstCoeff, hExtend6, hBound] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have hLogNe : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' hLogNe
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, hBound, div_one] at he1
  exact he1

end LocalLogFactorBound

theorem local_log_factor_bound : LocalLogFactorBound := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 hAlong hw 𝒮 hLogBound28
  obtain ⟨L, _, _, _, ι, w', hExtend6, hna⟩ :=
    LocalLogFactorBound.exists_abs_extension_alg_closed ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound.extend_nonarchimedean_absolute_value w hw
  exact LocalLogFactorBound.bounds2 hS hA hR hT hC w x₀ u γ hd hx0 hx1 hAlong ι w' hExtend6 hna hLogBound28

end ArithmeticCore.UniformExplicitBoundsForm

end
