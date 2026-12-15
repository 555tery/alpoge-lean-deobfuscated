/- Reading edition
Expresses spanning through nonvanishing minors of a matrix of logarithmic derivative
numerators and bounds the corresponding polynomials to transfer spanning under
specialization.
-/

module
public import P.Arithmetic.E.ExceptionalPolynomialTransferStatements
public import P.Arithmetic.S.SpanningDirectionsFromDualDerivations
public import P.Arithmetic.R.RelativeHeightModelConstruction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open MvPolynomial StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta.PolynomialBoundProperties
open Fintype (card)
open scoped Matrix

namespace SpanningSpecialization

theorem det_mul_eq_sum_prod_det_submatrix2 {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

def coeffPartialDeriv2 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)

omit [Fintype γ] in
theorem coeff_coeff_partial_deriv (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (coeffPartialDeriv2 k f).coeff n = pderiv k (f.coeff n) := by
  simp only [coeffPartialDeriv2, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

theorem univariate_coefficient_bound_mono {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : UnivariateCoefficientBound g f) : UnivariateCoefficientBound g' f :=
  ⟨hf.1.trans hg, fun k => polynomial_bound_mono hg (hf.2 k)⟩

omit [Fintype γ] in
theorem univariate_bound_coeff_partial_deriv {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : UnivariateCoefficientBound g f)
    (k : γ ⊕ Fin s) : UnivariateCoefficientBound (2 * g) (coeffPartialDeriv2 k f) := by
  refine ⟨?_, fun n => by rw [coeff_coeff_partial_deriv]; exact bounded_pderiv (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [coeff_coeff_partial_deriv, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem bounded_sub {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add2 hP (bounded_neg2 hQ)

def logDerivPartialNumerator (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (coeffPartialDeriv2 k (𝒮.A l) * 𝒮.B - coeffPartialDeriv2 k 𝒮.B * 𝒮.A l) -
    coeffPartialDeriv2 k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)

def logDerivDenominator {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  evalCoeffPoly c t ϑ (𝒮.A l) * evalCoeffPoly c t ϑ 𝒮.B * evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem log_deriv_denominator_ne_zero_of_regular {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular2 c t ϑ)
    (l : σ ⊕ Fin r) : logDerivDenominator 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, hNonzero32⟩ := hreg
  have h := div_ne_zero_iff.1 (hNonzero32 l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_eq_sum_div_denominator {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular2 c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ w l = (∑ k, w k * evalCoeffPoly c t ϑ (logDerivPartialNumerator 𝒮 k l)) / logDerivDenominator 𝒮 c t ϑ l := by
  obtain ⟨-, hW, hNonzero32⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hNonzero32 l)
  rw [DerivationSpanning.log_deriv_direction_eq_sum_partials, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [DerivationSpanning.implicitPartialDeriv, logDerivPartialNumerator, logDerivDenominator, evalCoeffPoly, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    coeffPartialDeriv2] at hA hB hW ⊢
  field_simp
  ring

def logDerivNumeratorMatrix {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * evalCoeffPoly c t ϑ (logDerivPartialNumerator 𝒮 (.inl k) (.inl i)))
    fun j => evalCoeffPoly c t ϑ (logDerivPartialNumerator 𝒮 (.inr j) (.inl i))

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_eq_mul_vec_div_denominator {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.Regular2 c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.logDeriv4 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (logDerivNumeratorMatrix 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / logDerivDenominator 𝒮 c t ϑ (.inl i) := by
  rw [log_deriv_eq_sum_div_denominator 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, logDerivNumeratorMatrix, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem spanning_iff_exists_nonzero_minor {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular2 c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.TangentDirectionsSpan c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((logDerivNumeratorMatrix 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := log_deriv_denominator_ne_zero_of_regular 𝒮 hreg
  constructor
  · intro hSurj
    choose y y' hy using fun i' => hSurj (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have hDiag : logDerivNumeratorMatrix 𝒮 c t ϑ z * R = Matrix.diagonal fun i => logDerivDenominator 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [log_deriv_eq_mul_vec_div_denominator 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (logDerivNumeratorMatrix 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have hDetNe : (logDerivNumeratorMatrix 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [hDiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    apply hDetNe
    rw [← Matrix.det_transpose, Matrix.transpose_mul, det_mul_eq_sum_prod_det_submatrix2]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, imported_bound_spec J, mul_zero]
  · rintro ⟨J, hIndexJ⟩ v
    set P := (logDerivNumeratorMatrix 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * logDerivDenominator 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : logDerivNumeratorMatrix 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * logDerivDenominator 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hIndexJ), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [log_deriv_eq_mul_vec_div_denominator 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]

def int_matrix_ext_of_mod_mul_vec (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (logDerivPartialNumerator 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (logDerivPartialNumerator 𝒮 (.inr j) (.inl i)))

def logDerivMinorPolynomial {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => int_matrix_ext_of_mod_mul_vec 𝒮 n i (J j)).det

theorem eval_minor_poly_eq_det {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    evalCoeffPoly (Sum.elim c fun p => z p.1 p.2) t ϑ (logDerivMinorPolynomial 𝒮 J) = ((logDerivNumeratorMatrix 𝒮 c t ϑ z).submatrix id J).det := by
  rw [logDerivMinorPolynomial, RelativeHeightBounds.DegreeBounds8.aeval_option_eq2, AlgHom.map_det]
  congr 1
  ext i j
  have hCompEq : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [int_matrix_ext_of_mod_mul_vec, logDerivNumeratorMatrix, aeval_rename, hCompEq, RelativeHeightBounds.DegreeBounds8.eval_at_root_eq_aeval]

theorem univariate_coefficient_bound_map_rename {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : UnivariateCoefficientBound g f) : UnivariateCoefficientBound g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact bounded_rename25 (hf.2 k) e⟩

omit [Fintype σ] [DecidableEq σ] in
theorem bounded_log_deriv_partial_numerator {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.Size2 ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : Bounded2 (12 * g + 5) ((optionEquivLeft ℤ _).symm (logDerivPartialNumerator 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have hCoeffTransfer : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), UnivariateCoefficientBound (2 * g) f →
      Bounded2 (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    polynomial_bound_mono (by omega) (RelativeHeightBounds.DegreeBounds8.aeval_of_bounded hf)
  have hDerivW := hCoeffTransfer _ (RelativeHeightBounds.DegreeBounds8.univariate_coefficient_bound_derivative5 hW)
  have hDerivA := hCoeffTransfer _ (RelativeHeightBounds.DegreeBounds8.univariate_coefficient_bound_derivative5 (hA l))
  have hDerivB := hCoeffTransfer _ (RelativeHeightBounds.DegreeBounds8.univariate_coefficient_bound_derivative5 hB)
  have hCoeffW := hCoeffTransfer _ (univariate_bound_coeff_partial_deriv hW k)
  have hCoeffA := hCoeffTransfer _ (univariate_bound_coeff_partial_deriv (hA l) k)
  have hCoeffB := hCoeffTransfer _ (univariate_bound_coeff_partial_deriv hB k)
  have hA' := hCoeffTransfer _ (univariate_coefficient_bound_mono (by omega) (hA l))
  have hB' := hCoeffTransfer _ (univariate_coefficient_bound_mono (by omega) hB)
  rw [logDerivPartialNumerator]
  simp only [map_sub, map_mul]
  exact polynomial_bound_mono (by omega) (bounded_sub (bounded_mul44 hDerivW (bounded_sub (bounded_mul44 hCoeffA hB') (bounded_mul44 hCoeffB hA')))
    (bounded_mul44 hCoeffW (bounded_sub (bounded_mul44 hDerivA hB') (bounded_mul44 hDerivB hA'))))

theorem univariate_bound_minor_poly {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.Size2 ρ g)
    (J : σ → Fin n ⊕ Fin s) : UnivariateCoefficientBound (card σ * (13 * g + 6 + card σ)) (logDerivMinorPolynomial 𝒮 J) := by
  refine univariate_bound_option_equiv_left (bounded_det _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine polynomial_bound_mono ?_ (bounded_sum14 Finset.univ _ fun k _ =>
      bounded_mul44 (bounded_X _) (bounded_rename25 (bounded_log_deriv_partial_numerator 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact polynomial_bound_mono (by omega) (bounded_rename25 (bounded_log_deriv_partial_numerator 𝒮 hsize _ _) _)

def specialize4 {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))

omit [Fintype γ] in
theorem eval_params_comp_specialise {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (evaluationHom2 c t).comp (specialize4 z) = evaluationHom2 (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [specialize4, evaluationHom2]) fun i => ?_
  rcases i with (k | p) | j <;> simp [specialize4, evaluationHom2]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _

omit [Fintype γ] in
theorem eval_coeff_poly_rename_extra_params {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalCoeffPoly (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = evalCoeffPoly c t Θ W := by
  unfold evalCoeffPoly
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [evaluationHom2]) fun i => ?_
  rcases i with k | j <;> simp [evaluationHom2]

omit [Fintype γ] in
theorem minimal_at_root_add_int_params {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (hBelowFind : Derivations2.IsMinimalForEvaluation c t Θ W) :
    Derivations2.IsMinimalForEvaluation (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf hEvalZero48 k
  have hcomp := eval_params_comp_specialise z c t
  have h1 := hBelowFind (f.map (specialize4 z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [evalCoeffPoly, Polynomial.eval₂_map, hcomp]; exact hEvalZero48) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1

theorem generic_ne_zero_of_specialized_ne_zero {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (hEvalZero48 : evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ W = 0)
    (hBelowFind : Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {hRatePos : E}
    (hMonic10 : evalCoeffPoly (algebraMap ℚ E ∘ c) t₀ hRatePos W = 0) (hf₀ : evalCoeffPoly (algebraMap ℚ E ∘ c) t₀ hRatePos f ≠ 0) :
    evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have hModDiv := Polynomial.modByMonic_add_div f W
  have hR : evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ (f %ₘ W) = 0 := by
    have h1 := congrArg (evalCoeffPoly (algebraMap ℚ K ∘ c) T Θ) hModDiv
    simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 hEvalZero48 hf ⊢
    rw [hEvalZero48, hf, zero_mul, add_zero] at h1
    exact h1
  have hSpecialize : VanishesOnIdeal (Derivations2.differenceChartEquations c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have hCoeffZero28 : ∀ k, evaluationHom2 (algebraMap ℚ E ∘ c) t₀ ((f %ₘ W).coeff k) = 0 := fun k =>
    RelativeHeightBounds.DegreeBounds8.algebraic_independence_lift c T hT _ t₀ hSpecialize
      (hBelowFind _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : evalCoeffPoly (algebraMap ℚ E ∘ c) t₀ hRatePos (f %ₘ W) = 0 := by
    unfold evalCoeffPoly
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [hCoeffZero28 k, zero_mul]
  apply hf₀
  have h2 := congrArg (evalCoeffPoly (algebraMap ℚ E ∘ c) t₀ hRatePos) hModDiv
  simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 hMonic10 hRE ⊢
  rw [← h2, hRE, hMonic10, zero_mul, add_zero]

theorem minor_degree_bound_le_base_growth {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ baseGrowth a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have hPowLe : (a + g + 2) ^ 9 ≤ baseGrowth a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ baseGrowth a g := hsplit ▸ hPowLe

theorem iterate_growth_le_tower {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have hGInflate : ∀ b, b ≤ G b := fun b => by
    have := RelativeHeightBounds.DegreeBounds8.thousand_mul_succ_sq_le_growth2 hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((hGInflate g).trans (hGInflate (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm

end SpanningSpecialization

open SpanningSpecialization in
theorem spanning_of_nonvanishing_transfer : SpanningSpecializationAssembly := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT hEvalZero48 hBelowFind E _ _ z t₀ hRatePos h hz
    hRegular10 hSpanEq7
  set combinedCoeffs : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hLe
  have hMapComp : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ combinedCoeffs =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [hLe, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hIndexJ⟩ := (spanning_iff_exists_nonzero_minor 𝒮 hRegular10 _).1 hSpanEq7
  have hE : evalCoeffPoly (algebraMap ℚ E ∘ combinedCoeffs) t₀ hRatePos (logDerivMinorPolynomial 𝒮 J) ≠ 0 := by
    rw [hMapComp E]
    exact (eval_minor_poly_eq_det 𝒮 _ (fun b k => (z b k : E)) t₀ hRatePos J).trans_ne hIndexJ
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hEvalZeroK : evalCoeffPoly (algebraMap ℚ K ∘ combinedCoeffs) T Θ W' = 0 := by
    rw [hMapComp K, eval_coeff_poly_rename_extra_params]
    exact hEvalZero48
  have hSpecK : Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ combinedCoeffs) T Θ W' := by
    rw [hMapComp K]
    exact minimal_at_root_add_int_params z 𝒮.monic hBelowFind
  have hEvalZeroE : evalCoeffPoly (algebraMap ℚ E ∘ combinedCoeffs) t₀ hRatePos W' = 0 := by
    rw [hMapComp E, eval_coeff_poly_rename_extra_params]
    exact hRegular10.1
  have hK := generic_ne_zero_of_specialized_ne_zero combinedCoeffs (logDerivMinorPolynomial 𝒮 J) (𝒮.monic.map _) hT hEvalZeroK hSpecK hEvalZeroE hE
  have hCardBound := minor_degree_bound_le_base_growth (g := g) (show card σ ≤ a by omega)
  have hGg := hG.2 g
  have hγ := hsize.1
  have hCardLe : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have hWBound2 : UnivariateCoefficientBound (G g) W' := univariate_coefficient_bound_mono (by nlinarith) (univariate_coefficient_bound_map_rename _ hsize.2.1)
  have hfb : UnivariateCoefficientBound (G g) (logDerivMinorPolynomial 𝒮 J) := univariate_coefficient_bound_mono (by omega) (univariate_bound_minor_poly 𝒮 hsize J)
  have hOneLe : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (combinedCoeffs k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have hEvalZero : evalCoeffPoly combinedCoeffs t ϑ W' = 0 := by
    rw [hLe, eval_coeff_poly_rename_extra_params]
    exact hreg.1
  rcases hnorm _ s (G g) W' (logDerivMinorPolynomial 𝒮 J) combinedCoeffs (H + |h|) K T Θ t ϑ hCardLe (𝒮.monic.map _) hWBound2 hfb hOneLe hc' hT hEvalZeroK
    hSpecK hK hEvalZero with hrel | hNonzero
  · left
    obtain ⟨P, hP, hHomogMonic, hCoeffZero28, hEval⟩ := hrel
    have hGrowth3 := iterate_growth_le_tower hG g
    refine ⟨P, hP, hHomogMonic.trans hGrowth3, fun α => (hCoeffZero28 α).trans ?_, hEval⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hGrowth3) (by linarith)
  · right
    exact (spanning_iff_exists_nonzero_minor 𝒮 hreg _).2 ⟨J, (eval_minor_poly_eq_det 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne hNonzero⟩

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
