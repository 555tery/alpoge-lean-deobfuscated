/- Reading edition
Constructs matrix factorizations of arithmetic evaluations with one-sided inverses and
characterizes independence of the resulting frame rows by nonvanishing of a boundary
polynomial.
-/

import P.Hyperbolicity.S.SpecializedChartDerivationIndependence
import P.Hyperbolicity.L.LocalLogarithmicDerivationBasis
import P.Hyperbolicity.C.ComplexEvaluationOnLocalizedCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ImportedModel k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}

theorem monomial_ne_zero_iff_generator_ne_zero {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chart2 b)}
    (ψ : localSubring2 Y b q →+* ℂ) {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    (hg : ∀ l, (g l).IsHomogeneous d) (hb : Y₀.chart2 b₀ ≤ Y.chart2 b)
    (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l) :
    localEval2 ψ (∏ i, z i ^ a i) ≠ 0 ↔ ∃ l', localEval2 ψ (chartFunction Y₀ g d b₀ l') ≠ 0 := by
  obtain ⟨hz, -, hg0, hAevalEq, hPullback8⟩ := hloc
  have hMonomialDivMem : (∏ i, z i ^ a i) / chartFunction Y₀ g d b₀ l ∈ Y.localRing2 b q := hAevalEq
  have hDivMonomialMem : ∀ l', chartFunction Y₀ g d b₀ l' / (∏ i, z i ^ a i) ∈ Y.localRing2 b q := hPullback8
  have hmem : ∀ l', chartFunction Y₀ g d b₀ l' ∈ Y.localRing2 b q :=
    fun l' => mem_localRing_of_mem_chart Y b q (chartFunction_mem_chart hg hb l')
  have hπ : (∏ i, z i ^ a i) ∈ Y.localRing2 b q :=
    prod_mem_local_ring _ fun i _ => pow_mem_local_ring (hz i).1 (a i)
  have hPiNeZero : (∏ i, z i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i).2.1
  have hDenNe : chartFunction Y₀ g d b₀ l ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ (Y₀.x_ne b₀))
  constructor
  · intro h
    refine ⟨l, fun h0 => h ?_⟩
    have he : (∏ i, z i ^ a i) = (∏ i, z i ^ a i) / chartFunction Y₀ g d b₀ l * chartFunction Y₀ g d b₀ l :=
      (div_mul_cancel₀ _ hDenNe).symm
    rw [he, local_eval_mul ψ hMonomialDivMem (hmem l), h0, mul_zero]
  · rintro ⟨l', h⟩ h0
    refine h ?_
    have he : chartFunction Y₀ g d b₀ l' = chartFunction Y₀ g d b₀ l' / (∏ i, z i ^ a i) * ∏ i, z i ^ a i :=
      (div_mul_cancel₀ _ hPiNeZero).symm
    rw [he, local_eval_mul ψ (hDivMonomialMem l') hπ, h0, mul_zero]

variable {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem exists_local_eval_matrix_factors [Algebra k ℂ] [CharZero k] (hS : ProductCompatibility Y₀ Y g d n b₀)
    (D : DualLatticeSpanData Y₀ Y g d b₀) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ (A : Matrix (Fin D.R) (Fin (n + 1)) ℂ) (Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ)
      (W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ) (L : Matrix (Fin (n + 1)) (Fin D.R) ℂ)
      (Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ), L * A = 1 ∧ Q * Q' = 1 ∧
      (∀ i l, aeval y (D.σ i l) = y b ^ D.e * (A * W) i l) ∧
      (∀ i c, aeval y (D.θ i c) = y b ^ (D.e + D.kf) * (A * Q) i c) ∧
      (∀ c, aeval y (D.u c) = y b ^ (D.kf + 1) * Q 0 c) ∧
      (∀ l, W 0 l = y l / y b) ∧
      (LinearIndependent ℂ (fun m : Fin (n + 1) => fun l => W m l) ↔
        ∃ L, aeval y (D.B L) ≠ 0) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_chart_eval_hom Y hy hb
  have hKer : RingHom.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.chart2 b) ∈ RingHom.ker φ := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨I, hISpec2, hIdealLe2⟩ := Ideal.exists_le_maximal _ hKer
  let q : PrimeSpectrum (Y.chart2 b) := ⟨I, hISpec2.isPrime⟩
  obtain ⟨ψ, hψ⟩ := exists_localization_eval_extension Y φ q hIdealLe2
  obtain ⟨z, a, l₀, hloc⟩ := hS.nonempty_local_of_prime b q hISpec2
  obtain ⟨Db, v, hDz, hStandard, hWitness, -, ht, hreg⟩ :=
    exists_local_log_basis hS.trdeg hloc
  have ht' : ∀ m, ∃ t : Y.chart2 b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ fieldsOn Y₀ Y g d b₀ b := ht
  have hRegular9 : ∀ w ∈ fieldsOn Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.localRing2 b q := hreg
  have hz : ∀ i, z i ∈ Y.localRing2 b q := fun i => (hloc.1 i).1
  have hunit : ∀ t : Y.chart2 b, t ∉ q.asIdeal → localEval2 ψ t ≠ 0 := by
    intro t hCeilLtSize h
    rw [local_eval_eq_chart_hom ψ hψ] at h
    exact hCeilLtSize (hIdealLe2 (RingHom.mem_ker.mpr h))
  have hPoint4 : ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), F.IsHomogeneous e →
      aeval y F = y b ^ e * localEval2 ψ (aeval Y.x F / Y.x b ^ e) := by
    intro F e hF
    rw [aeval_eq_coord_pow_mul_chart_eval Y hb hφ hF ⟨_, homogeneous_ratio_mem_chart Y b hF⟩ rfl,
      ← local_eval_eq_chart_hom ψ hψ]
  have hDivBound : ∀ l, localEval2 ψ (Y.x l / Y.x b) = y l / y b := by
    intro l
    have h := local_eval_eq_chart_hom ψ hψ ⟨_, coord_ratio_mem_chart2 Y b l⟩
    rw [hφ (X l) _ (by simp)] at h
    simpa using h
  have hP := normalized_nu_repr_mem_local_ring D b hRegular9
  have hQ := normalized_omega_eval_mem_local_ring D b ht'
  have hG := basis_eval_div_mem_local_ring b ht'
  choose denominators2 htBound4 numerators2 hReprEq2 using exists_scaled_nu_coordinate_row D b ht'
  obtain ⟨transfer_monomial_sum_mul_eq, htReal, hR⟩ := exists_common_omega_denominator D b hRegular9
  choose rR hrR using hR
  let A : Matrix (Fin D.R) (Fin (n + 1)) ℂ :=
    Matrix.of fun i m => localEval2 ψ (v.repr (normalizedNu D b i) m)
  let Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ :=
    Matrix.of fun m c => localEval2 ψ (normalizedOmega D b c (v m))
  let W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ :=
    Matrix.of fun m l => localEval2 ψ (twistedApply (v m) (Y.x l) / Y.x b)
  let L : Matrix (Fin (n + 1)) (Fin D.R) ℂ :=
    Matrix.of fun m i => localEval2 ψ (numerators2 m i) / localEval2 ψ (denominators2 m)
  let Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ :=
    Matrix.of fun c m => localEval2 ψ (rR m c) / localEval2 ψ transfer_monomial_sum_mul_eq
  refine ⟨A, Q, W, L, Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m m'
    have h1 := congrArg (localEval2 ψ) (hReprEq2 m m')
    rw [local_eval_sum ψ _ fun i _ =>
      mul_mem_local_ring (mem_localRing_of_mem_chart Y b q (numerators2 m i).2) (hP i m')] at h1
    have h2 : (L * A) m m' = (∑ i, localEval2 ψ ((numerators2 m i : K) * v.repr (normalizedNu D b i) m')) /
        localEval2 ψ (denominators2 m) := by
      simp only [L, A, Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [local_eval_mul ψ (mem_localRing_of_mem_chart Y b q (numerators2 m i).2) (hP i m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ (htBound4 m))
    · rw [local_eval_zero, zero_div]
  · ext m' m
    have h1 := congrArg (localEval2 ψ) (hrR m m')
    rw [local_eval_sum ψ _ fun c _ =>
      mul_mem_local_ring (mem_localRing_of_mem_chart Y b q (rR m c).2) (hQ c m')] at h1
    have h2 : (Q * Q') m' m = (∑ c, localEval2 ψ ((rR m c : K) * normalizedOmega D b c (v m'))) /
        localEval2 ψ transfer_monomial_sum_mul_eq := by
      simp only [Q, Q', Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [local_eval_mul ψ (mem_localRing_of_mem_chart Y b q (rR m c).2) (hQ c m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ htReal)
    · rw [local_eval_zero, zero_div]
  · intro i l
    rw [hPoint4 _ _ (D.hSigmaHom i l), sigma_div_pow_eq_basis_sum D b i l (v := v),
      local_eval_sum ψ _ fun m _ => mul_mem_local_ring (hP i m) (hG m l)]
    simp only [A, W, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => local_eval_mul ψ (hP i m) (hG m l)
  · intro i c
    rw [hPoint4 _ _ (D.hThetaHom i c), theta_div_pow_eq_basis_sum D b i c (v := v),
      local_eval_sum ψ _ fun m _ => mul_mem_local_ring (hP i m) (hQ c m)]
    simp only [A, Q, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => local_eval_mul ψ (hP i m) (hQ c m)
  · intro c
    rw [hPoint4 _ _ (D.hUHom c), u_div_pow_eq_normalized_omega_zero D b hWitness c]
    rfl
  · intro l
    simp only [W, Matrix.of_apply]
    rw [basis_zero_eval_div_eq_coord_ratio b hWitness l, hDivBound]
  · have hζ : ∀ j, baseOrOne z a j ∈ Y.localRing2 b q := by
      intro j
      unfold baseOrOne
      split_ifs
      · exact hz j
      · exact one_mem_local_ring
    have hAction4 : (fun m : Fin (n + 1) => fun l => W m l) = fun m =>
        (Fin.cons 1 (fun j => localEval2 ψ (baseOrOne z a j)) : Fin (n + 1) → ℂ) m •
          (Fin.cons (fun l => y l / y b) (fun j l => localEval2 ψ (Db j (Y.x l / Y.x b))) :
            Fin (n + 1) → Fin (Y.M + 1) → ℂ) m := by
      funext m l
      induction m using Fin.cases with
      | zero =>
        simp only [W, Matrix.of_apply, Fin.cons_zero, one_smul]
        rw [basis_zero_eval_div_eq_coord_ratio b hWitness l, hDivBound]
      | succ j =>
        simp only [W, Matrix.of_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        rw [basis_succ_eval_div_eq_smul_deriv b hWitness j l, local_eval_mul ψ (hζ j)
          (hStandard j _ (mem_localRing_of_mem_chart Y b q (coord_ratio_mem_chart2 Y b l)))]
    have hIndepAux8 : LinearIndependent ℂ (Fin.cons (fun l => y l / y b)
        (fun j l => localEval2 ψ (Db j (Y.x l / Y.x b))) : Fin (n + 1) → Fin (Y.M + 1) → ℂ) :=
      linear_independent_cons_of_coord b (div_self hb)
        (fun j => by rw [div_self (Y.x_ne b), Derivation.map_one_eq_zero, local_eval_zero])
        (specialized_ratio_derivs_independent ψ hunit hDz hStandard hz)
    rw [hAction4, linear_independent_smul_iff hIndepAux8, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    have hmono := weights_ne_zero_iff_monomial_ne_zero ψ (a := a) hz
    simp only [ne_eq] at hmono
    rw [hmono]
    have hBounded3 := monomial_ne_zero_iff_generator_ne_zero ψ hS.homogeneous (hS.hChartLe2 b) hloc
    simp only [ne_eq] at hBounded3
    rw [hBounded3]
    have hB : ∀ L, aeval y (D.B L) =
        y b ^ D.eB * localEval2 ψ (aeval Y.x (D.B L) / Y.x b ^ D.eB) := fun L => hPoint4 _ _ (D.hBHom L)
    have hFun : (fun L => (Y.x b ^ D.eB)⁻¹ • D.β L) =
        fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB := by
      funext L
      rw [D.hBEval, smul_eq_mul, div_eq_inv_mul]
    have hSpan : chartFunctionSpan Y₀ Y g d (b₀ b) b = Submodule.span (Y.chart2 b)
        (Set.range fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB) := by
      rw [D.hSpanBeta b, hFun]
    constructor
    · rintro ⟨l', hl'⟩
      by_contra hcon
      push Not at hcon
      apply hl'
      have hmem : chartFunction Y₀ g d (b₀ b) l' ∈ chartFunctionSpan Y₀ Y g d (b₀ b) b :=
        Submodule.subset_span ⟨l', rfl⟩
      rw [hSpan] at hmem
      refine local_eval_zero_of_mem_span ψ (fun L => homogeneous_ratio_mem_chart Y b (D.hBHom L))
        (fun L => ?_) hmem
      have := hcon L
      rw [hB L] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hb)
    · rintro ⟨L, hL⟩
      by_contra hcon
      push Not at hcon
      apply hL
      have hmem : aeval Y.x (D.B L) / Y.x b ^ D.eB ∈ chartFunctionSpan Y₀ Y g d (b₀ b) b := by
        rw [hSpan]
        exact Submodule.subset_span ⟨L, rfl⟩
      rw [hB L, local_eval_zero_of_mem_span ψ
        (fun l' => chartFunction_mem_chart hS.homogeneous (hS.hChartLe2 b) l') hcon hmem, mul_zero]

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
