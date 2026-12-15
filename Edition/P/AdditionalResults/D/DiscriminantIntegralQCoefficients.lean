/- Reading edition
Proves integrality of the discriminant’s q-expansion coefficients using stabilization of
finite product coefficients and locally uniform convergence on the open unit disk.
-/

module
public import P.AdditionalResults.B.BoundedPoleQExpansionPredicates

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic Polynomial Filter Topology
open scoped MatrixGroups

private noncomputable def discriminantPartialProduct (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  X * ∏ i ∈ Finset.range N, (1 - X ^ (i + 1)) ^ 24

private lemma map_discriminant_partial_product (N : ℕ) :
    (discriminantPartialProduct ℤ N).map (Int.castRingHom ℂ) = discriminantPartialProduct ℂ N := by
  simp [discriminantPartialProduct, Polynomial.map_prod]

private lemma pow_X_dvd_mul_sub_one {R : Type*} [CommRing R] {m : ℕ} {a b : R[X]}
    (ha : X ^ m ∣ a - 1) (hb : X ^ m ∣ b - 1) : X ^ m ∣ a * b - 1 := by
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right hb a) ha

private lemma partial_product_coeff_stable {R : Type*} [CommRing R] {n N : ℕ} (h : n ≤ N) :
    (discriminantPartialProduct R N).coeff n = (discriminantPartialProduct R n).coeff n := by
  have hfac : ∀ i ∈ Finset.Ico n N, X ^ (n + 1) ∣ (1 - X ^ (i + 1) : R[X]) ^ 24 - 1 := by
    intro i hi
    have h1 : X ^ (n + 1) ∣ (1 - X ^ (i + 1) : R[X]) - 1 := by
      rw [sub_sub_cancel_left, dvd_neg]
      exact pow_dvd_pow X (by simp at hi; omega)
    have hTwentyFour := sub_dvd_pow_sub_pow (1 - X ^ (i + 1) : R[X]) 1 24
    rw [one_pow] at hTwentyFour
    exact h1.trans hTwentyFour
  have htail : X ^ (n + 1) ∣ (∏ i ∈ Finset.Ico n N, (1 - X ^ (i + 1) : R[X]) ^ 24) - 1 :=
    Finset.prod_induction _ (fun p ↦ X ^ (n + 1) ∣ p - 1)
      (fun _ _ ha hb ↦ pow_X_dvd_mul_sub_one ha hb) (by simp) hfac
  have hsplit : discriminantPartialProduct R N = discriminantPartialProduct R n +
      discriminantPartialProduct R n * ((∏ i ∈ Finset.Ico n N, (1 - X ^ (i + 1) : R[X]) ^ 24) - 1) := by
    simp only [discriminantPartialProduct, ← Finset.prod_range_mul_prod_Ico _ h]
    ring
  rw [hsplit, coeff_add, add_eq_left]
  obtain ⟨p, hp⟩ := dvd_mul_of_dvd_right htail (discriminantPartialProduct R n)
  simp [hp, coeff_X_pow_mul']

private lemma iteratedDeriv_polynomial_eval (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x ↦ p.eval x) = fun x ↦ (derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext x
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply', Polynomial.deriv]

private lemma iteratedDeriv_eval_zero_eq_coeff (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x ↦ p.eval x) 0 = k.factorial * p.coeff k := by
  rw [iteratedDeriv_polynomial_eval]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

private lemma partial_products_tendsto_locally :
    TendstoLocallyUniformlyOn (fun N q ↦ (discriminantPartialProduct ℂ N).eval q)
      (fun q ↦ q * ∏' i, (1 - q ^ (i + 1)) ^ 24) atTop (Metric.ball 0 1) := by
  have hProdBound : TendstoLocallyUniformlyOn (fun N q ↦ ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)))
      (fun q ↦ ∏' i, (1 - q ^ (i + 1))) atTop (Metric.ball (0 : ℂ) 1) :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
      |>.tendstoLocallyUniformlyOn_finsetRange
  have hcont := differentiableOn_tprod_one_sub_pow.continuousOn
  have hPowBound8 : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun N q ↦ (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ k)
      (fun q ↦ (∏' i, (1 - q ^ (i + 1))) ^ k) atTop (Metric.ball (0 : ℂ) 1) := by
    intro k
    induction k with
    | zero =>
      exact fun _ hu _ _ ↦ ⟨_, self_mem_nhdsWithin,
        .of_forall fun _ _ _ ↦ by simpa using refl_mem_uniformity hu⟩
    | succ k ih =>
      simp only [pow_succ]
      exact ih.fun_mul₀ hProdBound (hcont.pow k) hcont
  have auxiliaryBlockCompatibility : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) ↦ q) (fun q ↦ q) atTop
      (Metric.ball (0 : ℂ) 1) :=
    fun _ hu _ _ ↦ ⟨_, self_mem_nhdsWithin, .of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩
  refine ((auxiliaryBlockCompatibility.fun_mul₀ (hPowBound8 24) continuousOn_id (hcont.pow 24)).congr fun N q _ ↦ ?_).congr_right
    fun q hq ↦ ?_
  · simp [discriminantPartialProduct, eval_prod, Finset.prod_pow]
  · simp only
    rw [(multipliable_one_sub_pow (by simpa using hq)).tprod_pow]

theorem discriminant_q_coeff_integral (n : ℕ) :
    ∃ z : ℤ, (qExpansion 1 ModularForm.discriminant).coeff n = z := by
  refine ⟨(discriminantPartialProduct ℤ n).coeff n, ?_⟩
  have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hderiv : ∀ k N, DifferentiableOn ℂ
      (iteratedDeriv k fun q ↦ (discriminantPartialProduct ℂ N).eval q) (Metric.ball 0 1) := by
    intro k N
    rw [iteratedDeriv_polynomial_eval]
    exact Polynomial.differentiableOn _
  have hlim : ∀ k, TendstoLocallyUniformlyOn
      (fun N ↦ iteratedDeriv k fun q ↦ (discriminantPartialProduct ℂ N).eval q)
      (iteratedDeriv k fun q ↦ q * ∏' i, (1 - q ^ (i + 1)) ^ 24) atTop (Metric.ball 0 1) := by
    intro k
    induction k with
    | zero => simpa using partial_products_tendsto_locally
    | succ k ih =>
      simpa only [iteratedDeriv_succ, Function.comp_def] using
        ih.deriv (.of_forall (hderiv k)) Metric.isOpen_ball
  have hconst : Tendsto (fun N ↦ iteratedDeriv n (fun q ↦ (discriminantPartialProduct ℂ N).eval q) 0)
      atTop (𝓝 (n.factorial * (discriminantPartialProduct ℂ n).coeff n)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun N hN ↦ ?_⟩)
    dsimp only
    rw [iteratedDeriv_eval_zero_eq_coeff, partial_product_coeff_stable hN]
  have heq : iteratedDeriv n (cuspFunction 1 ModularForm.discriminant) 0 =
      n.factorial * (discriminantPartialProduct ℂ n).coeff n := by
    rw [(discriminant_cuspFunction_eqOn.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds hmem)).iteratedDeriv_eq n]
    exact tendsto_nhds_unique ((hlim n).tendsto_at hmem) hconst
  rw [qExpansion_coeff, heq, ← map_discriminant_partial_product, coeff_map, eq_intCast]
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

end ModularForm
