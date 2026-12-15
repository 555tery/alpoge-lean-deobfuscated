/- Reading edition
Combines a trace integrality criterion and vanishing at level j to bound the size of an
independent family of sections at level j + i.
-/

import P.Hyperbolicity.W.WeightedTupleMinimalPolynomialBounds
import P.Hyperbolicity.T.TaylorCoefficientDivisibility

open ArithmeticCore.Hyperbolic2 ArithmeticCore.V.SchemeSetting2 MvPolynomial

namespace ArithmeticCore.Hyperbolic2.TraceSectionBounds

variable {k K F : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {m : ℕ} {ξ : Fin (m + 1) → K}
  [Algebra (MvPolynomial (Fin (m + 1)) k) K] [Field F] [Algebra (MvPolynomial (Fin (m + 1)) k) F]
  [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F] [Algebra F K]
  [IsScalarTower (MvPolynomial (Fin (m + 1)) k) F K] [FiniteDimensional F K]

omit [CharZero k] [Algebra k K] [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F]
  [FiniteDimensional F K] in
theorem trace_algebraMap_mul (q : MvPolynomial (Fin (m + 1)) k) (w : K) :
    Algebra.trace F K (algebraMap (MvPolynomial (Fin (m + 1)) k) K q * w) =
      algebraMap (MvPolynomial (Fin (m + 1)) k) F q * Algebra.trace F K w := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + 1)) k) F K, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul]

theorem section_count_bound_of_trace_dual (terminalInput2 : DominationIffBoundedMonicRelation) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p)
    {ι : Type} [Fintype ι] (bv : ι → K) (Δ : MvPolynomial (Fin (m + 1)) k) (hΔ : Δ ≠ 0)
    (hTraceIntegral : ∀ z : K, (∀ a, Algebra.trace F K (z * bv a) ∈
      (algebraMap (MvPolynomial (Fin (m + 1)) k) F).range) →
        IsIntegral (MvPolynomial (Fin (m + 1)) k)
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * z))
    {C0 : ℕ} (hBound95 : ∀ a, Dominated k ξ C0 (bv a)) (Y : ImportedModel k K) (h : MvPolynomial (Fin (m + 1)) k)
    (hHNe3 : h ≠ 0) (hhx : ∀ b, IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b))
    {E j i r : ℕ} (s : Fin r → K) (h0 : ∀ t, CoordinateDomination k Y.x ξ E j t → t = 0)
    (hIndep83 : LinearIndependent k s) (hs : ∀ a, CoordinateDomination k Y.x ξ E (j + i) (s a)) :
    r ≤ Fintype.card ι * (i * (j + i + C0 + 1) ^ m) := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hinj := algebra_map_injective_of_independent hξ hφ
  have hInj := IsFractionRing.injective (MvPolynomial (Fin (m + 1)) k) F
  obtain ⟨a, ha⟩ := exists_X_zero_sub_C_not_dvd (mul_ne_zero hΔ hHNe3)
  have hPrime : Prime (X 0 - C a : MvPolynomial (Fin (m + 1)) k) := prime_X_zero_sub_C a
  have hlg : ¬ (X 0 - C a) ∣ Δ * h ^ E := by
    intro hd
    rcases hPrime.dvd_or_dvd hd with h1 | h1
    · exact ha (dvd_mul_of_dvd_left h1 _)
    · exact ha (dvd_mul_of_dvd_right (hPrime.dvd_of_dvd_pow h1) _)
  have hExistsPoly : ∀ w, Dominated k ξ (j + i) w → ∀ e, ∃ p : MvPolynomial (Fin (m + 1)) k,
      p.totalDegree ≤ j + i + C0 ∧ Algebra.trace F K (w * bv e) =
        algebraMap (MvPolynomial (Fin (m + 1)) k) F p :=
    fun w hw e => exists_trace_poly_of_tuple_bound terminalInput2 hξ hφ (hw.mul (hBound95 e))
  choose p hpdeg hp using fun α => hExistsPoly (s α) (CoordinateDomination.dominated Y (hs α))
  let v : Fin r → (ι × (Fin i × (Fin m → Fin (j + i + C0 + 1))) → k) :=
    fun α hAlpha => truncatedTaylorCoeffMap a i (j + i + C0) (p α hAlpha.1) hAlpha.2
  by_contra hr
  rw [not_le] at hr
  have hnot : ¬ LinearIndependent k v := by
    intro hLinIndep
    have := hLinIndep.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fun] at this
    omega
  obtain ⟨c, hc, α0, hα0⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hzs : CoordinateDomination k Y.x ξ E (j + i) (∑ α, algebraMap k K (c α) * s α) :=
    CoordinateDomination.linear_combination3 c s hs
  have hSumNe : ∑ α, algebraMap k K (c α) * s α ≠ 0 := by
    intro hz
    have := Fintype.linearIndependent_iff.1 hIndep83 c (by simpa [Algebra.smul_def] using hz)
    exact hα0 (this α0)
  choose witness17 hEvalCond hpz using hExistsPoly _ (CoordinateDomination.dominated Y hzs)
  have hAlgMapC : ∀ c : k, algebraMap k K c = algebraMap (MvPolynomial (Fin (m + 1)) k) K (C c) :=
    fun c => by rw [hφ, aeval_C]
  have hLinearExpansion : ∀ e, witness17 e = ∑ α, C (c α) * p α e := by
    intro e
    apply hInj
    rw [← hpz e, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [RingHom.map_mul (algebraMap _ F), ← hp α e, hAlgMapC, mul_assoc, trace_algebraMap_mul]
  have hEvalZero : ∀ e, truncatedTaylorCoeffMap a i (j + i + C0) (witness17 e) = 0 := by
    intro e
    funext t
    have := congrFun hc (e, t)
    rw [hLinearExpansion e, map_sum]
    simpa [v, C_mul', map_smul] using this
  have hdvd : ∀ e, (X 0 - C a) ^ i ∣ witness17 e := fun e => pow_dvd_of_bounded_coeff_array_zero (hEvalCond e) (hEvalZero e)
  choose q hq using hdvd
  have hAlgMapNe : algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hPrime.ne_zero
  set z := ∑ α, algebraMap k K (c α) * s α with hzDef2
  set u := (algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i)⁻¹ * z with huDef
  have hzu : z = algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i * u := by
    rw [huDef, mul_inv_cancel_left₀ (pow_ne_zero _ hAlgMapNe)]
  have hIntegral : IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) := by
    apply hTraceIntegral
    intro e
    refine ⟨q e, ?_⟩
    have h1 := hpz e
    rw [hq e, RingHom.map_mul (algebraMap _ F), hzu, mul_assoc, ← map_pow (algebraMap _ K),
      trace_algebraMap_mul] at h1
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ hInj).2 (pow_ne_zero _ hPrime.ne_zero)) h1).symm
  have hus : CoordinateDomination k Y.x ξ E j u := by
    intro b
    change Dominated k ξ j _
    refine tuple_bound_of_linear_prime_pow_mul (F := F) terminalInput2 hξ hφ hPrime (total_degree_X_zero_sub_C a) hlg (i := i) ?_ ?_
    · have := hzs b
      rw [hzu, mul_assoc] at this
      exact this
    · have : algebraMap (MvPolynomial (Fin (m + 1)) k) K (Δ * h ^ E) * (u * Y.x b ^ E) =
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) *
            (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b) ^ E := by
        rw [map_mul, map_pow]
        ring
      rw [this]
      exact hIntegral.mul ((hhx b).pow E)
  apply hSumNe
  rw [hzu, h0 u hus, mul_zero]

end ArithmeticCore.Hyperbolic2.TraceSectionBounds
