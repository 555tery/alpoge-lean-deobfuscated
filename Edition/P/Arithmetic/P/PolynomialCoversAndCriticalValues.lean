/- Reading edition
Computes pole divisors and extension degrees under polynomial substitution and uses
critical values to identify places of good reduction with simple local parameters.
-/

module
public import P.Arithmetic.I.IteratedCriticalValuePolynomials
public import P.Arithmetic.D.DerivativeResultantGoodReduction
public import P.Arithmetic.U.UniformizersAtSmoothPlanePoints

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]
variable {x y : L} {G : k[X][Y]} {π : k[X]}

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem valuation_aeval_le_max_pow (P : Place2 k L) (x : L) (q : k[X]) {m : ℕ} (hm : q.natDegree ≤ m) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ m := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have hi' : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hm
  refine mul_le_of_le_one_of_le ((P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.order_algebraMap])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi')

private theorem valuation_aeval_le_one_and_ev_eq (P : Place2 k L) (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 ∧ P.ev (aeval x q) = q.eval (P.ev x) := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · rw [aeval_C, eval_C]
    exact ⟨(P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.order_algebraMap]), P.ev_eq_of_residue (by simp)⟩
  · rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.ev_add hp.1 hq.1, hp.2, hq.2]⟩
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.ev_mul h.1 hx, h.2]⟩

private theorem valuation_eq_one_of_ev_ne_zero (P : Place2 k L) {f : L} (hf : P.1 f ≤ 1) (h : P.ev f ≠ 0) :
    P.1 f = 1 :=
  le_antisymm hf (not_lt.1 fun c => h ((P.ev_eq_zero_iff_lt_one hf).2 c))

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem coeff_le_degree_of_nonneg2 {D : Divisor3 k L} (h : 0 ≤ D) (P : Place2 k L) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

theorem pole_divisor_aeval (x : L) (hπ : 0 < π.natDegree) :
    (principalDivisorOfFunction k (aeval x π))⁻ = (π.natDegree : ℤ) • (principalDivisorOfFunction k x)⁻ := by
  ext P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
    Finsupp.smul_apply, smul_eq_mul, principal_divisor_apply]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have h1 := (P.order_nonneg_iff_valuation_le_one2 _).2
      ((valuation_aeval_le_max_pow P x π le_rfl).trans (by rw [max_eq_left h, one_pow]))
    have h2 := (P.order_nonneg_iff_valuation_le_one2 x).2 h
    rw [max_eq_right (neg_nonpos.2 h1), max_eq_right (neg_nonpos.2 h2), mul_zero]
  · have hc : π.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)
    have hlead : P.1 (aeval x π) = P.1 x ^ π.natDegree := by
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow π]
      rw [map_add, map_mul, aeval_C, map_pow, aeval_X, Valuation.map_add_eq_of_lt_right, map_mul,
        P.2.2 _ hc, one_mul, map_pow]
      rw [map_mul, P.2.2 _ hc, one_mul, map_pow]
      refine (valuation_aeval_le_max_pow P x _ (eraseLead_natDegree_le π)).trans_lt ?_
      rw [max_eq_right h.le]
      exact pow_lt_pow_right₀ h (by omega)
    have ho : P.ord2 (aeval x π) = π.natDegree * P.ord2 x := by
      rw [← P.order_zpow2, zpow_natCast]
      simp only [Place2.ord2, hlead, map_pow]
    have hneg : P.ord2 x < 0 := not_le.1 fun c => (not_le.2 h) ((P.order_nonneg_iff_valuation_le_one2 x).1 c)
    have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
    rw [ho, max_eq_left (by nlinarith), max_eq_left (by omega)]
    ring

theorem transcendental_aeval_and_finrank (hx : Transcendental k x) (hπ : 0 < π.natDegree) :
    Transcendental k (aeval x π) ∧ finrank k⟮aeval x π⟯ L = π.natDegree * finrank k⟮x⟯ L := by
  have ht : Transcendental k (aeval x π) := hx.aeval π hπ.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)))
  refine ⟨ht, ?_⟩
  have := congrArg Finsupp.degree (pole_divisor_aeval x hπ)
  rw [degree_pole_divisor_eq_finrank ht, map_zsmul, degree_pole_divisor_eq_finrank hx, smul_eq_mul] at this
  exact_mod_cast this

theorem order_sub_const_le_finrank {t : L} (ht : Transcendental k t) (P : Place2 k L) (a : k) :
    P.ord2 (t - algebraMap k L a) ≤ finrank k⟮t⟯ L := by
  have hs : Transcendental k (t - algebraMap k L a) := by
    rw [transcendental_iff_not_constant] at ht ⊢
    rintro ⟨c, hc⟩
    exact ht ⟨c + a, by rw [map_add, hc, sub_add_cancel]⟩
  have e : k⟮t - algebraMap k L a⟯ = k⟮t⟯ := by
    rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
  rw [← e, ← degree_zero_divisor_eq_finrank hs]
  refine le_trans ?_ (coeff_le_degree_of_nonneg2 (posPart_nonneg _) P)
  rw [posPart_def, Finsupp.sup_apply, principal_divisor_apply]
  exact le_max_left _ _

theorem IsPlaneModel.good_at_away_from_critical_values (h : IsPlaneModel x y G) {ι : Type} {a : ι → k}
    (hspec : ∀ b : k, (derivativeResultant2 G.natDegree G).eval b = 0 ∨ (derivative π).eval b = 0 →
      ∃ i, π.eval b = a i)
    {P : Place2 k L} (hx : P.1 x ≤ 1) (ha : ∀ i, P.ev (aeval x π) ≠ a i) :
    IsRegularChartAt x y G P ∧ P.1 (aeval x (derivative π)) = 1 ∧
      P.ord2 (aeval x π - algebraMap k L (P.ev (aeval x π))) = 1 := by
  set b := P.ev x
  have hRealization : P.ev (aeval x π) = π.eval b := (valuation_aeval_le_one_and_ev_eq P hx π).2
  have homogeneous_eq_span_variable_pow : (derivativeResultant2 G.natDegree G).eval b ≠ 0 ∧ (derivative π).eval b ≠ 0 := by
    by_contra c
    rw [not_and_or, not_not, not_not] at c
    obtain ⟨i, hi⟩ := hspec b c
    exact ha i (hRealization.trans hi)
  have one : ∀ q : k[X], q.eval b ≠ 0 → P.1 (aeval x q) = 1 := fun q hq =>
    valuation_eq_one_of_ev_ne_zero P (valuation_aeval_le_one_and_ev_eq P hx q).1 (by rw [(valuation_aeval_le_one_and_ev_eq P hx q).2]; exact hq)
  have hGood := h.good_reduction_of_resultant_unit hx (one _ homogeneous_eq_span_variable_pow.1)
  refine ⟨hGood, one _ homogeneous_eq_span_variable_pow.2, ?_⟩
  set u := (π - C (π.eval b)) /ₘ (X - C b)
  have hu : (X - C b) * u = π - C (π.eval b) := mul_divByMonic_eq_iff_isRoot.2 (by simp)
  have hUpperBound7 : u.eval b = (derivative π).eval b := by
    simpa [derivative_mul] using congrArg (fun q => (derivative q).eval b) hu
  have hfac : aeval x π - algebraMap k L (π.eval b) = (x - algebraMap k L b) * aeval x u := by
    simpa using (congrArg (aeval x) hu).symm
  have hu1 : P.1 (aeval x u) = 1 := one u (by rw [hUpperBound7]; exact homogeneous_eq_span_variable_pow.2)
  have hx1 : P.ord2 (x - algebraMap k L b) = 1 :=
    hGood.ord_sub_ev_eq_one h.monic h.aeval_eq_zero h.heightBound22
  have hx0 : x - algebraMap k L b ≠ 0 := fun e => by simp [e, Place2.ord2] at hx1
  have hu0 : aeval x u ≠ 0 := fun e => by simp [e] at hu1
  rw [hRealization, hfac, P.order_mul3 hx0 hu0, hx1, Place2.ord2, hu1]
  simp

omit [IsAlgClosed k] in
theorem IsPlaneModel.iterated_critical_cover_properties {F : Type} [Field F] [CharZero F] [Algebra F k] {n : ℕ}
    {G₀ : F[X][Y]} (h : IsPlaneModel x y (G₀.map (mapRingHom (algebraMap F k))))
    (hn : G₀.natDegree = n) (hd : TotalDegreeLE n G₀) {B : F[X]}
    (hB : B = padMonic (2 * n ^ 2) (derivativeResultant2 n G₀)) :
    derivativeResultant2 n G₀ ≠ 0 ∧ B.Monic ∧ B.natDegree = 2 * n ^ 2 ∧ (iteratedCriticalPolynomial (2 * n ^ 2) B).Monic ∧
      (iteratedCriticalPolynomial (2 * n ^ 2) B).natDegree = (2 * n ^ 2).factorial ∧
      ∀ b : k, (derivativeResultant2 n (G₀.map (mapRingHom (algebraMap F k)))).eval b = 0 ∨
          (derivative ((iteratedCriticalPolynomial (2 * n ^ 2) B).map (algebraMap F k))).eval b = 0 →
        ∃ i, ((iteratedCriticalPolynomial (2 * n ^ 2) B).map (algebraMap F k)).eval b =
          algebraMap F k (iteratedCriticalValues (2 * n ^ 2) B i) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : FiniteDimensional k⟮x⟯ L := finite_dimensional_over_parameter h.transcendental
  have hGStep : (G₀.map (mapRingHom (algebraMap F k))).natDegree = n := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective), hn]
  have hsep : IsSeparatingElement k x := separating_of_finrank_ne_zero h.transcendental h.heightBound22
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have hN : derivativeResultant2 n G₀ ≠ 0 := by
    have h0 := h.derivative_resultant_ne_zero2 hsep
    rw [hGStep, derivative_resultant_map] at h0
    exact fun e => h0 (by rw [e, Polynomial.map_zero])
  have hdeg : (derivativeResultant2 n G₀).natDegree ≤ 2 * n ^ 2 := derivative_resultant_nat_degree_le fun j =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => by_contra fun c => by have := hd i j c; omega
  obtain ⟨hBLe, hBAux, hdvd⟩ := pad_monic_spec hN hdeg
  rw [← hB] at hBLe hBAux hdvd
  obtain ⟨hPm, hNatDegEq⟩ := iteratedCriticalPolynomial_monic_natDegree hBLe hBAux
  refine ⟨hN, hBLe, hBAux, hPm, hNatDegEq, fun b hb => ?_⟩
  have hBDeg : (B.map (algebraMap F k)).natDegree = 2 * n ^ 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap F k).injective, hBAux]
  obtain ⟨i, hi⟩ := exists_iteratedCriticalValue_eq (hBLe.map _) hBDeg b (by
    rcases hb with hb | hb
    · rw [derivative_resultant_map] at hb
      exact Or.inl (eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdvd) hb)
    · rw [iteratedCriticalPolynomial_map hBLe hBAux]
      exact Or.inr hb)
  exact ⟨i, by rw [← iteratedCriticalPolynomial_map hBLe hBAux, hi, iteratedCriticalValues_map hBLe hBAux]⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
