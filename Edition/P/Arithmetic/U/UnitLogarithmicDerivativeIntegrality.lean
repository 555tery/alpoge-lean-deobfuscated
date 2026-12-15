/- Reading edition
Proves an algebraic identity expressing P²·(Du/u) through derivatives of unit multiples.
Deduces that Du/u lies in a valuation ring when suitable unit multiples of powers lie in
an integral model.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.D.DifferentialIntegralityUnderAdjunction
public import P.Vojta.L.LogJacobianChangeOfDerivations

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.EffectiveHeights

namespace UnitLogDerivative

variable {K : Type} [Field K] [CharZero K]

theorem mem_of_isIntegral3 (O : ValuationSubring K) (R : Subalgebra ℚ K) (hIndepAux : ∀ r ∈ R, r ∈ O) {x : K}
    (hx : IsIntegral R x) : x ∈ O := by
  let φ : R →+* O := (algebraMap R K).codRestrict O fun r => hIndepAux r r.2
  have h : IsIntegral O x := by
    simpa using hx.map_of_comp_eq φ (RingHom.id K) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2

theorem isIntegral_of_le3 {R S : Subalgebra ℚ K} (hRS : R ≤ S) {x : K} (hx : IsIntegral R x) : IsIntegral S x := by
  simpa using hx.map_of_comp_eq (Subalgebra.inclusion hRS) (RingHom.id K) (by ext; rfl)

theorem isIntegral_of_mem4 {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

theorem logDeriv_unit_identity (F : Derivation ℚ K K) {u s s' P : K} (hu : u ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hP : P ≠ 0) : P ^ 2 * (F u / u) = F (s * (P * u)) * (s' * (P * u⁻¹)) * s⁻¹ * s'⁻¹ -
      P ^ 2 * (F s * s⁻¹) - P * F P := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem logDeriv_mem_of_unit (hAll7 : IntegralLogDerivCriterion fun _ _ _ _ => True) (O : ValuationSubring K) (R : Subalgebra ℚ K)
    (hRData : R.FG) (hIndepAux : ∀ r ∈ R, r ∈ O) (F : Derivation ℚ K K) (hF : ∀ r ∈ R, IsIntegral R (F r)) {h u s s' : K}
    (N : ℕ) (hh : h ≠ 0) (hMemR5 : h ∈ R) (hCard : IsIntegral R (F h / h)) (hs : O.valuation s = 1)
    (hs' : O.valuation s' = 1) (hsAux2 : s ∈ R) (hsInv : s' ∈ R) (ha : s * (h ^ N * u) ∈ R)
    (ha' : s' * (h ^ N * u⁻¹) ∈ R) : F u / u ∈ O := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have hsNonzero : s' ≠ 0 := fun h0 => by simp [h0] at hs'
  have hP : h ^ N ≠ 0 := pow_ne_zero _ hh
  set R' : Subalgebra ℚ K := R ⊔ Algebra.adjoin ℚ {s⁻¹, s'⁻¹} with hR'
  have hRadiusAux : R ≤ R' := le_sup_left
  have hinv : s⁻¹ ∈ R' ∧ s'⁻¹ ∈ R' :=
    ⟨le_sup_right (a := R) (Algebra.subset_adjoin (by simp)),
      le_sup_right (a := R) (Algebra.subset_adjoin (by simp))⟩
  let valSubalg : Subalgebra ℚ K :=
    { O.toSubring with algebraMap_mem' := fun q => hIndepAux _ (R.algebraMap_mem q) }
  have hRO : ∀ r ∈ R', r ∈ O := by
    intro r hr
    have hle : R' ≤ valSubalg := by
      refine sup_le (fun x hx => hIndepAux x hx) (Algebra.adjoin_le ?_)
      intro x hx
      rcases hx with rfl | rfl
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs])
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs'])
    exact hle hr
  have hRFG2 : R'.FG := by
    refine hRData.sup ?_
    simpa using Subalgebra.fg_adjoin_finset (R := ℚ) ({s⁻¹, s'⁻¹} : Finset K)
  have hIntegral4 : ∀ r ∈ R', IsIntegral R' (F r) := by
    have hS : ∀ x ∈ (R : Set K) ∪ {s⁻¹, s'⁻¹}, IsIntegral R' x ∧ IsIntegral R' (F x) := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨isIntegral_of_mem4 (hRadiusAux hx), isIntegral_of_le3 hRadiusAux (hF x hx)⟩
      · have key : ∀ t ∈ R, t⁻¹ ∈ R' → t ≠ 0 → IsIntegral R' (F t⁻¹) := by
          intro t ht hti hPos12
          have e : F t⁻¹ = -(F t * (t⁻¹ * t⁻¹)) := by
            rw [Derivation.leibniz_inv, smul_eq_mul]
            ring
          rw [e]
          exact ((isIntegral_of_le3 hRadiusAux (hF t ht)).mul
            ((isIntegral_of_mem4 hti).mul (isIntegral_of_mem4 hti))).neg
        rcases hx with rfl | rfl
        · exact ⟨isIntegral_of_mem4 hinv.1, key _ hsAux2 hinv.1 hs0⟩
        · exact ⟨isIntegral_of_mem4 hinv.2, key _ hsInv hinv.2 hsNonzero⟩
    intro r hr
    have hr' : r ∈ Algebra.adjoin ℚ ((R : Set K) ∪ {s⁻¹, s'⁻¹}) := by
      rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (integral_and_deriv_of_mem_adjoin R' F _ hS r hr').2
  have halg : IsAlgebraic R' u := by
    have hc : s * h ^ N ∈ R' := hRadiusAux (R.mul_mem hsAux2 (R.pow_mem hMemR5 N))
    have hc0 : s * h ^ N ≠ 0 := mul_ne_zero hs0 hP
    refine ⟨Polynomial.C (⟨s * h ^ N, hc⟩ : R') * Polynomial.X - Polynomial.C ⟨s * (h ^ N * u), hRadiusAux ha⟩,
      ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at this
      apply hc0
      simpa using congrArg Subtype.val this
    · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, mul_assoc]
  have hUpperEstimate : IsIntegral R' (h ^ (2 * N) * (F u / u)) := by
    rw [pow_mul', logDeriv_unit_identity F hu hs0 hsNonzero hP]
    have hPR : h ^ N ∈ R := R.pow_mem hMemR5 N
    refine IsIntegral.sub (IsIntegral.sub ?_ ?_) ?_
    · exact (((isIntegral_of_le3 hRadiusAux (hF _ ha)).mul (isIntegral_of_mem4 (hRadiusAux ha'))).mul
        (isIntegral_of_mem4 hinv.1)).mul (isIntegral_of_mem4 hinv.2)
    · exact (isIntegral_of_mem4 (hRadiusAux (R.pow_mem hPR 2))).mul
        ((isIntegral_of_le3 hRadiusAux (hF _ hsAux2)).mul (isIntegral_of_mem4 hinv.1))
    · exact (isIntegral_of_mem4 (hRadiusAux hPR)).mul (isIntegral_of_le3 hRadiusAux (hF _ hPR))
  have := hAll7 K R' F h u (2 * N) trivial hRFG2 hIntegral4 (hRadiusAux hMemR5) hh (isIntegral_of_le3 hRadiusAux hCard) halg hUpperEstimate
  exact mem_of_isIntegral3 O R' hRO this

end UnitLogDerivative

open ArithmeticCore.EffectiveDerivationBounds.UnitLogDerivative in
theorem unit_logDeriv_step : UnitLogDerivStep := by
  classical
  intro dual ext hAll7 G hAuxInput2 E _ O g A h u s s' N D hRatMem2 hy hcard hA hh hs hs' hadj hD
  obtain ⟨ι, hfin, ξ, R, hξ, hXiSize, hRData, hIndepAux, hMemR2, hEigenMemR⟩ := hAuxInput2 E O g hRatMem2 hy hcard
  have := Fintype.ofFinite ι
  obtain ⟨DomainSizeBound, -, hDStep⟩ := dual E.K ⊥ ι ξ ((LogJacobianBounds.ChangeOfDerivations.isTranscendenceBasis_bot_iff_rat ξ).2 hξ)
  have hXiNeZero : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ E.K E.K := fun j => ξ j • DomainSizeBound j
  have hFEval2 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * DomainSizeBound j (ξ k) = _
    rw [hDStep]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  have hEigen5 : ∀ j k, ∃ c : ℚ, F j (ξ k) = c • ξ k := fun j k =>
    ⟨if j = k then 1 else 0, by rw [hFEval2]; split_ifs <;> simp⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext E.K ⊥ E.K ι ξ ((LogJacobianBounds.ChangeOfDerivations.isTranscendenceBasis_bot_iff_rat ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, LogJacobianBounds.ChangeOfDerivations.sum_smul_derivation_apply, sub_eq_zero]
      simp_rw [hFEval2]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h), div_mul_cancel₀ _ (hXiNeZero k)]
  have hA4 : Algebra.adjoin ℚ A ≤ R :=
    Algebra.adjoin_le fun a ha => hMemR2 a trivial (hA a (Set.mem_insert_of_mem _ ha)).1
      (hA a (Set.mem_insert_of_mem _ ha)).2
  have hmem : ∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ R := fun a ha => hA4 (hadj a ha)
  have hhMem := hA h (Set.mem_insert _ _)
  have hPointwise : ∀ j, F j u / u ∈ O := fun j =>
    logDeriv_mem_of_unit hAll7 O R hRData hIndepAux (F j) (hEigenMemR (F j) (hEigen5 j)).1 N hh (hMemR2 h trivial hhMem.1 hhMem.2)
      ((hEigenMemR (F j) (hEigen5 j)).2 h trivial hhMem.1) hs hs' (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (hmem _ (by simp))
  have hCoeffBound : ∀ j, D (ξ j) / ξ j ∈ O := fun j =>
    (O.valuation_le_one_iff _).1 (hD (ξ j) trivial (hXiSize j)).1
  have hEst : D u = ∑ j, D (ξ j) / ξ j * F j u := by
    rw [← LogJacobianBounds.ChangeOfDerivations.sum_smul_derivation_apply, ← hsum]
  rw [hEst, Finset.sum_div]
  exact sum_mem fun j _ => by rw [mul_div_assoc]; exact O.mul_mem _ _ (hCoeffBound j) (hPointwise j)

end ArithmeticCore.EffectiveDerivationBounds
