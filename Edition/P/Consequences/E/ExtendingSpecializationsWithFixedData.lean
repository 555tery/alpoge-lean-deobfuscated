/- Reading edition
Uses denominator clearing and automorphism compatibility to extend coordinate
specializations by auxiliary values in a specified field while preserving polynomial
relations and required nonvanishing.
-/

module
public import P.Consequences.S.SpecializationOfInvariantRatios
public import P.Consequences.S.SpecializationTupleExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.IntegralSelfStepsReduction
open MvPolynomial IntegralPointReductionStatement

private theorem exists_pow_mul_aeval_div_eq {E : Type} [Field E] {n m : Type}
    (P : m → MvPolynomial n E) (Q : MvPolynomial n E) (q : MvPolynomial m E) :
    ∃ (N : ℕ) (q' : MvPolynomial n E), ∀ (L : Type) [Field L] [Algebra E L] (z : n → L),
      aeval z Q ≠ 0 → aeval z q' = aeval z Q ^ N * aeval (fun l => aeval z (P l) / aeval z Q) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by intro L _ _ z _; simp⟩
  | add p q hp hq =>
    obtain ⟨IsNormalizedPoint, p', hp⟩ := hp
    obtain ⟨subMat, q', hq⟩ := hq
    refine ⟨IsNormalizedPoint + subMat, p' * Q ^ subMat + q' * Q ^ IsNormalizedPoint, ?_⟩
    intro L _ _ z hz
    simp only [map_add, map_mul, map_pow, hp L z hz, hq L z hz]
    ring
  | mul_X p l hp =>
    obtain ⟨N, p', hp⟩ := hp
    refine ⟨N + 1, p' * P l, ?_⟩
    intro L _ _ z hz
    simp only [map_mul, aeval_X, hp L z hz]
    field_simp
    ring

private theorem aut_eval_of_fixed_coeffs {k E n : Type} [Field k] [Field E] [Algebra k E] (σ : E ≃ₐ[k] E)
    (R : MvPolynomial n E) (hR : ∀ m, σ (R.coeff m) = R.coeff m) (x : n → E) :
    σ (eval x R) = eval (fun l => σ (x l)) R := by
  simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, hR]

theorem exists_specialization_with_fixed_data (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K]
    [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.RationalPoint2 K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hHas : P.Has2 ξ) (hXiBase : ξ o = 1)
    (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {N : ℕ} (Y : Fin N → Fin (S.r + 1) → K)
    {S₀ : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (Y j l) = Y j l)
    (F : IntermediateField S.k S.E) (hF : FiniteDimensional S.k F) :
    ∃ F' : IntermediateField S.k S.E, FiniteDimensional S.k F' ∧
      ∀ q : MvPolynomial (Option (Fin N) × Fin (S.r + 1)) S.E, aeval (combinedPointCoords ξ Y) q ≠ 0 →
        ∃ q₀ : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q₀ ≠ 0 ∧
          ∀ (p : S.G.RationalPoint2 S.E) (x : Fin (S.r + 1) → S.E), p.Has2 x → x o = 1 →
            (∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0) →
            (∀ σ ∈ F.fixingSubgroup, S.act2 σ p - p ∈ S₀) → eval x q₀ ≠ 0 →
            ∃ x' : Option (Fin N) × Fin (S.r + 1) → S.E, (∀ l, x' (none, l) = x l) ∧
              (∀ j l, x' (some j, l) ∈ F') ∧ SpecializesPolynomialRelations S.E (combinedPointCoords ξ Y) x' ∧
              (∀ i, combinedPointCoords ξ Y i ≠ 0 → x' i ≠ 0) ∧ aeval x' q ≠ 0 := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : IsGalois S.k S.E := {}
  set ζ := combinedPointCoords ξ Y
  have hRatioBound : ∀ i, ∃ Pi filteredDerivIdeal : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ filteredDerivIdeal ≠ 0 ∧
      ζ i * aeval ξ filteredDerivIdeal = aeval ξ Pi := by
    intro i
    have hmem : ζ i ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
    obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ (ζ i)).1 hmem
    by_cases hb : aeval ξ b = 0
    · exact ⟨0, 1, by simp, by simp [hab, hb]⟩
    · exact ⟨a, b, hb, by rw [hab, div_mul_cancel₀ _ hb]⟩
  choose P₀ Q₀ hQ3 hPQ using hRatioBound
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := ∏ i, Q₀ i with hQDef
  set stepBound : Option (Fin N) × Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun i => P₀ i * ∏ j ∈ Finset.univ.erase i, Q₀ j with hPEq
  have hQ : aeval ξ Q ≠ 0 := by
    rw [hQDef, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hQ3 i
  have hPQ' : ∀ i, aeval ξ (stepBound i) = ζ i * aeval ξ Q := by
    intro i
    simp only [hPEq, hQDef, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval ξ (Q₀ j)) (Finset.mem_univ i), ← mul_assoc, hPQ i]
  have hRatioEq2 : (fun i => aeval ξ (stepBound i) / aeval ξ Q) = ζ := by
    funext i
    rw [hPQ' i, mul_div_cancel_right₀ _ hQ]
  set Sc : Set S.E := (⋃ i, ((stepBound i).coeffs : Set S.E)) ∪ (Q.coeffs : Set S.E)
  have hSFinite : Sc.Finite :=
    (Set.finite_iUnion fun i => (stepBound i).coeffs.finite_toSet).union Q.coeffs.finite_toSet
  haveI : Finite Sc := hSFinite.to_subtype
  haveI : FiniteDimensional S.k F := hF
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k Sc) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set F' := F ⊔ IntermediateField.adjoin S.k Sc with hF'
  refine ⟨F', inferInstance, fun q hq => ?_⟩
  have hSAux5 : ∀ x ∈ Sc, x ∈ F' := fun x hx =>
    (le_sup_right : IntermediateField.adjoin S.k Sc ≤ F') (IntermediateField.subset_adjoin S.k Sc hx)
  have hGenCond : ∀ i m, (stepBound i).coeff m ∈ F' := by
    intro i m
    by_cases hm : m ∈ (stepBound i).support
    · exact hSAux5 _ (Or.inl (Set.mem_iUnion.2 ⟨i, coeff_mem_coeffs m (mem_support_iff.1 hm)⟩))
    · rw [notMem_support_iff.1 hm]
      exact zero_mem _
  have hLe : ∀ m, Q.coeff m ∈ F' := by
    intro m
    by_cases hm : m ∈ Q.support
    · exact hSAux5 _ (Or.inr (coeff_mem_coeffs m (mem_support_iff.1 hm)))
    · rw [notMem_support_iff.1 hm]
      exact zero_mem _
  obtain ⟨M, q', hq'⟩ := exists_pow_mul_aeval_div_eq stepBound Q q
  set U := Finset.univ.filter fun i => ζ i ≠ 0
  refine ⟨q' * Q * ∏ i ∈ U, stepBound i, ?_, fun p x hpx hxo hrel hReducedMem hxq => ?_⟩
  · rw [map_mul, map_mul, hq' K ξ hQ, hRatioEq2, map_prod (aeval ξ) stepBound U]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ) hq) hQ)
      (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    rw [hPQ' i]
    exact mul_ne_zero (Finset.mem_filter.1 hi).2 hQ
  · rw [map_mul, map_mul, map_prod (eval x) stepBound U] at hxq
    have hxQ : eval x Q ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have hxqAux : eval x q' ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxq)
    have hxP : ∀ i ∈ U, eval x (stepBound i) ≠ 0 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hxq)
    have hspec : ∀ R : MvPolynomial (Option (Fin N) × Fin (S.r + 1)) S.E, aeval ζ R = 0 →
        aeval (fun i => eval x (stepBound i) / eval x Q) R = 0 := by
      intro R hR
      obtain ⟨M', R', hR'⟩ := exists_pow_mul_aeval_div_eq stepBound Q R
      have h0 : aeval ξ R' = 0 := by rw [hR' K ξ hQ, hRatioEq2, hR, mul_zero]
      have h2 := hR' S.E x hxQ
      change eval x R' = eval x Q ^ M' * aeval (fun i => eval x (stepBound i) / eval x Q) R at h2
      rw [hrel R' h0] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hxQ)
    refine ⟨fun i => eval x (stepBound i) / eval x Q, fun l => ?_, fun j l => ?_, hspec, fun i hi => ?_, ?_⟩
    · have h0 : aeval ξ (stepBound (none, l) - X l * Q) = 0 := by
        rw [map_sub, map_mul (aeval ξ) (X l) Q, aeval_X, hPQ' (none, l)]
        exact sub_self _
      have h1 := hrel _ h0
      rw [map_sub, map_mul (eval x) (X l) Q, eval_X, sub_eq_zero] at h1
      show eval x (stepBound (none, l)) / eval x Q = x l
      rw [h1, mul_div_cancel_right₀ _ hxQ]
    · suffices h : eval x (stepBound (some j, l)) / eval x Q ∈ IntermediateField.fixedField F'.fixingSubgroup by
        rwa [InfiniteGalois.fixedField_fixingSubgroup] at h
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      have hfix : ∀ R : MvPolynomial (Fin (S.r + 1)) S.E, (∀ m, R.coeff m ∈ F') → ∀ m, σ (R.coeff m) = R.coeff m :=
        fun R hR m => (IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ _ (hR m)
      have hSigmaF : σ ∈ F.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff F σ).2 fun y hy =>
        (IntermediateField.mem_fixingSubgroup_iff F' σ).1 hσ y ((le_sup_left : F ≤ F') hy)
      obtain ⟨τ, hτ, hMapEqSum⟩ := hY _ (hReducedMem σ hSigmaF)
      have hy : (p + (S.act2 σ p - p)).Has2 fun l => σ (x l) := by
        rw [show p + (S.act2 σ p - p) = S.act2 σ p by abel]
        exact S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) hpx
      have hζ : ζ (some j, l) = aeval ξ (stepBound (some j, l)) / aeval ξ Q := (congrFun hRatioEq2 _).symm
      have hQEvalNeZero2 : eval (fun l => σ (x l)) Q ≠ 0 := by
        rw [← aut_eval_of_fixed_coeffs σ Q (hfix Q hLe) x]
        exact (map_ne_zero σ).2 hxQ
      have key := specialized_ratio_eq_of_translation S hHas hXiBase τ hτ (a := stepBound (some j, l)) (b := Q)
        (by rw [← hζ]; exact hMapEqSum j l) hpx hrel hy (by simp [hxo]) hxQ hQEvalNeZero2
      rw [map_div₀, aut_eval_of_fixed_coeffs σ _ (hfix _ (hGenCond _)) x, aut_eval_of_fixed_coeffs σ Q (hfix Q hLe) x]
      exact key.symm
    · exact div_ne_zero (hxP i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) hxQ
    · have h := hq' S.E x hxQ
      change eval x q' = eval x Q ^ M * aeval (fun i => eval x (stepBound i) / eval x Q) q at h
      intro h0
      exact hxqAux (by rw [h, h0, mul_zero])

end ArithmeticResults.LogCotangent2.IntegralSelfStepsReduction
