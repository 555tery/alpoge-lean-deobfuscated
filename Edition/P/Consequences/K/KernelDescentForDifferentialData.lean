/- Reading edition
Decomposes solutions of linear equations over an extension into base field solutions and
applies differential basis data to compatible derivations and logarithmic form
evaluations.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import P.Consequences.A.AutomorphismEquivarianceOfLogForms

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CosetListReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem sum_derivation_apply5 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (t : Finset ι)
    (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

private theorem exists_kernel_decomposition {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {g p : ℕ}
    (lam : Fin p → Fin g → E) (z : Fin g → Ω) (hz : ∀ i, ∑ b, lam i b • z b = 0) :
    ∃ f : Fin g → Fin g → E, (∀ b i, ∑ b', lam i b' * f b b' = 0) ∧
      z = ∑ b, z b • fun b' => algebraMap E Ω (f b b') := by
  classical
  obtain ⟨m, e, σ, he, -, hrep⟩ := FieldDerivations.exists_coordinate_basis (Submodule.span E (Set.range lam))
  have hLamBound : ∀ i b, lam i b = ∑ s, lam i (σ s) * e s b := fun i b => by
    have h := congrFun (hrep _ (Submodule.subset_span ⟨i, rfl⟩)) b
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have hEvalOne : ∀ s, ∑ b, e s b • z b = 0 := by
    have key : ∀ v ∈ Submodule.span E (Set.range lam), ∑ b, v b • z b = 0 := by
      intro v hvSpan
      induction hvSpan using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hz i
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul c x _ hx => simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hx, smul_zero]
    exact fun s => key _ (he s)
  refine ⟨fun b b' => (if b' = b then 1 else 0) - ∑ s, if b' = σ s then e s b else 0, fun b i => ?_, ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b' s => if b' = σ s then lam i b' * e s b else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hLamBound i b, sub_self]
  · funext b'
    have h0 : ∀ s, ∑ b, (if b' = σ s then z b * algebraMap E Ω (e s b) else 0) = 0 := fun s => by
      by_cases h : b' = σ s
      · simp only [h, if_true]
        rw [← hEvalOne s]
        exact Finset.sum_congr rfl fun b _ => by rw [Algebra.smul_def, mul_comm]
      · simp [h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, apply_ite (algebraMap E Ω), map_one,
      map_zero, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b s => z b * if b' = σ s then algebraMap E Ω (e s b) else 0)]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_eq_zero fun s _ => h0 s, sub_zero]

theorem differential_data_of_compatible_values (S : ProductCompatibility) {Ω : Type} [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {g : ℕ} {θ : S.k} {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.DifferentialBasisData g θ P o ξ C) {N : ℕ} (hN : 0 < N)
    (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C) (hn : ∀ j, 0 < n j)
    (hy : ∀ j (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
        ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value2 b (o' j) (y j) D') = n j • ∑ b, Γ.lam i b • S.logDerivative D P b) :
    let w : Derivation S.E C C → Fin Γ.p → C := fun D i =>
      (n ⟨0, hN⟩ : C)⁻¹ * ∑ b, Γ.lam i b • S.ω.value2 b (o' ⟨0, hN⟩) (y ⟨0, hN⟩) D
    (∀ j (D : Derivation S.E C C) i, ∑ b, Γ.lam i b • S.ω.value2 b (o' j) (y j) D = n j • w D i) ∧
      (∀ D, PreservesFormImage w D → D = 0) ∧ ∀ D : Derivation S.E C C, (∀ j l, D (y j l) = 0) → D = 0 := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  intro w
  have hLimit4 : ∀ D' : Derivation S.E C C, ∃ D : Derivation S.E Ω Ω,
      ∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f) := fun D' => FieldDerivations.exists_derivation_extension D'
  have hwv : ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
        ∀ i, algebraMap C Ω (w D' i) = ∑ b, Γ.lam i b • S.logDerivative D P b := by
    intro D D' hD i
    have hnNonneg : ((n ⟨0, hN⟩ : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (hn _).ne'
    simp only [w]
    rw [map_mul, hy _ D D' hD i, map_inv₀, map_natCast, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hnNonneg, one_mul]
  have saturated_subring_count_le : ∀ j (D : Derivation S.E C C) i,
      ∑ b, Γ.lam i b • S.ω.value2 b (o' j) (y j) D = n j • w D i := by
    intro j D' i
    obtain ⟨D, hD⟩ := hLimit4 D'
    apply (algebraMap C Ω).injective
    rw [hy j D D' hD i, map_nsmul, hwv D D' hD i]
  have level_bound_properties : ∀ D', PreservesFormImage w D' → D' = 0 := by
    intro D' hst
    obtain ⟨D, hD⟩ := hLimit4 D'
    have hMapped4 : AlgebraicIndependent ℚ fun i => algebraMap C Ω (Γ.u i) :=
      Γ.basis.1.comp Sum.inl Sum.inl_injective
    have huMem5 : AlgebraicIndependent S.E Γ.u :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom S.E C Ω) (hMapped4.extendScalars S.E)
    choose deriv_eq_mul_log_deriv hENondeg using fun i =>
      FieldDerivations.exists_derivation_of_independent (K := C) huMem5 fun j => if i = j then (1 : C) else 0
    choose ExponentVector hExistsE using fun i => hLimit4 (deriv_eq_mul_log_deriv i)
    choose s hs using fun i => hst (deriv_eq_mul_log_deriv i)
    choose updatedFamily2 hSpecialized using fun i => hLimit4 (s i)
    let lv : Fin Γ.p → Derivation S.E Ω Ω →ₗ[Ω] Ω := fun i' =>
      (∑ b, Γ.lam i' b • (LinearMap.proj b : (Fin S.ω.g → Ω) →ₗ[Ω] Ω)) ∘ₗ ArithmeticPeriodReduction.logDerivativeLinearMap S P
    have hlv : ∀ i' X, lv i' X = ∑ b, Γ.lam i' b • S.logDerivative X P b := fun i' X => by
      simp [lv, ArithmeticPeriodReduction.logDerivativeLinearMap, LinearMap.sum_apply]
    have hDecomp6 : ∀ (D1 : Derivation S.E Ω Ω) i',
        lv i' D1 = ∑ i, D1 (algebraMap C Ω (Γ.u i)) * algebraMap C Ω (w (deriv_eq_mul_log_deriv i) i') := by
      intro D1 i'
      have hX : ∀ j, (D1 - ∑ i, D1 (algebraMap C Ω (Γ.u i)) • ExponentVector i) (algebraMap C Ω (Γ.u j)) = 0 := by
        intro j
        rw [Derivation.sub_apply, sum_derivation_apply5]
        simp only [Derivation.smul_apply, hExistsE, hENondeg, smul_eq_mul, apply_ite (algebraMap C Ω), map_one, map_zero,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
      have hk := (Γ.kernel _).1 hX i'
      rw [← hlv, map_sub, map_sum, sub_eq_zero] at hk
      rw [hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hlv, hwv _ _ (hExistsE i)]
    have hPreservesImage : PreservesFormImage (fun X : Derivation S.E Ω Ω => S.logDerivative X P) D := by
      intro D1
      let D2 : Derivation S.E Ω Ω :=
        ∑ i, (D (D1 (algebraMap C Ω (Γ.u i))) • ExponentVector i + D1 (algebraMap C Ω (Γ.u i)) • updatedFamily2 i)
      have hz : ∀ i', ∑ b, Γ.lam i' b • (fun b => D (S.logDerivative D1 P b) - S.logDerivative D2 P b) b = 0 := by
        intro i'
        have hLvUpdated : ∀ i, lv i' (updatedFamily2 i) = D (algebraMap C Ω (w (deriv_eq_mul_log_deriv i) i')) := fun i => by
          rw [hlv, ← hwv _ _ (hSpecialized i), hD]
          exact congrArg _ (congrFun (hs i) i').symm
        have hLvExponent : ∀ i, lv i' (ExponentVector i) = algebraMap C Ω (w (deriv_eq_mul_log_deriv i) i') :=
            fun i => by rw [hlv, hwv _ _ (hExistsE i)]
        have h1 : ∑ b, Γ.lam i' b • D (S.logDerivative D1 P b) = D (lv i' D1) := by
          rw [hlv, map_sum]
          exact Finset.sum_congr rfl fun b _ => (D.map_smul _ _).symm
        simp only [smul_sub, Finset.sum_sub_distrib, h1, ← hlv]
        rw [hDecomp6 D1 i', sub_eq_zero, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, map_smul, map_smul, hLvExponent, hLvUpdated, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      obtain ⟨f, hf, hzf⟩ := exists_kernel_decomposition Γ.lam _ hz
      choose V hV using fun b => (Γ.constant (f b)).1 (hf b)
      refine ⟨D2 + ∑ b, (D (S.logDerivative D1 P b) - S.logDerivative D2 P b) • V b, ?_⟩
      have hsum : S.logDerivative (∑ b, (D (S.logDerivative D1 P b) - S.logDerivative D2 P b) • V b) P =
          ∑ b, (D (S.logDerivative D1 P b) - S.logDerivative D2 P b) • S.logDerivative (V b) P := by
        change ArithmeticPeriodReduction.logDerivativeLinearMap S P _ = _
        rw [map_sum]
        simp only [map_smul]
        rfl
      show (fun a => D (S.logDerivative D1 P a)) = S.logDerivative (D2 + _) P
      rw [ArithmeticPeriodReduction.logDerivative_add_derivation, hsum]
      simp only [hV]
      rw [← hzf]
      funext b
      simp
    have hEst := (Γ.stationary D).1 hPreservesImage
    refine Derivation.ext fun f => ?_
    apply (algebraMap C Ω).injective
    rw [← hD f, Derivation.zero_apply, map_zero]
    have halg := (Γ.closure (algebraMap C Ω f)).1 ⟨f, rfl⟩
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin (D.restrictScalars ℚ)
      (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hEst i) halg
  refine ⟨saturated_subring_count_le, level_bound_properties, fun D' hVanish2 => level_bound_properties D' fun D1 => ⟨⁅D', D1⁆, ?_⟩⟩
  funext i
  simp only [w]
  rw [Derivation.leibniz, Derivation.leibniz_inv, Derivation.map_natCast, smul_zero, smul_zero, add_zero, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.map_smul]
  congr 1
  simp only [importedLogForms.value2, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : D' (aeval (y ⟨0, hN⟩) (S.ω.c b (o' ⟨0, hN⟩) l)) = 0 := by
    have h := FieldDerivations.map_aeval_of_intertwining (D'.restrictScalars S.k) (y ⟨0, hN⟩) (S.ω.c b (o' ⟨0, hN⟩) l)
    simp only [Derivation.restrictScalars_apply, hVanish2, smul_zero, Finset.sum_const_zero] at h
    exact h
  rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul, Derivation.commutator_apply, hVanish2, map_zero,
    sub_zero]

end ArithmeticResults.LogCotangent2.CosetListReduction
