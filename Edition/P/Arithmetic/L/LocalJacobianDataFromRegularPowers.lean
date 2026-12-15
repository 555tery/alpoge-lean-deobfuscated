/- Reading edition
Combines local frames and wedge evaluation to establish parameter independence,
algebraicity of coefficients and local logarithmic Jacobian integrality for independent
regular pluriform powers.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.L.LocalJacobianIntegralityAssembly
import P.Arithmetic.R.RegularCoefficientIntegrality
import P.Arithmetic.A.AlgebraicityViaValuationRings

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianConstruction

open ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 RegularIntegrality

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem derivations_eq_on_adjoin {p : ℕ} (τ : Fin p → K) (D D' : Derivation k K K)
    (h : ∀ i, D (τ i) = D' (τ i)) {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range τ)) : D y = D' y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]

theorem transcendence_basis_in_adjoin {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i =>
      (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  set E := IntermediateField.adjoin k (Set.range τ)
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ind : AlgebraicIndependent k τ' := AlgebraicIndependent.of_comp E.val hτ
  refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
  obtain ⟨y, hy⟩ := y
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact isAlgebraic_algebraMap (⟨τ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range τ'))
  | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range τ')) x)
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ h => exact h.inv
  | mul x y _ _ hx hy => exact hx.mul hy

theorem independent_params_algebraic_coeffs (hNormalCrossing : ExistsMaximalLogJacobian) (hWedge3 : WedgeIndependenceAndEvaluation) [CharZero k] {Y : ImportedModel k K}
    (Δ : WeightedEquationSystem Y) {p m : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (hF : Δ.HasIndependentRegularPowers m τ f) :
    AlgebraicIndependent k τ ∧ ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := by
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : power2 k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, power2 k m τ (f i.succ) = g i • power2 k m τ (f 0) := hgf
  set W : PluriForm2 k K p m := PiTensorProduct.tprod K fun _ => wedgeD2 k p τ with hW
  have hPowBound8 : ∀ y, power2 k m τ y = y • W := fun _ => rfl
  have hWNeZero : W ≠ 0 := fun h => h0 (by rw [hPowBound8, h, smul_zero])
  have hfNeZero2 : f 0 ≠ 0 := fun h => h0 (by rw [hPowBound8, h, zero_smul])
  have hFrameEstimate : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [hPowBound8, hPowBound8, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hWNeZero)
  have hDvdG : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [hFrameEstimate i, mul_div_cancel_right₀ _ hfNeZero2]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have haLe4 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := is_algebraic_of_mem_all_valuation_subrings3 (⊥ : IntermediateField k K) (f i) fun O hO =>
        mem_of_regular_coeff_level_zero Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [hDvdG]
      exact div_mem (haLe4 _) (haLe4 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (hWedge3 k K p).1 τ fun h => hWNeZero ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  exact ⟨hτ, fun i => is_algebraic_of_mem_all_valuation_subrings3 _ (f i) fun O hO =>
    mem_of_regular_coeff hNormalCrossing hWedge3 Δ τ hτ (f i) O
      (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
      (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))⟩

end ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianConstruction

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 LocalJacobianIntegrality LocalJacobianConstruction

theorem local_jacobian_data_of_frame_and_wedge : LocalJacobianDataStep := by
  intro hNormalCrossing hWedge3 k K _ _ _ _ Y Δ p m τ f hFiberSum
  classical
  obtain ⟨hτ, hf⟩ := independent_params_algebraic_coeffs hNormalCrossing hWedge3 Δ τ f hFiberSum
  set E := IntermediateField.adjoin k (Set.range τ) with hEEq
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hτ' : IsTranscendenceBasis k τ' := transcendence_basis_in_adjoin τ hτ
  obtain ⟨-, D₀, -, hDAux, -, -⟩ := hNormalCrossing k K ⊤ E p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have hDBaseAux : ∀ a i, D₀ a (τ i) = if a = i then 1 else 0 := hDAux
  refine ⟨hτ, hf, D₀, hDBaseAux, fun O hConstantsIntegral => ?_⟩
  choose t c z component2 hStepCases hc heq using fun i => hFiberSum.2.2 i O hConstantsIntegral
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin p => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨u, D, huMem, hDTau2, hJNonneg, hIndexJ⟩ := hNormalCrossing k K O E p τ' T hConstantsIntegral hτ'
  have hDelta10 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := hDTau2
  have hScaledSymbolEq : logJacobian4 D₀ u = logJacobian4 D u := by
    unfold logJacobian4
    congr 1
    ext a i
    simp only [Matrix.of_apply]
    rw [derivations_eq_on_adjoin τ (D₀ a) (D a) (fun i => by rw [hDBaseAux, hDelta10]) (huMem i)]
  set J := logJacobian4 D u with hJDef2
  have hUAdjoin : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := fun i =>
    IntermediateField.adjoin.mono k _ _ Set.subset_union_left (huMem i)
  obtain ⟨-, homogeneousEvaluation⟩ := hWedge3 k K p
  obtain ⟨ev, homogeneousEvaluation⟩ := homogeneousEvaluation m D
  have hf' : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (logJacobian4 D (z i a e) / J) := fun i => by
    rw [coeff_eq_sum_mul_prod_jacobian_det D ev homogeneousEvaluation τ hDelta10 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
  have hPosVal : O.valuation J ≠ 0 := (map_ne_zero _).2 hJNonneg
  have hLt : ∀ i a e j, O.valuation (z i a e j) ^ (component2 i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := hStepCases i a e j
    cases hl : component2 i a e j with
    | none => simp
    | some rankIndex =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (valuation_le_one_of_is_equation Δ O hConstantsIntegral h) _
      · simp [hw]
  have hqLower : ∀ i a e, O.valuation (logJacobian4 D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hPosVal)]
    exact (hIndexJ _ fun j => hT i a e j).1
  have hProductEq8 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (component2 i a e j).elim 0 Δ.weight) *
      O.valuation (logJacobian4 D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => hLt i a e j) (pow_le_one' (hqLower i a e) _)
  refine ⟨u, ?_⟩
  rw [hScaledSymbolEq]
  by_cases hunit : ∀ i, O.valuation (u i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := finite_bddAbove O Δ.levelPos c z (fun i a e j => (component2 i a e j).elim 0 Δ.weight)
      (fun i a e => logJacobian4 D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using hProductEq8 i a e⟩
    refine ⟨1, hUAdjoin, hJNonneg, one_ne_zero, fun i => ?_, Or.inl ⟨hunit, rfl⟩⟩
    rw [hf']
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u i₀ ≠ 0 := fun h0 => hJNonneg (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, hxZeroNe, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u i₀, hu0, hlt⟩
      · refine ⟨(u i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let Good : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.IsLocalEquationValue O j x ∧ y = x ^ Δ.weight j)
    have hAction4 : ∀ i a e, ∃ y, Good y ∧ (∏ j, O.valuation (z i a e j) ^ (component2 i a e j).elim 0 Δ.weight) *
        O.valuation (logJacobian4 D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := hStepCases i a e j
        cases hl : component2 i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some rankIndex =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight rankIndex, ⟨x, hx1, Or.inr ⟨rankIndex, hx, rfl⟩⟩, by simpa [hw] using hProductEq8 i a e⟩
          replace hj := lt_of_le_of_ne (valuation_le_one_of_is_equation Δ O hConstantsIntegral hlj) hj
          refine ⟨z i a e j ^ Δ.weight rankIndex, ⟨z i a e j, hj, Or.inr ⟨rankIndex, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (component2 i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (hqLower i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (component2 i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact prod_le_of_le_one _ (fun j' => hLt i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight rankIndex) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (logJacobian4 D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hPosVal)]
          exact (hIndexJ _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(logJacobian4 D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, hYAlgOfSize, hy0, hy⟩ := finite_bddAbove O Δ.levelPos c z (fun i a e j => (component2 i a e j).elim 0 Δ.weight)
      (fun i a e => logJacobian4 D (z i a e) / J) hc Good (x₀ ^ Δ.level) (pow_ne_zero _ hxZeroNe)
      ⟨x₀, hx₀, Or.inl rfl⟩ hAction4
    refine ⟨y, hUAdjoin, hJNonneg, hy0, fun i => ?_, Or.inr hYAlgOfSize⟩
    rw [hf']
    exact hy i

end ArithmeticCore.ImportedLogarithmicSpecialAck
