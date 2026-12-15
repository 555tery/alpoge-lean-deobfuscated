/- Reading edition
Constructs a compatible derivation basis, expands minors as weighted sums of logarithmic
Jacobians, and proves algebraic independence of selected parameters and minor ratios.
-/

module
public import P.Consequences.W.WeightedChartFamiliesAndCoordinatePairs
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import P.Vojta.H.HypersurfaceNonDensityViaLogForms

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightBoundStatement.WeightedCopyFamily
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : WeightedCopyFamily r p γ K)

private theorem finset_sum_smul_derivation_apply3 {ι : Type} (d : ι → Derivation ℚ K K) (s : Finset ι) (c : ι → K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem independent_of_derivation_det_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → K)
    (d : ι → Derivation ℚ K K) (h : (Matrix.of fun a i => d a (y i)).det ≠ 0) : AlgebraicIndependent ℚ y := by
  set A := Matrix.of fun a i => d a (y i)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  have hd : ∀ c i, (∑ a, A⁻¹ c a • d a) (y i) = if c = i then 1 else 0 := by
    intro c i
    rw [finset_sum_smul_derivation_apply3]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hu) c) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [A] using h1
  set e := Fintype.equivFin ι
  have hw := ArithmeticCore.V.importedCharts.algebraicIndependent_of_dual_derivs (y ∘ e.symm)
    (fun j => ∑ a, A⁻¹ (e.symm j) a • d a) fun i j => by
      rw [Function.comp_apply, hd]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg fun h => hij (e.symm.injective h).symm, if_neg hij]
  have := hw.comp e e.injective
  convert this using 1
  funext i
  simp

private theorem det_mul_expand_by_row_choices {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : ι → κ → K) (E : κ → ι → K) :
    (Matrix.of fun t t' => ∑ l, Q t l * E l t').det =
      ∑ φ : ι → κ, (∏ t, Q t (φ t)) * (Matrix.of fun t t' => E (φ t) t').det := by
  calc (Matrix.of fun t t' => ∑ l, Q t l * E l t').det
      = Matrix.detRowAlternating (fun t => ∑ l, Q t l • E l) := by
        show Matrix.detRowAlternating _ = _
        congr 1
        ext t t'
        simp [Finset.sum_apply]
    _ = ∑ φ : ι → κ, Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) :=
        Matrix.detRowAlternating.toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [show Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) =
          Matrix.detRowAlternating.toMultilinearMap (fun t => Q t (φ t) • E (φ t)) from rfl,
          MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl

private theorem ambient_coord_algebraic_over_adjoin (hX : X.satisfiesStageHypotheses g) (i : γ ⊕ Fin (r + 1)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range X.v)) (X.W i) := by
  obtain ⟨H, hH, -, hHNonneg⟩ := hX.size i
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (X.U ⊕ X.T) => o.elim (X.W i) X.v := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hHNonneg
  rw [hX.indep.option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem is_transcendence_basis_coords (hX : X.satisfiesStageHypotheses g) : IsTranscendenceBasis ℚ X.v := by
  refine hX.indep.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range X.v)
  have hgen : IntermediateField.adjoin L (Set.range X.W) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : gen X.W ≤ (IntermediateField.adjoin L (Set.range X.W)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L _ hx
    rw [hX.genTop] at hle
    exact hle IntermediateField.mem_top
  have hA := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range X.W) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (X.ambient_coord_algebraic_over_adjoin hX i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField L K).val⟩

private theorem derivation_apply_v_eq_delta (hX : X.satisfiesStageHypotheses g) (t : X.T) (a : X.U ⊕ X.T) :
    X.D t (X.v a) = if Sum.inr t = a then 1 else 0 := by
  cases a with
  | inl j => simp [v, (hX.dual t).1 j]
  | inr t' =>
    have h := (hX.dual t).2 t'
    simp only [coord5] at h
    simp [v, h]

theorem exists_compatible_derivation_basis (hX : X.satisfiesStageHypotheses g) : ∃ shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K), X.IsAdaptedDerivationBasis shiftDerivation := by
  classical
  have hT := X.is_transcendence_basis_coords hX
  obtain ⟨b, hb⟩ := FieldDerivations.exists_dual_derivation_basis2 (E := ℚ) (C := K) (K := K) hT
  refine ⟨b, fun j a => ?_, fun t => ?_⟩
  · rw [hb]
    by_cases h : a = .inl j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h]
  · have hZeroTerm : X.D t - b (.inr t) = 0 := by
      ext x
      rw [Derivation.zero_apply]
      refine FieldDerivations.derivation_zero_of_algebraic_adjoin (E := ℚ) (C := K) (K := K) _ ?_
        (hT.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨a, rfl⟩
      rw [Derivation.sub_apply, hb, X.derivation_apply_v_eq_delta hX]
      split_ifs <;> simp_all
    exact (sub_eq_zero.1 hZeroTerm).symm

private theorem basis_apply_v_eq_delta (hX : X.satisfiesStageHypotheses g) {shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hDerivative : X.IsAdaptedDerivationBasis shiftDerivation)
    (c a : X.U ⊕ X.T) : shiftDerivation c (X.v a) = if a = c then 1 else 0 := by
  cases c with
  | inl j =>
    have h := hDerivative.1 j a
    split_ifs at h ⊢ <;> simp_all
  | inr t =>
    rw [hDerivative.2 t, X.derivation_apply_v_eq_delta hX]
    split_ifs <;> simp_all

private theorem log_jacobian_mul_parameter_prod (hX : X.satisfiesStageHypotheses g) {shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)}
    (hDerivative : X.IsAdaptedDerivationBasis shiftDerivation) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem b ε φ) * ∏ j : X.U, X.W (.inl j) =
      (Matrix.of fun t t' : X.T => X.D t' (X.shiftedRatio3 b ε (φ t)) / X.shiftedRatio3 b ε (φ t)).det := by
  have hW : ∀ j : X.U, X.W (.inl j) ≠ 0 := fun j => hX.indep.ne_zero (.inl j)
  unfold ArithmeticCore.V.logJacobianDet
  set M := Matrix.of fun a i => shiftDerivation a (X.eventual_base_mem b ε φ i) / X.eventual_base_mem b ε φ i
  have h21 : M.toBlocks₂₁ = 0 := by
    ext t j
    simp [M, Matrix.toBlocks₂₁, eventual_base_mem, hDerivative.2 t, (hX.dual t).1 j]
  have hTopLeftEqOne : M.toBlocks₁₁ = Matrix.diagonal fun j : X.U => (X.W (.inl j))⁻¹ := by
    ext j j'
    have h := X.basis_apply_v_eq_delta hX hDerivative (.inl j) (.inl j')
    change shiftDerivation (.inl j) (X.W (.inl j')) = _ at h
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, eventual_base_mem, Sum.elim_inl, Matrix.diagonal_apply, h]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hPowTwentyTwo : M.toBlocks₂₂ =
      Matrix.transpose (Matrix.of fun t t' : X.T => X.D t' (X.shiftedRatio3 b ε (φ t)) / X.shiftedRatio3 b ε (φ t)) := by
    ext t t'
    simp [M, Matrix.toBlocks₂₂, eventual_base_mem, hDerivative.2 t]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, hTopLeftEqOne, hPowTwentyTwo, Matrix.det_diagonal,
    Matrix.det_transpose, mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [fun j => mul_inv_cancel₀ (hW j)]

private theorem form_eval_eq_sum_log_derivatives (hX : X.satisfiesStageHypotheses g) (b : Fin (r + 1)) (hb : X.coord5 b ≠ 0) (ε : Fin (r + 1) → Bool)
    (i : Fin p) (t' : X.T) :
    X.filtration i t' = ∑ l, (X.coeff b i l * X.lossWeight b ε l) * (X.D t' (X.shiftedRatio3 b ε l) / X.shiftedRatio3 b ε l) := by
  rw [((hX.chart2 b hb).2 i t'), chartLogDifferential]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hr : X.coord5 l / X.coord5 b = X.ratio_const_of_sq_eq b l := rfl
  have hDEstimate2 : X.D t' (X.shiftedRatio3 b ε l) = X.D t' (X.ratio_const_of_sq_eq b l) := by
    unfold shiftedRatio3
    split_ifs
    · rw [map_add, Derivation.map_one_eq_zero, zero_add]
    · rfl
  rw [hr, show aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.coord5 j / X.coord5 b) (X.q i b l) = X.coeff b i l from rfl]
  by_cases hl : l ∈ X.Λ b
  · have hCoord2 : X.shiftedRatio3 b ε l = X.ratio_const_of_sq_eq b l := by simp [shiftedRatio3, hl]
    simp only [lossWeight, if_pos hl, hCoord2, mul_one]
  · simp only [lossWeight, if_neg hl]
    rcases eq_or_ne (X.shiftedRatio3 b ε l) 0 with h0 | h0
    · have : X.D t' (X.ratio_const_of_sq_eq b l) = 0 := by rw [← hDEstimate2, h0, map_zero]
      rw [this, h0]; simp
    · rw [mul_assoc, mul_div_cancel₀ _ h0, hDEstimate2]

theorem minor_eq_sum_log_jacobians (hX : X.satisfiesStageHypotheses g) {shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hDerivative : X.IsAdaptedDerivationBasis shiftDerivation)
    (b : Fin (r + 1)) (hb : X.coord5 b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    X.f s = ∑ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.lossWeight b ε (φ t)) *
      (∏ j : X.U, X.W (.inl j)) * ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem b ε φ) := by
  have hf : X.f s = (Matrix.of fun t t' : X.T => ∑ l, (X.coeff b (X.J s t) l * X.lossWeight b ε l) *
      (X.D t' (X.shiftedRatio3 b ε l) / X.shiftedRatio3 b ε l)).det := by
    simp only [f, X.form_eval_eq_sum_log_derivatives hX b hb ε]
  rw [hf, det_mul_expand_by_row_choices (fun t l => X.coeff b (X.J s t) l * X.lossWeight b ε l)
    (fun l (t' : X.T) => X.D t' (X.shiftedRatio3 b ε l) / X.shiftedRatio3 b ε l)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_assoc, mul_comm (∏ j : X.U, X.W (.inl j)), X.log_jacobian_mul_parameter_prod hX hDerivative b ε φ]

theorem pair_log_jacobian_eq (hX : X.satisfiesStageHypotheses g) (shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    (X.pair2 hX shiftDerivation).logJacobian2 (X.pairChartTuple hX shiftDerivation b ε φ) = ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem b ε φ) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  set M := Matrix.of fun a i => shiftDerivation a (X.eventual_base_mem b ε φ i) / X.eventual_base_mem b ε φ i
  change (Matrix.of fun i j => (shiftDerivation.reindex e) j (X.eventual_base_mem b ε φ (e.symm i)) / X.eventual_base_mem b ε φ (e.symm i)).det = M.det
  refine Eq.trans ?_ ((Matrix.det_submatrix_equiv_self e.symm M.transpose).trans (Matrix.det_transpose M))
  congr 1
  ext i j
  simp [M, Basis.reindex_apply]

private theorem coords_index_eq_v (hX : X.satisfiesStageHypotheses g) (a : X.U ⊕ X.T) : X.pairCoords (X.index a) = X.v a := by
  have hva : X.W (Sum.map Subtype.val Subtype.val a) = X.v a := by cases a <;> rfl
  have hNonzero : X.v a ≠ 0 := hX.indep.ne_zero a
  simp [pairCoords, index, CoordinateHeightReduction.paddedCoordinates, CoordinateHeightReduction.nonzeroEntry, hva, hNonzero]

theorem pair_coord_condition_of_dual_basis (hX : X.satisfiesStageHypotheses g) {shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hDerivative : X.IsAdaptedDerivationBasis shiftDerivation) :
    ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (X.pair2 hX shiftDerivation) (X.pairCoordIndex hX shiftDerivation) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  have key : ∀ i j : Fin (Fintype.card (X.U ⊕ X.T)),
      (shiftDerivation.reindex e) j (X.pairCoords (X.index (e.symm i))) = if i = j then 1 else 0 := by
    intro i j
    rw [Basis.reindex_apply, X.coords_index_eq_v hX, X.basis_apply_v_eq_delta hX hDerivative]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg fun h => hij (e.symm.injective h), if_neg hij]
  exact key

theorem independent_parameters_minor_ratios (hX : X.satisfiesStageHypotheses g) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : X.U => X.W (.inl j)) fun s : X.T => X.f (some s) / X.f none) := by
  obtain ⟨shiftDerivation, hDerivative⟩ := X.exists_compatible_derivation_basis hX
  refine independent_of_derivation_det_ne_zero _ (fun a => shiftDerivation a) ?_
  set N := Matrix.of fun a i => shiftDerivation a (Sum.elim (fun j : X.U => X.W (.inl j))
    (fun s : X.T => X.f (some s) / X.f none) i)
  have h21 : N.toBlocks₂₁ = 0 := by
    ext t j
    simp [N, Matrix.toBlocks₂₁, hDerivative.2 t, (hX.dual t).1 j]
  have hTopLeftEqOne : N.toBlocks₁₁ = 1 := by
    ext j j'
    have h := X.basis_apply_v_eq_delta hX hDerivative (.inl j) (.inl j')
    change shiftDerivation (.inl j) (X.W (.inl j')) = _ at h
    simp only [N, Matrix.toBlocks₁₁, Matrix.of_apply, Sum.elim_inl, h, Matrix.one_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hPowTwentyTwo : N.toBlocks₂₂ = Matrix.transpose (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)) := by
    ext t s
    simp [N, Matrix.toBlocks₂₂, hDerivative.2 t]
  rw [← Matrix.fromBlocks_toBlocks N, h21, Matrix.det_fromBlocks_zero₂₁, hTopLeftEqOne, hPowTwentyTwo, Matrix.det_one, one_mul,
    Matrix.det_transpose]
  exact hX.jacobian

end ArithmeticResults.LogCotangent2.LocalHeightBoundStatement.WeightedCopyFamily
