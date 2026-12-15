/- Reading edition
Orders rows to keep leading minors nonzero, truncates frames slot by slot, and uses the
derivation chain rule with small relations to construct elimination trees covering all
nonzero determinant frames.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial IntermediateField Equiv

section Pivot
open scoped Matrix
variable {K : Type} [Field K] {s : ℕ}

def partialRowReplacementMatrix (r : Fin s → Fin s → K) (π : Perm (Fin s)) (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun b => if b.val < k then r (π b) else Pi.single b 1

theorem det_submatrix_perm_ne_zero {M : Matrix (Fin s) (Fin s) K} (σ : Perm (Fin s)) (h : M.det ≠ 0) :
    (M.submatrix σ id).det ≠ 0 := by
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [hσ, h]

theorem exists_perm_extend_nonzero_minors (r : Fin s → Fin s → K) (π : Perm (Fin s)) {k : ℕ} (hk : k < s)
    (h : ∀ k', k + 1 ≤ k' → (partialRowReplacementMatrix r π k').det ≠ 0) :
    ∃ π' : Perm (Fin s), ∀ k', k ≤ k' → (partialRowReplacementMatrix r π' k').det ≠ 0 := by
  classical
  obtain ⟨levelStepCount, hKLe⟩ : ∃ levelStepCount : Fin s, levelStepCount.val = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) K, M = partialRowReplacementMatrix r π (k + 1) := ⟨_, rfl⟩
  have hMBound : M.det ≠ 0 := hM ▸ h (k + 1) le_rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin s → K, x = Pi.single levelStepCount 1 := ⟨_, rfl⟩
  have hsum : ∑ b, (x ᵥ* M⁻¹) b • M b = x := by
    have h1 : (x ᵥ* M⁻¹) ᵥ* M = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hMBound), Matrix.vecMul_one]
    conv_rhs => rw [← h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨a, hak, hca⟩ : ∃ a : Fin s, a.val < k + 1 ∧ (x ᵥ* M⁻¹) a ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := congrFun hsum levelStepCount
    rw [Finset.sum_apply] at h1
    have h0 : ∑ b, ((x ᵥ* M⁻¹) b • M b) levelStepCount = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < k + 1
      · simp [hno b hb]
      · have hbAux3 : levelStepCount ≠ b := by rintro rfl; omega
        have hMb : M b levelStepCount = 0 :=     by
          rw [hM, partialRowReplacementMatrix, Matrix.of_apply, ite_eq_right hb, Pi.single_apply, ite_eq_right hbAux3]
        rw [Pi.smul_apply, hMb, smul_zero]
    rw [h0, hx, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have hDetAux4 : (M.updateRow a x).det = (x ᵥ* M⁻¹) a * M.det := by
    conv_lhs => rw [← hsum]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have hswap : ∀ k', k + 1 ≤ k' →
      partialRowReplacementMatrix r (π * swap a levelStepCount) k' = (partialRowReplacementMatrix r π k').submatrix (swap a levelStepCount) id := by
    intro k' hk'
    ext b j
    simp only [partialRowReplacementMatrix, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id]
    by_cases hb : b.val < k'
    · have hsb : (swap a levelStepCount b).val < k' := by
        rcases eq_or_ne b a with h1 | h1
        · rw [h1, swap_apply_left]; omega
        rcases eq_or_ne b levelStepCount with h2 | h2
        · rw [h2, swap_apply_right]; omega
        · rw [swap_apply_of_ne_of_ne h1 h2]; exact hb
      simp [hb, hsb]
    · have h1 : b ≠ a := by rintro rfl; omega
      have h2 : b ≠ levelStepCount := by rintro rfl; omega
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsub : partialRowReplacementMatrix r (π * swap a levelStepCount) k = (M.updateRow a x).submatrix (swap a levelStepCount) id := by
    ext b j
    simp only [partialRowReplacementMatrix, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id, Matrix.updateRow_apply]
    rcases eq_or_ne b levelStepCount with rfl | hbAux3
    · simp [hKLe, hx]
    rcases eq_or_ne b a with rfl | hba
    · have hbv : b.val < k := by
        have : b.val ≠ k := fun e => hbAux3 (Fin.ext (e.trans hKLe.symm))
        omega
      simp [hbv, hM, partialRowReplacementMatrix, Ne.symm hbAux3, hKLe]
    · have hbv : b.val ≠ k := fun e => hbAux3 (Fin.ext (e.trans hKLe.symm))
      rw [swap_apply_of_ne_of_ne hba hbAux3]
      simp only [hba, ite_false, hM, partialRowReplacementMatrix, Matrix.of_apply]
      by_cases hb : b.val < k
      · simp [hb, show b.val < k + 1 by omega]
      · simp [hb, show ¬ b.val < k + 1 by omega]
  refine ⟨π * swap a levelStepCount, fun k' hk' => ?_⟩
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · rw [hsub]
    exact det_submatrix_perm_ne_zero _ (by rw [hDetAux4]; exact mul_ne_zero hca hMBound)
  · rw [hswap k' hlt]
    exact det_submatrix_perm_ne_zero _ (h k' hlt)

theorem exists_perm_nonzero_leading_minors (r : Fin s → Fin s → K) (hr : (Matrix.of r).det ≠ 0) :
    ∃ π : Perm (Fin s), ∀ k, (partialRowReplacementMatrix r π k).det ≠ 0 := by
  have key : ∀ m ≤ s, ∃ π : Perm (Fin s), ∀ k', s - m ≤ k' → (partialRowReplacementMatrix r π k').det ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, fun k' hk' => ?_⟩
      have hr' : partialRowReplacementMatrix r 1 k' = Matrix.of r := by
        ext b j
        have := b.isLt
        simp [partialRowReplacementMatrix, show b.val < k' by omega]
      rw [hr']
      exact hr
    | succ m ih =>
      intro hm
      obtain ⟨π, hπ⟩ := ih (by omega)
      exact exists_perm_extend_nonzero_minors r π (k := s - (m + 1)) (by omega) fun k' hk' => hπ k' (by omega)
  obtain ⟨π, hπ⟩ := key s le_rfl
  exact ⟨π, fun k => hπ k (by omega)⟩

end Pivot

section Frames
variable {s : ℕ} {CellAssignment : Type}

def truncateFrame (k : ℕ) (β : Fin s → Option CellAssignment) : Fin s → Option CellAssignment := fun i => if i.val < k then β i else none

def frameSupportLength (β : Fin s → Option CellAssignment) : ℕ :=
  (Finset.univ.filter fun i => (β i).isSome).sup fun i => i.val + 1

def lastFilledSlot (hs : 0 < s) (β : Fin s → Option CellAssignment) : Fin s :=
  ⟨frameSupportLength β - 1, by
    have : frameSupportLength β ≤ s := Finset.sup_le fun i _ => i.isLt
    omega⟩

theorem eq_none_of_length_le {β : Fin s → Option CellAssignment} {i : Fin s} (h : frameSupportLength β ≤ i.val) : β i = none := by
  by_contra hNonzero
  have : i.val + 1 ≤ frameSupportLength β :=
    Finset.le_sup (f := fun i : Fin s => i.val + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hNonzero⟩)
  omega

theorem lastFilledSlot_ne_none (hs : 0 < s) {β : Fin s → Option CellAssignment} (h : ∃ i, β i ≠ none) :
    β (lastFilledSlot hs β) ≠ none := by
  obtain ⟨i, hi⟩ := h
  have hNonzero : (Finset.univ.filter fun i => (β i).isSome).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hi⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ hNonzero fun i : Fin s => i.val + 1
  have hlj : lastFilledSlot hs β = j := Fin.ext (by simp [lastFilledSlot, frameSupportLength, hjs])
  rw [hlj]
  exact Option.isSome_iff_ne_none.1 (Finset.mem_filter.1 hj).2

theorem truncate_update_lastFilledSlot (hs : 0 < s) (β : Fin s → Option CellAssignment) (k : ℕ) :
    truncateFrame k (Function.update β (lastFilledSlot hs β) none) = truncateFrame (min k (lastFilledSlot hs β).val) β := by
  funext i
  simp only [truncateFrame]
  by_cases hi : i = lastFilledSlot hs β
  · subst hi
    simp
  rw [Function.update_of_ne hi]
  have hWitness : i.val ≠ (lastFilledSlot hs β).val := fun e => hi (Fin.ext e)
  have hp : (lastFilledSlot hs β).val = frameSupportLength β - 1 := rfl
  by_cases hlt : i.val < (lastFilledSlot hs β).val
  · by_cases hk : i.val < k
    · simp [hk, show i.val < min k (lastFilledSlot hs β).val by omega]
    · simp [hk, show ¬ i.val < min k (lastFilledSlot hs β).val by omega]
  · have hnone : β i = none := eq_none_of_length_le (by omega)
    simp [hnone, show ¬ i.val < min k (lastFilledSlot hs β).val by omega]

theorem truncate_of_le {k : ℕ} (hk : s ≤ k) (β : Fin s → Option CellAssignment) : truncateFrame k β = β := by
  funext i
  simp [truncateFrame, show i.val < k by have := i.isLt; omega]

variable {K : IntermediateFunctionField s}

theorem cellEvaluation_update_none (v : CellAssignment → K) (β : Fin s → Option CellAssignment) (p : Fin s) :
    cellEvaluation v (Function.update β p none) = Function.update (cellEvaluation v β) p (coordinateVariable2 K p) := by
  funext i
  by_cases hi : i = p
  · subst hi
    simp [cellEvaluation]
  · simp [cellEvaluation, Function.update_of_ne hi]

theorem det_cellEvaluation_none (𝒟 : CoordinateDerivations K) (v : CellAssignment → K) : 𝒟.det (cellEvaluation v fun _ => none) = 1 := by
  have h : (Matrix.of fun a i => 𝒟.D i (cellEvaluation v (fun _ : Fin s => (none : Option CellAssignment)) a)) = 1 := by
    ext a i
    simp [cellEvaluation, 𝒟.coord, Matrix.one_apply, eq_comm]
  unfold CoordinateDerivations.det
  rw [h, Matrix.det_one]

theorem coordVar_hasSmallQuotient {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) (i : Fin s) : HasBoundedFractionRepresentation X b (coordinateVariable2 K i) := by
  have hXLe : ∀ r : ℝ, 1 ≤ r → (1 : ℝ) ≤ X * r := fun r hr => by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hcoe : ((integralClosureInclusion (MvPolynomial.X i) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
      algebraMap (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s) (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨integralClosureInclusion (MvPolynomial.X i), 1, ?_, ?_, ?_, ?_, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · simp
  · intro χ r hr hχ
    calc ‖χ (integralClosureInclusion (MvPolynomial.X i))‖ ≤ r := hχ i
      _ ≤ X * r := by
        have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
        nlinarith [mul_nonneg (sub_nonneg.2 hX2) (sub_nonneg.2 hr)]
      _ ≤ (X * r) ^ b := le_self_pow₀ (hXLe r hr) (by omega)
  · intro χ r hr _
    rw [map_one, norm_one]
    exact one_le_pow₀ (hXLe r hr)
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

end Frames

theorem det_update_mul_pderiv (hC : DerivationChainRule) {F : Type} [Field F] {s : ℕ} (D : Fin s → Derivation ℤ F F)
    (u : Fin s → F) (t : F) (p : Fin s) (P : MvPolynomial (Option (Fin s)) ℤ)
    (hP : aeval (fun o => o.elim t u) P = 0) :
    (Matrix.of fun a i => D i (Function.update u p t a)).det * aeval (fun o => o.elim t u) (pderiv none P) =
      -(aeval (fun o => o.elim t u) (pderiv (some p) P) * (Matrix.of fun a i => D i (u a)).det) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) F, M = Matrix.of fun a i => D i (u a) := ⟨_, rfl⟩
  have hAction4 : aeval (fun o => o.elim t u) (pderiv none P) • (fun i => D i t) =
      ∑ a, (-aeval (fun o => o.elim t u) (pderiv (some a) P)) • M a := by
    funext i
    have h := hC F (Option (Fin s)) (D i) (fun o => o.elim t u) P
    rw [hP, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination -h
  have hUpdate : (Matrix.of fun a i => D i (Function.update u p t a)) = M.updateRow p (fun i => D i t) := by
    ext a i
    by_cases ha : a = p
    · subst ha
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, ha, hM]
  have hsum := Matrix.det_updateRow_sum M p fun a => -aeval (fun o => o.elim t u) (pderiv (some a) P)
  rw [hUpdate, ← hM, mul_comm (Matrix.det _), ← Matrix.det_updateRow_smul, hAction4, hsum, smul_eq_mul]
  ring

theorem elimination_tree_of_small_relations (G : ℕ → ℕ) (hC : DerivationChainRule) (hE : BoundedRelationWithNonzeroPartials G) : BoundedMinorRelations G := by
  classical
  intro X b s CellAssignment _ _ Θ 𝒟 v hX hs hsb hΘ hdeg hWitness
  have hb1 : 1 ≤ b := by omega
  set S : Finset (Fin s → Option CellAssignment) :=
    Finset.univ.filter fun β => ∀ k, 𝒟.det (cellEvaluation v (truncateFrame k β)) ≠ 0 with hS
  have hmem : ∀ β, β ∈ S ↔ ∀ k, 𝒟.det (cellEvaluation v (truncateFrame k β)) ≠ 0 := fun β => by simp [hS]
  have hNoneMem2 : (fun _ => none) ∈ S := (hmem _).2 fun k => by
    have h0 : truncateFrame k (fun _ : Fin s => (none : Option CellAssignment)) = fun _ => none := by
      funext i
      simp [truncateFrame]
    rw [h0, det_cellEvaluation_none]
    exact one_ne_zero
  have hUpdateMem3 : ∀ β ∈ S, Function.update β (lastFilledSlot hs β) none ∈ S := fun β hβ => (hmem _).2 fun k => by
    rw [truncate_update_lastFilledSlot]
    exact (hmem β).1 hβ _
  have hDetNeZero12 : ∀ β ∈ S, 𝒟.det (cellEvaluation v β) ≠ 0 := fun β hβ => by
    have h := (hmem β).1 hβ s
    rwa [truncate_of_le le_rfl] at h
  let root : S := ⟨fun _ => none, hNoneMem2⟩
  let pos : S → Fin s := fun β => lastFilledSlot hs β.1
  let par : S → S := fun β => ⟨Function.update β.1 (lastFilledSlot hs β.1) none, hUpdateMem3 β.1 β.2⟩
  have hRatioBound : ∀ (β : S) (o : Option (Fin s)), HasBoundedFractionRepresentation X b (o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β.1)) := by
    intro β o
    rcases o with _ | i
    · exact coordVar_hasSmallQuotient hX hb1 _
    · show HasBoundedFractionRepresentation X b (cellEvaluation v β.1 i)
      unfold cellEvaluation
      rcases β.1 i with _ | σ
      · exact coordVar_hasSmallQuotient hX hb1 _
      · exact hWitness σ
  have hrel : ∀ β : S, ∃ P : MvPolynomial (Option (Fin s)) ℤ, Small2 X (G b) P ∧ (β ≠ root →
      aeval (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β.1)) P = 0 ∧
      aeval (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β.1)) (pderiv none P) ≠ 0 ∧
      aeval (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β.1)) (pderiv (some (pos β)) P) ≠ 0) := by
    intro β
    by_cases hβ : β = root
    · exact ⟨0, by simp [Small2, coeffNatAbsSum5], fun h => absurd hβ h⟩
    · have hInd2 : 𝒟.det (Function.update (cellEvaluation v β.1) (pos β) (coordinateVariable2 _ (pos β))) ≠ 0 := by
        rw [← cellEvaluation_update_none]
        exact hDetNeZero12 _ (par β).2
      obtain ⟨P, hPs, hP0, hPrimePowLe, hPp⟩ := hE X b s Θ 𝒟 (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β.1))
        (pos β) hX hsb hΘ hdeg (hRatioBound β) (hDetNeZero12 _ β.2) hInd2
      exact ⟨P, hPs, fun _ => ⟨hP0, hPrimePowLe, hPp⟩⟩
  choose P hPs hPEval using hrel
  refine ⟨S, root, par, pos, P, rfl, fun β => ⟨hDetNeZero12 _ β.2, hPs β⟩, fun β hβ => ?_, fun H hH => ?_⟩
  · obtain ⟨hP0, hPrimePowLe, hPp⟩ := hPEval β hβ
    have hNonzero : ∃ i, β.1 i ≠ none := by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      exact hβ (Subtype.ext (funext imported_bound_spec))
    refine ⟨lastFilledSlot_ne_none hs hNonzero, rfl, hP0, hPrimePowLe, hPp, ?_⟩
    have h := det_update_mul_pderiv hC 𝒟.D (cellEvaluation v β.1) (coordinateVariable2 _ (pos β)) (pos β) (P β) hP0
    rw [← cellEvaluation_update_none] at h
    exact h
  · obtain ⟨π, hπ⟩ := exists_perm_nonzero_leading_minors (fun a i => 𝒟.D i (v (H a))) hH
    refine ⟨π, (hmem _).2 fun k => ?_⟩
    have hm : (Matrix.of fun a i => 𝒟.D i (cellEvaluation v (truncateFrame k fun a => some (H (π a))) a)) =
        partialRowReplacementMatrix (fun a i => 𝒟.D i (v (H a))) π k := by
      ext a i
      by_cases ha : a.val < k
      · simp [partialRowReplacementMatrix, truncateFrame, cellEvaluation, ha]
      · simp [partialRowReplacementMatrix, truncateFrame, cellEvaluation, ha, 𝒟.coord, Pi.single_apply]
    unfold CoordinateDerivations.det
    rw [hm]
    exact hπ k

theorem exchange_tree_of_mixed_determinants : MinorRelationsOfNonzeroPartials := by
  rintro hC ⟨G₀, hG₀⟩
  exact ⟨G₀, fun G hG hle => elimination_tree_of_small_relations G hC (hG₀ G hG hle)⟩

end ArithmeticCore.UniformSelection.PolyNorms
