/- Reading edition
Establishes coordinate and block identities for submodules and proves invariance, block
additivity, composition bounds and scaling formulas for τ under integer matrix actions.
-/

module

public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
public import P.Auxiliary.C.ConeBoundsAndFiniteWitnesses

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section GroupAction2
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem arithmeticAction_apply (t : Matrix κ ι R) (x : ι → W) (k : κ) : act2 W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem arithmeticAction_mul_apply (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : act2 W (s * t) x = act2 W s (act2 W t x) := by
  ext m
  simp only [arithmeticAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem arithmeticAction_equivMatrix2 (e : ι ≃ κ) (x : ι → W) : act2 W (equivMatrix R e) x = x ∘ e.symm := by
  ext k
  rw [arithmeticAction_apply, Finset.sum_eq_single (e.symm k)]
  · simp [equivMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [equivMatrix, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem arithmeticAction_fromBlocks (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    act2 W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (act2 W t (x ∘ .inl)) (act2 W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [arithmeticAction_apply]

theorem arithmeticAction_fstProjection (x : ι ⊕ κ → W) : act2 W (intMatrixCast R (projLeft ι κ)) x = x ∘ .inl := by
  ext i
  rw [arithmeticAction_apply, Finset.sum_eq_single (.inl i)]
  · simp [projLeft]
  · intro j _ hj
    simp [projLeft, hj]
  · simp

omit [Fintype ι] in
theorem arithmeticAction_sndInclusion (x : κ → W) : act2 W (intMatrixCast R (inclRight ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [arithmeticAction_apply, inclRight]
  · rw [arithmeticAction_apply, Finset.sum_eq_single k]
    · simp [inclRight]
    · intro j _ hj
      simp [inclRight, hj.symm]
    · simp
end GroupAction2

omit [Fintype ι] in
theorem sub_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem mem_map2 {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, act2 A.M.W t x = y := Submodule.mem_map

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (perm_matrix e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [mem_map2]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [arithmeticAction_equivMatrix2]
    convert hx using 1
    ext i; simp
  · rw [arithmeticAction_equivMatrix2]
    ext k; simp

theorem mem_blockSum {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (blockSum2 S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_flat {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← arithmeticAction_sndInclusion (R := ℚ)]; rfl

theorem mem_fstProjection {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (sharp_inequalities_and_all_degrees S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [mem_map2]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [arithmeticAction_fstProjection, Sum.elim_comp_inl_inr]
  · rw [arithmeticAction_fstProjection]; rfl

omit [Fintype κ] in
theorem mem_iInf_iff [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem mem_sigmaTensor_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (LocalModels.productSub U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [LocalModels.productSub, mem_iInf_iff]
  refine forall_congr' fun j => ?_
  have : act2 A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (arithmeticAction_apply _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem perm_matrix_refl (S : A.M.Sub ι) : perm_matrix (.refl ι) S = S := sub_ext fun _ => mem_reindex

theorem perm_matrix_trans (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : perm_matrix f (perm_matrix e S) = perm_matrix (e.trans f) S :=
  sub_ext fun _ => by simp only [mem_reindex]; rfl

theorem perm_matrix_sumCongr_directSum (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    perm_matrix (e.sumCongr f) (blockSum2 S S') = blockSum2 (perm_matrix e S) (perm_matrix f S') :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; rfl

theorem reindex_blockSum_comm (S : A.M.Sub ι) (S' : A.M.Sub κ) : perm_matrix (.sumComm ι κ) (blockSum2 S S') = blockSum2 S' S :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; exact and_comm

theorem reindex_blockSum_assoc (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    perm_matrix (.sumAssoc ι κ μ) (blockSum2 (blockSum2 S S') S'') = blockSum2 S (blockSum2 S' S'') :=
  sub_ext fun _ => by simp only [mem_reindex, mem_blockSum]; exact and_assoc

theorem reindex_empty_blockSum [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : perm_matrix (.emptySum ι κ) (blockSum2 S S') = S' :=
  sub_ext fun y => by
    simp only [mem_reindex, mem_blockSum]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem constPow_unit_eq (U : A.M.Sub Unit) : LocalModels.productSub (fun _ : Unit => U) = U :=
  sub_ext fun y => by rw [mem_sigmaTensor_iff]; exact ⟨fun h => h (), fun h _ => h⟩

theorem sigmaTensor_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    LocalModels.productSub (Sum.elim U U') = blockSum2 (LocalModels.productSub U) (LocalModels.productSub U') :=
  sub_ext fun y => by simp only [mem_sigmaTensor_iff, mem_blockSum, Sum.forall]; rfl

theorem int_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : commutant_bound_of_pow_sub (s * t) S =
    commutant_bound_of_pow_sub s (commutant_bound_of_pow_sub t S) := by
  have h : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine sub_ext fun y => ?_
  simp only [mem_map2, h, arithmeticAction_mul_apply]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem int_image_one [DecidableEq ι] (S : A.M.Sub ι) : commutant_bound_of_pow_sub (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : act2 A.M.W (intMatrixCast ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [arithmeticAction_apply, Matrix.one_apply]
  exact sub_ext fun y => by simp only [mem_map2, h, exists_eq_right]

theorem int_image_smul_of_ne_zero {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    commutant_bound_of_pow_sub (q • t) S = commutant_bound_of_pow_sub t S := by
  have h (x : ι → A.M.W) : act2 A.M.W (intMatrixCast ℚ (q • t)) x = act2 A.M.W (intMatrixCast ℚ t) ((q : ℚ) • x) := by
    ext k; simp [arithmeticAction_apply, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine sub_ext fun y => ?_
  simp only [mem_map2, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem int_image_reindex_rows (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    commutant_bound_of_pow_sub (t.submatrix f.symm id) S = perm_matrix f (commutant_bound_of_pow_sub t S) := by
  refine sub_ext fun y => ?_
  rw [mem_reindex, mem_map2, mem_map2]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change act2 A.M.W (intMatrixCast ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem map_blockDiagonal_directSum (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    commutant_bound_of_pow_sub (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = blockSum2 (commutant_bound_of_pow_sub t S)
        (commutant_bound_of_pow_sub t' S') := by
  have h : intMatrixCast ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine sub_ext fun y => ?_
  simp only [mem_map2, mem_blockSum, h, arithmeticAction_fromBlocks]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem fst_projection_shuffle_blockSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    sharp_inequalities_and_all_degrees (perm_matrix (.sumSumSumComm ι κ ι' κ') (blockSum2 X Y)) =
        blockSum2 (sharp_inequalities_and_all_degrees X) (sharp_inequalities_and_all_degrees Y) := by
  refine sub_ext fun y => ?_
  simp only [mem_fstProjection, mem_reindex, mem_blockSum]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem flat_shuffle_blockSum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (perm_matrix (.sumSumSumComm ι κ ι' κ') (blockSum2 X Y)) = blockSum2 (flat X) (flat Y) := by
  refine sub_ext fun y => ?_
  simp only [mem_flat, mem_reindex, mem_blockSum]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem blockSum_eq_inf_comap (S : A.M.Sub ι) (S' : A.M.Sub κ) : blockSum2 S S' =
    S.comap2 (intMatrixCast ℚ (projLeft ι κ)) ⊓ S'.comap2 (intMatrixCast ℚ (projLeft κ ι) * equivMatrix ℚ (.sumComm ι κ)) := by
  refine sub_ext fun y => ?_
  change _ ↔ act2 A.M.W _ y ∈ S.1 ∧ act2 A.M.W _ y ∈ S'.1
  rw [arithmeticAction_mul_apply, arithmeticAction_equivMatrix2, arithmeticAction_fstProjection, arithmeticAction_fstProjection]
  rfl

theorem app_blockSum (φ : A.M.toSubmoduleModel.Hom A.M.toSubmoduleModel) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (blockSum2 S S') = blockSum2 (φ.app ι S) (φ.app κ S') := by
  rw [blockSum_eq_inf_comap, blockSum_eq_inf_comap, map_inf, φ.comapComm, φ.comapComm]

theorem tau_nonneg (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) : 0 ≤ A.tau2 t S := by
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated t h)]; exact ENNReal.toReal_nonneg

theorem tau_act (g : finiteRenamingGroup CoordSlot) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tau2 t ((A.act.hom g).app ι S) = A.tau2 t S := by
  simp only [tau2, localDefect_eq_toReal, extendedLocalDefect_renaming]

theorem tau_reindex (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.tau2 (t.submatrix f.symm e.symm) (perm_matrix e S) = A.tau2 t S := by
  simp only [tau2, localDefect_eq_toReal, extendedLocalDefect_reindex]

theorem tau_fromBlocks (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.Generated S)
    (h' : A.Generated S') : A.tau2 (Matrix.fromBlocks t 0 0 t') (blockSum2 S S') = A.tau2 t S + A.tau2 t' S' := by
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ (generated_direct_sum h h')),
      tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h), tau_eq_toReal_extendedTau
      (matrix_cost_ne_top_of_generated _ h'),
    ← ENNReal.toReal_add (matrix_cost_ne_top_of_generated _ h) (matrix_cost_ne_top_of_generated _ h')]
  simp only [globalMapDefect, extendedLocalDefect_blockDiagonal, mul_add, ENNReal.tsum_add]

theorem tau_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) :
    A.tau2 (s * t) S ≤ A.tau2 s (commutant_bound_of_pow_sub t S) + A.tau2 t S := by
  have h' : A.Generated (commutant_bound_of_pow_sub t S) := generated_map _ h
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h), tau_eq_toReal_extendedTau
      (matrix_cost_ne_top_of_generated _ h), tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h'),
    ← ENNReal.toReal_add (matrix_cost_ne_top_of_generated _ h') (matrix_cost_ne_top_of_generated _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨matrix_cost_ne_top_of_generated _ h', matrix_cost_ne_top_of_generated _ h⟩) ?_
  simp only [globalMapDefect, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact extendedLocalDefect_mul_le ℓ s t S

theorem dim_commutant {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    FiniteRankModel.size2 (commutant_bound_of_pow_sub t S) = FiniteRankModel.size2 S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      FiniteRankModel.size2 (commutant_bound_of_pow_sub t S) ≤ FiniteRankModel.size2 S := by
    rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hDetNeZero : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact hv (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : commutant_bound_of_pow_sub ((t.conjTranspose * t).adjugate * t.conjTranspose) (commutant_bound_of_pow_sub t S) = S := by
    rw [← int_image_mul, Matrix.mul_assoc, Matrix.adjugate_mul, int_image_smul_of_ne_zero hDetNeZero, int_image_one]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (commutant_bound_of_pow_sub t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem tau_smul {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.Generated S) : A.tau2 ((q : ℤ) • t) S = A.tau2 t S + FiniteRankModel.size2 S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ FiniteRankModel.size2 S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [tau_eq_toReal_extendedTau (matrix_cost_ne_top_of_generated _ h), tau_eq_toReal_extendedTau
      (matrix_cost_ne_top_of_generated _ h), extendedTau_smul hq', dim_commutant ht,
    ENNReal.toReal_add (matrix_cost_ne_top_of_generated _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end AuxiliaryTheory.GeneratedSubmoduleCone
