/- Reading edition
Constructs successive minima by minimizing the twisted norm outside recursively generated
subspaces, using finiteness of bounded sets of admissible integral vectors.
-/

import P.ExplicitBounds.S.SubspaceTheoremReductionStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open _root_.NumberField Matrix Filter Topology

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem weighted_coord_le_weighted_infinite_norm (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ weightedInfiniteNorm A b z :=
  le_trans (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove i)
    (le_ciSup (f := fun w => ⨆ i, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Set.finite_range _).bddAbove w)

theorem exists_nonzero_single_mem_local_shift_point (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ j, Pi.single j c ∈ locallyAdmissibleVectors A a := by
  classical
  set N : ℕ := ∏ u ∈ A.T, Ideal.absNorm u.maximalIdeal.asIdeal
  have hNNeZero : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ =>
    fun h => u.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hValNLtOne : ∀ v ∈ A.T, v (N : K) < 1 := by
    intro v hWitness
    have hmem : (N : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
      obtain ⟨c, hc⟩ : Ideal.absNorm v.maximalIdeal.asIdeal ∣ N := Finset.dvd_prod_of_mem _ hWitness
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have h := (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v.maximalIdeal) (N : 𝓞 K)).2 hmem
    rwa [FinitePlace.norm_embedding_eq, map_natCast] at h
  have hP : ∀ v : FinitePlace K, 0 < placeNorm2 v := fun v => by
    unfold placeNorm2
    exact_mod_cast Nat.pos_of_ne_zero fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp
        h)
  have hEventuallyFinBound : ∀ᶠ e in atTop, ∀ v ∈ A.T, ∀ i j,
      v (A.fin v i j) * v (N : K) ^ e < placeNorm2 v ^ (-(a v i : ℤ)) := by
    rw [eventually_all_finset]
    intro v hWitness
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have ht : Tendsto (fun e : ℕ => v (A.fin v i j) * v (N : K) ^ e) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v _) (hValNLtOne v hWitness)).const_mul
        (v (A.fin v i j))
    exact ht.eventually (gt_mem_nhds (zpow_pos (hP v) _))
  obtain ⟨e, he⟩ := hEventuallyFinBound.exists
  refine ⟨((N ^ e : ℕ) : K), Nat.cast_ne_zero.mpr (pow_ne_zero _ hNNeZero), fun j => ⟨?_, ?_⟩⟩
  · intro i
    rw [Pi.single_apply]
    split_ifs
    · exact isIntegral_natCast _
    · exact isIntegral_zero
  · intro v hWitness i
    have h1 : (A.fin v *ᵥ Pi.single j ((N ^ e : ℕ) : K)) i = A.fin v i j * (N : K) ^ e := by
      simp [Matrix.mulVec, dotProduct_single]
    rw [h1, map_mul, map_pow]
    exact (he v hWitness i j).le

theorem exists_local_shift_point_outside_subspace (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) : ∃ z ∈ locallyAdmissibleVectors A a, z ∉ W := by
  classical
  obtain ⟨c, hc, hCSpec⟩ := exists_nonzero_single_mem_local_shift_point A a
  have hj : ∃ j : Fin n, (Pi.single j (1 : K) : Fin n → K) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  obtain ⟨j, hj⟩ := hj
  refine ⟨Pi.single j c, hCSpec j, fun h => hj ?_⟩
  have h' : c • (Pi.single j (1 : K) : Fin n → K) ∈ W := by
    rwa [← Pi.single_smul, smul_eq_mul, mul_one]
  exact (Submodule.smul_mem_iff W hc).mp h'

theorem finite_local_shift_points_of_norm_le (A : LocalFormMatrices K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (B : ℝ) :
    {z | z ∈ locallyAdmissibleVectors A a ∧ weightedInfiniteNorm A b z ≤ B}.Finite := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  set c : InfinitePlace K → Fin n → ℝ := fun w j =>
    ∑ i, w ((A.inf w)⁻¹ j i) * (Real.exp (b w i) * B')
  have hc0 : ∀ w j, 0 ≤ c w j := fun w j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg w _) (mul_nonneg (Real.exp_pos _).le hB0)
  set D : ℝ := ∑ w, ∑ j, c w j
  have hCoordBound : ∀ z, weightedInfiniteNorm A b z ≤ B → ∀ w j, w (z j) ≤ c w j := by
    intro z hz w j
    have hM : IsUnit (A.inf w).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA w)
    have hz' : z = (A.inf w)⁻¹ *ᵥ (A.inf w *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
    have hi : ∀ i, w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * B' := by
      intro i
      have h1 := weighted_coord_le_weighted_infinite_norm A b z w i
      have h2 : w ((A.inf w *ᵥ z) i) =
          Real.exp (b w i) * (Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (h1.trans (hz.trans (le_max_left _ _))) (Real.exp_pos _).le
    have hCoordSumEq : z j = ∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i := by
      conv_lhs => rw [hz']
      rfl
    calc w (z j) = ‖w.embedding (∑ i, (A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [InfinitePlace.norm_embedding_eq, ← hCoordSumEq]
      _ ≤ ∑ i, ‖w.embedding ((A.inf w)⁻¹ j i * (A.inf w *ᵥ z) i)‖ := by
          rw [map_sum]
          exact norm_sum_le _ _
      _ = ∑ i, w ((A.inf w)⁻¹ j i) * w ((A.inf w *ᵥ z) i) := by
          simp only [map_mul, norm_mul, InfinitePlace.norm_embedding_eq]
      _ ≤ c w j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hi i) (apply_nonneg w _)
  refine (Set.Finite.pi (t := fun _ : Fin n =>
      {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ D})
      fun _ => Embeddings.finite_of_norm_le K ℂ D).subset ?_
  rintro z ⟨hZMem, hZBound⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro j
  refine ⟨hZMem.1 j, fun φ => ?_⟩
  rw [← InfinitePlace.apply]
  calc (InfinitePlace.mk φ) (z j) ≤ c (InfinitePlace.mk φ) j := hCoordBound z hZBound _ j
    _ ≤ ∑ j', c (InfinitePlace.mk φ) j' :=
        Finset.single_le_sum (fun j' _ => hc0 _ j') (Finset.mem_univ j)
    _ ≤ D := Finset.single_le_sum (f := fun w => ∑ j', c w j')
        (fun w _ => Finset.sum_nonneg fun j' _ => hc0 w j') (Finset.mem_univ _)

theorem exists_min_weighted_norm_outside_subspace (A : LocalFormMatrices K n) (hA : ∀ w, IsUnit (A.inf w))
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    {W : Submodule K (Fin n → K)} (hW : W ≠ ⊤) :
    ∃ y ∈ locallyAdmissibleVectors A a, y ∉ W ∧ ∀ z ∈ locallyAdmissibleVectors A a, z ∉ W →
        weightedInfiniteNorm A b y ≤ weightedInfiniteNorm A b z := by
  obtain ⟨z₀, hz₀, hZNotMem⟩ := exists_local_shift_point_outside_subspace A a hW
  have hfin : {z | (z ∈ locallyAdmissibleVectors A a ∧ z ∉ W) ∧ weightedInfiniteNorm A b z ≤ weightedInfiniteNorm A b z₀}.Finite :=
    (finite_local_shift_points_of_norm_le A hA a b (weightedInfiniteNorm A b z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hYNotMem⟩, hYLeZ⟩, hMin⟩ :=
    Set.exists_min_image _ (weightedInfiniteNorm A b) hfin ⟨z₀, ⟨hz₀, hZNotMem⟩, le_rfl⟩
  refine ⟨y, hy, hYNotMem, fun z hz hZNotMem2 => ?_⟩
  by_cases h : weightedInfiniteNorm A b z ≤ weightedInfiniteNorm A b z₀
  · exact hMin z ⟨⟨hz, hZNotMem2⟩, h⟩
  · exact hYLeZ.trans (not_le.mp h).le

def successiveSpan (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => successiveSpan g k ⊔ K ∙ g (successiveSpan g k)

omit [NumberField K] in
theorem finrank_successive_span (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (successiveSpan g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := finrank_successive_span g hg k (by omega)
    have hNonzero : successiveSpan g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ hNonzero
    have hy0 : g (successiveSpan g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : successiveSpan g k ⊓ K ∙ g (successiveSpan g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (successiveSpan g k) (K ∙ g (successiveSpan g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h

omit [NumberField K] in
theorem initial_span_eq_successive_span (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, spanFirstVectors (fun i : Fin n => g (successiveSpan g i.val)) k = successiveSpan g k
  | 0, _ => by simp [spanFirstVectors, successiveSpan]
  | k + 1, hk => by
    have ih := initial_span_eq_successive_span g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold spanFirstVectors at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl

theorem exists_successive_minima_family : SuccessiveMinimaExist2 := by
  intro n R K _ _ L T infData finData hF a b
  set A := LocalFormMatrices.ofLinearForms L T infData finData
  have hA : ∀ w, IsUnit (A.inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hex : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → ∃ y ∈ locallyAdmissibleVectors A a, y ∉ U ∧
      ∀ z ∈ locallyAdmissibleVectors A a, z ∉ U → weightedInfiniteNorm A b y ≤ weightedInfiniteNorm A b z :=
    fun U hU => exists_min_weighted_norm_outside_subspace A hA a b hU
  choose! g hgl hgU hRoot4 using hex
  set x : Fin n → Fin n → K := fun i => g (successiveSpan g i.val)
  have hrank := finrank_successive_span g hgU
  have hGAux := initial_span_eq_successive_span g
  have hNonzero : ∀ k < n, successiveSpan g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  refine ⟨x, fun k => weightedInfiniteNorm A b (x k), ?_, fun k => ?_⟩
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : successiveSpan g n = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank n le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin n | j.val < n} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← hGAux n le_rfl]
      rfl
    · simp
  · have hk := hNonzero k.val k.isLt
    refine ⟨hgl _ hk, rfl, fun z hz hzf => ?_⟩
    rw [hGAux k.val k.isLt.le] at hzf
    exact hRoot4 _ hk z hz hzf

end ArithBounds.SubspaceTheorem2
