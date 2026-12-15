/- Reading edition
Shows that in a Galois-orthonormal subspace one can find a hyperplane and then a nonzero
vector whose log covolume is within ε of the average, by iterated codimension-one
interpolation.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.VectorNearAverage

open ArithmeticCore.ValuedFunctionFields IntermediateField Module
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem base_proof_mem (W : Submodule Ω V) (i : Fin (finrank Ω W)) : base_proof W i ∈ W := by
  unfold base_proof
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem congr_of_eqOn {ν ν' : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V}
    (h : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : avgLogCovolume ν W = avgLogCovolume ν' W := by
  unfold avgLogCovolume
  refine congrArg _ (funext fun b => congrArg size2 ?_)
  unfold determinantNorm
  refine iInf_congr fun g => Finset.prod_congr rfl fun i _ => h b _ ?_
  exact W.sum_mem fun j _ => W.smul_mem _ (base_proof_mem W j)

theorem finrank_map_mkQ_add_finrank {H U : Submodule Ω V} (hEntropyBound : H ≤ U) [FiniteDimensional Ω U] :
    finrank Ω (U.map H.mkQ) + finrank Ω H = finrank Ω U := by
  have h := LinearMap.finrank_range_add_finrank_ker (H.mkQ.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe hEntropyBound).finrank_eq]

theorem exists_submodule_finrank_pred (W : Submodule Ω V) {m : ℕ} (hW : finrank Ω W = m + 1) :
    ∃ H ≤ W, finrank Ω H = m := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hW
  let e := finBasisOfFinrankEq Ω W hW
  refine ⟨Submodule.span Ω (Set.range fun i : Fin m => (e i.castSucc : V)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (e _).2
  · rw [finrank_span_eq_card, Fintype.card_fin]
    exact (e.linearIndependent.comp _ (Fin.castSucc_injective m)).map' W.subtype W.ker_subtype

theorem exists_intermediate_submodule_slope (hB : FunctionFieldBase L t) (hSub : AdelicSubspaceRestricts) (hCardIter : AdelicDegreeOfLine) (hQuot : AdelicDegreeOfImage) (hTwoBound : RankTwoVectorNearAverage)
    {ν : NormalizedPlace L t → V → ℝ≥0} {H W : Submodule Ω V} (hW : HasGaloisOrthonormalBasis ν W) (hHMem2 : H ≤ W) {m : ℕ}
    (hH : finrank Ω H = m) (hWr : finrank Ω W = m + 2) {η : ℝ} (hη : 0 < η) :
    ∃ G, H ≤ G ∧ G ≤ W ∧ finrank Ω G = m + 1 ∧ (avgLogCovolume ν H + avgLogCovolume ν W) / 2 - η ≤ avgLogCovolume ν G := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
  let f := H.mkQ
  have hkf : LinearMap.ker f = H := Submodule.ker_mkQ H
  obtain ⟨hQa, hQe⟩ := hQuot L Ω t hB V (V ⧸ H) V ν f W hW
  have hkPowLeTwoH : W ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHMem2
  rw [hkPowLeTwoH] at hQe
  have h2 : finrank Ω (W.map f) = 2 := by
    have h := finrank_map_mkQ_add_finrank hHMem2
    change finrank Ω (W.map f) + finrank Ω H = finrank Ω W at h
    omega
  obtain ⟨y, hy, hy0, hyStep⟩ :=
    hTwoBound L Ω t hB (V ⧸ H) V V (fun b => quotientNorm2 (ν b) f W) (W.map f) η hQa h2 hη
  obtain ⟨-, general_type_specialization_of_inputs⟩ := hCardIter L Ω t hB (V ⧸ H) V V (fun b => quotientNorm2 (ν b) f W) (W.map f) y hQa hy hy0
  let G := W ⊓ (Ω ∙ y).comap f
  have hGinW : G ≤ W := inf_le_left
  have hHG : H ≤ G := le_inf hHMem2 fun x hx => by
    show f x ∈ Ω ∙ y
    rw [LinearMap.mem_ker.mp (hkf.symm ▸ hx : x ∈ LinearMap.ker f)]
    exact Submodule.zero_mem _
  have hAux7 : HasGaloisOrthonormalBasis ν G := hSub L Ω t hB V V V ν W G hW hGinW
  have hMapG : G.map f = Ω ∙ y := by
    refine le_antisymm ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, ⟨hx, show f x ∈ Ω ∙ y by rw [hxy]; exact Submodule.mem_span_singleton_self y⟩, hxy⟩
  have hGrowth5 : G ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHG
  obtain ⟨-, hGDivE⟩ := hQuot L Ω t hB V (V ⧸ H) V ν f G hAux7
  rw [hGrowth5, hMapG] at hGDivE
  have hcong : avgLogCovolume (fun b => quotientNorm2 (ν b) f G) (Ω ∙ y) = avgLogCovolume (fun b => quotientNorm2 (ν b) f W) (Ω ∙ y) := by
    refine congr_of_eqOn fun b z hz => ?_
    unfold quotientNorm2
    congr 1
    ext s
    constructor
    · rintro ⟨v, hWitness, hfv, hs⟩
      exact ⟨v, hGinW hWitness, hfv, hs⟩
    · rintro ⟨v, hWitness, hfv, hs⟩
      exact ⟨v, ⟨hWitness, show f v ∈ Ω ∙ y by rw [hfv]; exact hz⟩, hfv, hs⟩
  have : FiniteDimensional Ω G := Submodule.finiteDimensional_of_le hGinW
  have hGBound3 := finrank_map_mkQ_add_finrank hHG
  change finrank Ω (G.map f) + finrank Ω H = finrank Ω G at hGBound3
  rw [hMapG, finrank_span_singleton hy0] at hGBound3
  refine ⟨G, hHG, hGinW, by omega, ?_⟩
  linarith

theorem exists_hyperplane_avg_covolume_bound (hB : FunctionFieldBase L t) (hSub : AdelicSubspaceRestricts) (hCardIter : AdelicDegreeOfLine) (hQuot : AdelicDegreeOfImage)
    (hBAux : ExistsSlopeBound) (hTwoBound : RankTwoVectorNearAverage) (ν : NormalizedPlace L t → V → ℝ≥0) (m : ℕ) :
    ∀ W : Submodule Ω V, HasGaloisOrthonormalBasis ν W → finrank Ω W = m + 2 → ∀ ε : ℝ, 0 < ε →
      ∃ H ≤ W, finrank Ω H = m + 1 ∧ ((m : ℝ) + 1) * avgLogCovolume ν W ≤ ((m : ℝ) + 2) * avgLogCovolume ν H + ε := by
  induction m with
  | zero =>
    intro W hW hWr ε hε
    obtain ⟨v, hWitness, hNz2, hMulAux⟩ := hTwoBound L Ω t hB V V V ν W (ε / 2) hW hWr (half_pos hε)
    obtain ⟨-, hEvalEq⟩ := hCardIter L Ω t hB V V V ν W v hW hWitness hNz2
    refine ⟨Ω ∙ v, (Submodule.span_singleton_le_iff_mem _ _).mpr hWitness, finrank_span_singleton hNz2, ?_⟩
    rw [hEvalEq]
    push_cast
    linarith
  | succ m ih =>
    intro W hW hWr ε hε
    obtain ⟨a, ha⟩ := hBAux L Ω t hB V V V ν W hW
    let S : Set ℝ := {x | ∃ U ≤ W, finrank Ω U = m + 2 ∧ avgLogCovolume ν U = x}
    have hSNe : S.Nonempty := by
      obtain ⟨U, hU, hUAux2⟩ := exists_submodule_finrank_pred W (m := m + 2) (by rw [hWr])
      exact ⟨_, U, hU, hUAux2, rfl⟩
    have hBddAbove3 : BddAbove S := by
      refine ⟨avgLogCovolume ν W + a, ?_⟩
      rintro _ ⟨U, hU, hUAux2, rfl⟩
      have h1 := ha U hU
      have h2 : ((finrank Ω W : ℝ) - finrank Ω U) = 1 := by rw [hUAux2, hWr]; push_cast; ring
      rw [h2, mul_one] at h1
      linarith
    have hk : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    let δ : ℝ := ε / (8 * ((m : ℝ) + 2))
    have hδ : 0 < δ := by positivity
    have hDelta15 : ((m : ℝ) + 2) * δ = ε / 8 := by
      simp only [δ]
      field_simp
    obtain ⟨_, ⟨F, hPartition, hFApplied, rfl⟩, hF⟩ := exists_lt_of_lt_csSup hSNe (sub_lt_self (sSup S) hδ)
    obtain ⟨H, hDivAux, hHBound, hHAux⟩ :=
      ih F (hSub L Ω t hB V V V ν W F hW hPartition) hFApplied (ε / 2) (half_pos hε)
    obtain ⟨G, -, hGinW, hGBound3, hG2⟩ :=
      exists_intermediate_submodule_slope hB hSub hCardIter hQuot hTwoBound hW (hDivAux.trans hPartition) hHBound hWr hδ
    have hGAux3 : avgLogCovolume ν G ≤ sSup S := le_csSup hBddAbove3 ⟨G, hGinW, hGBound3, rfl⟩
    refine ⟨F, hPartition, hFApplied, ?_⟩
    have h1 : avgLogCovolume ν W ≤ 2 * avgLogCovolume ν F + 4 * δ - avgLogCovolume ν H := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    push_cast
    linarith

theorem exists_vector_near_average (hB : FunctionFieldBase L t) (hSub : AdelicSubspaceRestricts) (hCardIter : AdelicDegreeOfLine) (hQuot : AdelicDegreeOfImage)
    (hBAux : ExistsSlopeBound) (hTwoBound : RankTwoVectorNearAverage) (ν : NormalizedPlace L t → V → ℝ≥0) (n : ℕ) :
    ∀ W : Submodule Ω V, HasGaloisOrthonormalBasis ν W → finrank Ω W = n + 1 → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ W, v ≠ 0 ∧ avgLogCovolume ν W / ((n : ℝ) + 1) - ε ≤ vectorDegree ν v := by
  induction n with
  | zero =>
    intro W hW hWr ε hε
    have hNonzero : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hWr
      omega
    obtain ⟨v, hWitness, hNz2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
    have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
    have hW2 : Ω ∙ v = W := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hWitness) (by rw [finrank_span_singleton hNz2, hWr])
    obtain ⟨-, hEvalEq⟩ := hCardIter L Ω t hB V V V ν W v hW hWitness hNz2
    refine ⟨v, hWitness, hNz2, ?_⟩
    rw [← hEvalEq, hW2]
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  | succ n ih =>
    intro W hW hWr ε hε
    obtain ⟨H, hHMem2, hHBound, hHAux⟩ :=
      exists_hyperplane_avg_covolume_bound hB hSub hCardIter hQuot hBAux hTwoBound ν n W hW hWr (ε / 2) (half_pos hε)
    obtain ⟨v, hWitness, hNz2, hMulAux⟩ :=
      ih H (hSub L Ω t hB V V V ν W H hW hHMem2) hHBound (ε / 2) (half_pos hε)
    refine ⟨v, hHMem2 hWitness, hNz2, ?_⟩
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hpq : 1 ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) := by nlinarith
    have key : avgLogCovolume ν W / ((n : ℝ) + 1 + 1) - avgLogCovolume ν H / ((n : ℝ) + 1) ≤ ε / 2 := by
      rw [div_sub_div _ _ hq.ne' hp.ne', div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    linarith

end ArithmeticCore.ValuedFunctionFields.VectorNearAverage

namespace ArithmeticCore.ValuedFunctionFields

open Module

theorem vector_near_average_step : VectorNearAverageStep := by
  intro _ _ hSub _ hCardIter hQuot hBAux _ hTwoBound L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ ν W ε hW hWNeZero hε
  have hW' := hW
  obtain ⟨-, N, r, e, he, -⟩ := hW'
  have : FiniteDimensional Ω W := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hpos : 0 < finrank Ω W := by
    rw [pos_iff_ne_zero]
    intro h
    exact hWNeZero (Submodule.finrank_eq_zero.mp h)
  obtain ⟨n, hn⟩ : ∃ n, finrank Ω W = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨v, hWitness, hNz2, hMulAux⟩ :=
    VectorNearAverage.exists_vector_near_average hB hSub hCardIter hQuot hBAux hTwoBound ν n W hW hn ε hε
  refine ⟨v, hWitness, hNz2, ?_⟩
  rw [hn]
  push_cast
  exact hMulAux

end ArithmeticCore.ValuedFunctionFields
