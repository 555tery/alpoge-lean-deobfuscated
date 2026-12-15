/- Reading edition
Transfers a general error-parameterized inequality to a restricted family of system frames
by specializing the hypothesis to frames satisfying coordinate restrictions.
-/

import P.Arithmetic.F.FrameReductionForTangentHeights
import P.Vojta.P.PlaceSpecializationRelation

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open HeightFunctions StatementData NumberField Height MvPolynomial Module V V.CenteredGaussianCombinations V.CenteredGaussianCombinations.Frames2

theorem frame_bound_of_general_bound : frameBoundFromPairBound := by
  intro 𝒟 err hPartition4 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := hPartition4 M.P
    {k : S.Frame // (∀ i, coordinateTuple M k i ≠ 0) ∧ M.P.logJacobian2 (coordinateTuple M k) ≠ 0} (fun k => coordinateTuple M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shiftDerivation p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (coordinateTuple M p.1 p.2)⁻¹), fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d hd
  refine ⟨C, ?_⟩
  intro F _ _ hDetNe6 x v z hx _ hG hq hX a b ha hb
  have hXSpec : ∀ l, HasComplexValue z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have hPMem : ∀ j l, M.P.shiftDerivation j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shiftDerivation p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (coordinateTuple M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (coordinateTuple M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have hDerivative : ∀ j l, HasComplexValue z (M.P.shiftDerivation j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, hPMem j l⟩) = v (M.free j).1 := by
      refine tangent_vector_eq_of_pderiv_eq_zero S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, hPMem j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, hPMem j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have hWitness := HasComplexValue.sum2 Finset.univ fun l =>
          (HasComplexValue.aeval hXSpec (pderiv l (S.ρ i))).mul (HasComplexValue.of_finite_step_set (z := z) ⟨_, hPMem j l⟩)
        rw [← derivation_aeval_eq_sum_pderiv6, M.zero i, map_zero] at hWitness
        rw [← hWitness.projector_eq_zero_of_radius_lt]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨hPMem j l, congrFun hw l⟩
  have hU : ∀ k i, HasComplexValue z (coordinateTuple M k i) (S.frameRatio2 lead x k (M.free i)) := by
    intro k i
    simp only [coordinateTuple, System.frameRatio2, div_eq_mul_inv]
    exact ((hXSpec _).mul ((hXSpec _).inv2 (hinv _))).add (HasComplexValue.natCast _)
  have hLeadSpec : ∀ k, HasComplexValue z (M.P.logJacobian2 (coordinateTuple M k)) (S.frameLogJacobian lead x v k) := by
    intro k
    have h := HasComplexValue.det (z := z) (M := Matrix.of fun i j => M.P.shiftDerivation j (coordinateTuple M k i) / coordinateTuple M k i)
      fun i j => log_deriv_quotient_add_nat (M.P.shiftDerivation j) (k.2.2 (M.free i) : ℕ) (hXSpec _) (hXSpec _) (hinv _) (hDerivative j _)
        (hDerivative j _) (hUinv k i)
    refine h.congr_value ?_
    rw [System.frameLogJacobian, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have hNonzeroImp : ∀ k, (S.frameLogJacobian lead x v k ≠ 0 ∧ ∀ t, S.frameRatio2 lead x k t ≠ 0) →
      (∀ i, coordinateTuple M k i ≠ 0) ∧ M.P.logJacobian2 (coordinateTuple M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.projector_eq_zero_of_radius_lt
    · have h := hLeadSpec k
      rw [h0] at h
      exact h.projector_eq_zero_of_radius_lt
  have key := hC F hDetNe6 z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, hNonzeroImp _ (ha w)⟩) (fun w => ⟨b w, hNonzeroImp _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold placeLogSum
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(hLeadSpec (a w)).val_eq_measure]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.frameRatio2 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (coordinateTuple M (b w) i)) ≠ 1 := by
      have hWitness : ∀ i, z.val (coordinateTuple M (b w) i) = S.frameRatio2 lead x (b w) (M.free i) := fun i => (hU (b w) i).val_eq_measure
      simp only [hWitness]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(hLeadSpec (b w)).val_eq_measure]
    by_cases h : ∃ t, w (S.frameRatio2 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end ArithmeticCore.WeightedCopyFamily
