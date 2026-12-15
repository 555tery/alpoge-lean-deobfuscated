/- Reading edition
Combines numerical complexity and weight estimates to establish the multipoint Witt
vanishing condition for the output bound of a forward step.
-/

import P.ExplicitBounds.P.ProductChainWeightAndGrowthBounds
import P.ExplicitBounds.M.MultiBlockFrobeniusRelations
import P.ExplicitBounds.W.WittVectorAndLatticeBoundInputs

open scoped BigOperators
noncomputable section

namespace ArithBounds.ProjectiveEstimates.CommonModelForValuationBounds
open ArithmeticCore AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

set_option maxHeartbeats 4000000 in
private theorem multipoint_vanishing_of_bounds {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (hIndexWeightEq : ∀ d N n k a a' κ E s offset9 : ℕ,
      offset9 ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + offset9 ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    EffectiveChain.multiPointWittVanishing G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨offset9, hOffsetLe4, hD⟩ :=
    ProjectiveEstimates.OrderedLevels.product_chain_weight_bound_quartic d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at hOffsetLe4
  have hk₀ := (hIndexWeightEq d N n k a a' κ E _ offset9 hOffsetLe4).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden hMon hsurj hτ hParam hBound hGamma hγ
    x hx
  obtain ⟨-, -, -, hkBound, -⟩ := witt_coordinate_results p K (m + 1)
  have hOneLeK : 1 ≤ k' := by omega
  have hkLeTarget : k ≤ k' := by omega
  have hOffsetLe4 : (offset9 : ℝ) ≤ k' := by exact_mod_cast (show offset9 ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have hTotalLeK : (d * (k + (E * N + κ * a' + k) + E) + offset9 : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + offset9 ≤ k' by omega)
  have hENonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have haNonneg : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have htNonneg : 0 ≤ t := (hTauNonneg (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold PeriodBounds.QuotientAndDeterminantSizeBounds.BoundedFrobeniusLiftReduction at hBound
  choose 𝒳 hXMem hXSpec2 hloc form hSumEq4 hSurjI hIdeal8 using hBound
  set τ' := fun q : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → CoordPolynomial K (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
      α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, wittFrobeniusSubstitution p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
        α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set baseSubmodule := relationSpace p K (m + 1) k' (EffectiveChain.MultiBlockRelations.liftedRelationFamily p K (m + 1) den num e u a E
      mon) with hNLeReal
  set Z := fun j => null p K (m + 1) k' (EffectiveChain.MultiBlockRelations.liftedRelationFamily p K
      (m + 1) den num e u a E mon) τ' γ U j with hDataZ
  have hx' : ∀ Q ∈ Z (d + 1), ev K
      (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) x Q = 0 := hx
  set frobLifts6 := fun i : Fin d => wittFrobeniusSubstitution p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with hCoeffBound2
  set frobLifts := fun i : Fin d => wittFrobeniusSubstitution p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with hFamilyAux
  set frobLifts5 := fun i : Fin d => wittFrobeniusSubstitution p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with hUEq3
  set frobLifts2 := fun i : Fin d => wittFrobeniusSubstitution p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with hFrame
  set ub := fun i : Fin d => wittFrobeniusSubstitution p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with hUpperBound7
  set frobLifts3 := fun i : Fin d => wittFrobeniusSubstitution p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
    (rename (fun l => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i (Sum.inl l))
        (map (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff2 K m) (den i))) with hDen2
  set frobLifts4 := fun i : Fin d => wittFrobeniusSubstitution p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
    (rename (fun s => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i (Sum.inl (e s)))
        (form i)) with hForm
  set P := fun i : Fin d => Construction6.renameWittVariables p K (m + 1)
      (EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have hUZeroEq : U 0 () = ∏ i, frobLifts5 i := by simp only [hU, hUEq3, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, frobLifts2 i) ^ Γ j := fun j => by
    simp only [hU, hFrame, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ) (i : Fin d),
      wittFrobeniusSubstitution p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
              (X (l, i)) ∈ weightAtMost p _ K 1 1 :=
    fun l i => PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_lift_variable_mem_weight_at_most m 1 (l, i) zero_le_one
  have hCoordProp : ∀ (l : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ) (i : Fin d),
      wittFrobeniusSubstitution p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
          α β μ × Fin d => m + 1) K (X (l, i)) ∈ weightAtMost p _ K τ'
              (τ l) :=
    fun l i => PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_lift_variable_mem_weight_at_most m τ' (l, i) (hTauNonneg l)
  have hDenWeightOne : ∀ i, frobLifts3 i ∈ weightAtMost p
      (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine Construction6.weightAtMost_mono6 ?_ (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_lift_mem_weight_of_vars_le m
      (rename (fun l => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i (Sum.inl l))
          (map (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff2 K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun l => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((PeriodBounds.QuotientAndDeterminantSizeBounds.total_degree_map_le
          (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff2 K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have hDenWeightTau : ∀ i, frobLifts3 i ∈ weightAtMost p
      (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine Construction6.weightAtMost_mono6 ?_ (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_lift_mem_weight_of_vars_le m
      (rename (fun l => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i (Sum.inl l))
          (map (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff2 K m) (den i))) τ' t htNonneg fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun l => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((PeriodBounds.QuotientAndDeterminantSizeBounds.total_degree_map_le
          (PeriodBounds.QuotientAndDeterminantSizeBounds.frobeniusConstantCoeff2 K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) htNonneg
  have hFormWeightOne : ∀ i, frobLifts4 i ∈ weightAtMost p
      (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine Construction6.weightAtMost_mono6 ?_ (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_lift_mem_weight_of_vars_le m
      (rename (fun s => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i (Sum.inl (e s))) (form i)) 1
          1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun s => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (hSurjI i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have hFormWeightTau : ∀ i, frobLifts4 i ∈ weightAtMost p
      (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine Construction6.weightAtMost_mono6 ?_ (PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_lift_mem_weight_of_vars_le m
      (rename (fun s => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i (Sum.inl (e s))) (form i))
          τ' t htNonneg fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun s => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (hSurjI i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) htNonneg
  have hR1 : ∀ i, frobLifts6 i - frobLifts i * frobLifts3 i ∈ baseSubmodule :=
      fun i => EffectiveChain.MultiBlockRelations.frobenius_ratio_relation_mem den num e u a E mon m k' hOneLeK i
  have hSubMem : ∀ i, frobLifts5 i - ub i ^ a * frobLifts6 i ^ E ∈ baseSubmodule :=
    fun i => EffectiveChain.MultiBlockRelations.frobenius_power_relation_mem den num e u a E mon m k' hOneLeK i
  have hPdeg : ∀ i (ω : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ weightAtMost p (fun _ : α ⊕ β => m + 1) K (ω ∘ EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i) c →
        P i A ∈ weightAtMost p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d =>
            m + 1) K ω c :=
    fun i => (hkBound (EffectiveChain.MultiBlockRelations.blockEmbedding i)
        (EffectiveChain.MultiBlockRelations.blockEmbedding_injective i)).1
  have hMapSub : ∀ i,
      (relationSpace p K (m + 1) k (Construction6.clearedFractionVector p K (m + 1) (den i) (num i))).map (P
          i).toLinearMap ≤ baseSubmodule :=
    fun i => (Submodule.map_mono (Construction6.relationSpace_mono2 hkLeTarget _)).trans
      (EffectiveChain.MultiBlockRelations.relationSpace_map_block_le den num e u a E mon (m + 1) k' hkBound i)
  have hMapSubProp : ∀ i (M : Submodule K (CoordPolynomial K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * weightAtMost p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * weightAtMost p
              (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have hMapDen : ∀ i, P i (Construction6.denominatorPower p K (m + 1) (β := β) (den i)) = frobLifts3 i :=
      fun i => by
    rw [PeriodBounds.QuotientAndDeterminantSizeBounds.lifted_denominator_succ]
    exact EffectiveChain.MultiBlockRelations.rename_block_frobeniusLift (m + 1) hkBound i Sum.inl _
  have hMapU : ∀ i, P i (Construction6.coordinatePower p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [PeriodBounds.QuotientAndDeterminantSizeBounds.left_variable_eq_frobenius_lift, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (EffectiveChain.MultiBlockRelations.rename_block_frobeniusLift (m + 1) hkBound i Sum.inl (X u)).trans
        (by rw [rename_X]; try rfl)
  have hMapForm : ∀ i, P i (wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) (form i))) = frobLifts4 i :=
    fun i => EffectiveChain.MultiBlockRelations.rename_block_frobeniusLift (m + 1) hkBound i _ _
  have hVWeightOne : ∀ i, V i ≤ weightAtMost p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (hXMem i hQ))
  have hVWeightTau : ∀ i, V i ≤ weightAtMost p (fun _ :
      PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (hXSpec2 i hQ))
  have hAllMemV : ∀ q : Fin d → CoordPolynomial K
      (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, frobLifts6 i ^ E * q i ∈ Z 1 := by
    intro q hq
    have hqWeightOne : ∀ i, q i ∈ weightAtMost p (fun _ :
        PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 k :=
      fun i => hVWeightOne i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ weightAtMost p
        (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 k ∧
        frobLifts6 i ^ E * q i - frobLifts5 i * B ∈ baseSubmodule * weightAtMost p
            (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have hPQEq : P i Q = q i := hQq
      obtain ⟨B, hB, hBRel⟩ := hloc i Q hQ
      have hPBWeightOne : P i B ∈ weightAtMost p
          (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, hPBWeightOne, ?_⟩
      have hrel : frobLifts3 i ^ E * (q i - ub i ^ a * P i B) ∈ baseSubmodule * weightAtMost p
          (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 k := by
        have h1 := hMapSubProp i _ k _ hBRel
        simp only [map_mul, map_pow, map_sub] at h1
        rw [hMapDen, hMapU, hPQEq] at h1
        exact mul_le_mul' (hMapSub i) le_rfl h1
      have hx1 : frobLifts6 i ∈ weightAtMost p
          (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 (N + 1) :=
        Construction6.weightAtMost_mono6 (by linarith) (hX1 _ i)
      have hy1 : frobLifts i * frobLifts3 i ∈ weightAtMost p
          (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 (N + 1) :=
        Construction6.weightAtMost_mono6 (by linarith) (mul_mem_weightAtMost (hX1 _ i) (hDenWeightOne i))
      have hStepMem := PeriodBounds.QuotientAndDeterminantSizeBounds.pow_sub_pow_mem_mul_weight_at_most2 (M :=
          baseSubmodule) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ weightAtMost p
          (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (Construction6.weightAtMost_mono6 (by linarith) (hqWeightOne i)) ?_
        exact Construction6.weightAtMost_mono6 (le_of_eq (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _ i) a) hPBWeightOne)
      have e1 : frobLifts6 i ^ E * q i - frobLifts5 i * P i B =
          (frobLifts6 i ^ E - (frobLifts i * frobLifts3 i) ^ E) * (q i - ub i ^ a * P i B) +
            (frobLifts3 i ^ E * (q i - ub i ^ a * P i B)) * frobLifts i ^ E -
              (frobLifts5 i - ub i ^ a * frobLifts6 i ^ E) * P i B := by ring
      have hBoundNonneg : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact Construction6.mem_product_weightAtMost_mono le_rfl
          (by linarith) (Construction6.mul_mem_product_weightAtMost2 hStepMem hdiff)
      · exact Construction6.mem_product_weightAtMost_mono le_rfl
          (by linarith) (Construction6.mul_mem_product_weightAtMost2 hrel (pow_mem_weight_le (hX1 _ i) E))
      · exact Construction6.mem_product_weightAtMost_mono le_rfl
          (by linarith) (Construction6.mul_mem_product_weightAtMost2
              (Construction6.mem_product_weightAtMost_of_mem le_rfl (hSubMem i)) hPBWeightOne)
    choose B hB hDiffBound4 using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_sub_prod_mem_mul_weight_at_most (M :=
        baseSubmodule) Finset.univ (fun i => frobLifts6 i ^ E * q i)
        (fun i => frobLifts5 i * B i) hc0
      (fun i _ => Construction6.weightAtMost_mono6 (by linarith)
          (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _ i) E) (hqWeightOne i)))
      (fun i _ => Construction6.weightAtMost_mono6 (by linarith) (mul_mem_weightAtMost (hX1 _ i) (hB i)))
          (fun i _ => hDiffBound4 i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have hProdBMem : ∏ i, frobLifts5 i * B i ∈
        Submodule.span K {∏ i, frobLifts5 i} * weightAtMost p
            (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weight_at_most_sum Finset.univ B (fun _ =>
          (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine Construction6.mem_null_succ2 (j := 0) ?_ ?_ ?_
    · have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weight_at_most_sum Finset.univ (fun i => frobLifts6 i ^ E * q i)
          (fun _ => (E + k : ℝ))
        fun i _ =>
        Construction6.weightAtMost_mono6 (le_of_eq (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _ i) E) (hqWeightOne i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact Construction6.weightAtMost_mono6 hA1 h1
    · have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weight_at_most_sum Finset.univ (fun i => frobLifts6 i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          Construction6.weightAtMost_mono6 (le_of_eq
              (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (hCoordProp _ i) E) (hVWeightTau i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact Construction6.weightAtMost_mono6 hGamma h1
    · intro f
      cases f
      rw [hUZeroEq]
      have e2 : ∏ i, frobLifts6 i ^ E * q i =
          ∏ i, frobLifts5 i * B i + (∏ i, frobLifts6 i ^ E * q i - ∏ i, frobLifts5 i * B i) := by ring
      rw [e2]
      refine add_mem (Construction6.mem_product_weightAtMost_mono (le_sup_left.trans le_sup_left) ?_ hProdBMem)
        (Construction6.mem_product_weightAtMost_mono (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) hdNonneg
        linarith
      · linarith
  have hFactorMem : ∀ i, frobLifts3 i ^ E * frobLifts4 i ^ a' ∈
      (V i ⊔ baseSubmodule) * weightAtMost p
          (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := hMapSubProp i _ k _ (hIdeal8 i)
    simp only [map_mul, map_pow] at h1
    rw [hMapDen, hMapForm, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (hMapSub i)) le_rfl h1
  have hProdMem : ∏ i, frobLifts6 i ^ E * (frobLifts3 i ^ E * frobLifts4 i ^ a') ∈
      (Z 1 ⊔ baseSubmodule) * weightAtMost p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
          α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mul_mem_sup_mul_weight_at_most V baseSubmodule (Z 1)
        (fun i => frobLifts6 i ^ E)
        (fun i => frobLifts3 i ^ E * frobLifts4 i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) hkNonneg hc₁ hENonneg
      (fun i => (hVWeightOne i).trans (Construction6.weightAtMost_mono6 (by
        have := mul_nonneg hENonneg hNNonneg
        have := mul_nonneg hKappaNonneg haNonneg
        linarith)))
      (fun i => Construction6.weightAtMost_mono6 (le_of_eq (by ring)) (pow_mem_weight_le (hX1 _ i) E))
      hAllMemV hFactorMem
      (fun i => Construction6.weightAtMost_mono6 (by linarith)
          (mul_mem_weightAtMost (pow_mem_weight_le (hDenWeightOne i) E) (pow_mem_weight_le (hFormWeightOne i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, frobLifts6 i ^ E * frobLifts3 i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    wittFrobeniusSubstitution p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    wittFrobeniusSubstitution p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inl (b i))), i)) with hDistinct
  set linComb := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    wittFrobeniusSubstitution p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, false))), i))
            with hVEq
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, frobLifts2 i' ^ Γ i else frobLifts4 i ^ a'
        with hF'
  have hFormEqSum : ∀ i, frobLifts4 i = ∑ j, α' i j • wittFrobeniusSubstitution p
      (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
      (rename (fun s => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i (Sum.inl (e s)))
          (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg
        (fun F => wittFrobeniusSubstitution p (fun _ :
            PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
      (rename (fun s => EffectiveChain.MultiBlockRelations.blockEmbedding (μ := μ) i (Sum.inl (e s))) F))
          (EffectiveChain.MultiBlockRelations.homogeneous_eq_sum_monomials mon hMon hsurj (hSurjI i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have hEllSubMem : ∀ b i, ℓ b i - (tt b i * frobLifts4 i + frobLifts2 i * linComb b i) ∈ baseSubmodule := fun b i => by
    rw [hFormEqSum i]
    simp only [hℓ, hVEq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (EffectiveChain.MultiBlockRelations.frobenius_product_relation_mem den num e u a E mon m
        k' hOneLeK i (b i) j)
  have hCastEq : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have hTermNonneg : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have hOneLeBound : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [hCastEq]; linarith
  have hgWeightOne : g ∈ weightAtMost p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
      α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weight_at_most_sum Finset.univ (fun i =>
        frobLifts6 i ^ E * frobLifts3 i ^ E)
        (fun _ => (E + E * N : ℝ))
        fun i _ =>
      Construction6.weightAtMost_mono6 (le_of_eq
          (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _ i) E) (pow_mem_weight_le (hDenWeightOne i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact Construction6.weightAtMost_mono6 (by rw [hCastEq]; linarith) h1
  have hSumFlag : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      wittFrobeniusSubstitution p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
              (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        weightAtMost p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1
                ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Construction6.weightAtMost_mono6 hOneLeBound (hX1 _ i))
  have hFStepWeight : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ weightAtMost p _ K 1 offset9 ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, frobLifts2 i) ^ Γ j} ⊔ baseSubmodule ⊔ Submodule.span K {F' b j}) *
        weightAtMost p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d =>
            m + 1) K 1 offset9 :=
    fun b => hD p K (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d) (m +
        1) baseSubmodule g frobLifts4 (ℓ b) (tt b) frobLifts2
        (linComb b) hgWeightOne fun i =>
      ⟨Construction6.weightAtMost_mono6 (by rw [hCastEq]; linarith) (hFormWeightOne i), hSumFlag b i true,
        Construction6.weightAtMost_mono6 hOneLeBound (hX1 _ i), Construction6.weightAtMost_mono6 hOneLeBound (hX1 _ i),
            hSumFlag b i false, hEllSubMem b i⟩
  have hgWeightTau : g ∈ weightAtMost p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
      α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weight_at_most_sum Finset.univ (fun i =>
        frobLifts6 i ^ E * frobLifts3 i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        mul_mem_weightAtMost (Construction6.weightAtMost_mono6 (mul_le_mul_of_nonneg_left (hτ _).2 hENonneg) (pow_mem_weight_le
            (hCoordProp _ i) E))
          (pow_mem_weight_le (hDenWeightTau i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hFWeightTau : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ weightAtMost p
          (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j hjLt4
    have hOneLeD : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with hAAux5
    set tailWeight : ℝ := (a' : ℝ) * (t * κ) with hTermEq2
    have hTailNonneg : 0 ≤ tailWeight := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, frobLifts2 i' ^ Γ i
        else frobLifts4 i ^ a') ∈ weightAtMost p (fun _ :
            PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else tailWeight) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have hEllWeightTau : ℓ b i ∈ weightAtMost p
            (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (Construction6.weightAtMost_mono6 (hParam (b i) j) (hCoordProp _ i))
        have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weight_at_most_sum (Finset.univ.erase i)
            (fun i' => frobLifts2 i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => pow_mem_weight_le (hCoordProp _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact mul_mem_weightAtMost (pow_mem_weight_le hEllWeightTau (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact pow_mem_weight_le (hFormWeightTau i) a'
    have hProdWeight := PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weight_at_most_sum Finset.univ _
        (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else tailWeight)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else tailWeight) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * tailWeight := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else tailWeight) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + tailWeight) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have hSumAfEq : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [hAAux5]
        push_cast [Nat.cast_sub hOneLeD]
        ring
    have hGammaJ := hγ j hjLt4
    push_cast at hGammaJ
    have hdMulEq : (d : ℝ) * tailWeight = d * a' * t * κ := by rw [hTermEq2]; ring
    refine Construction6.weightAtMost_mono6 ?_ (mul_mem_weightAtMost hgWeightTau hProdWeight)
    linarith [hsum, hSumAfEq, hGammaJ, hdMulEq]
  have hFMem : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ baseSubmodule) * weightAtMost p
          (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, frobLifts6 i ^ E * (frobLifts3 i ^ E * frobLifts4 i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact hProdMem
    | succ j ih =>
      intro hj
      have hjLt4 : j < d := hj
      have ih1 := (ih hjLt4.le).1
      obtain ⟨hIndexWeightEq, hFProp⟩ := hFStepWeight b ⟨j, hjLt4⟩
      have hle : (Submodule.span K {(∏ i, frobLifts2 i) ^ Γ j} ⊔ baseSubmodule ⊔ Submodule.span K {F' b j}) *
            weightAtMost p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d =>
                m + 1) K 1 offset9 ≤
          (Submodule.span K {(∏ i, frobLifts2 i) ^ Γ j} ⊔ baseSubmodule ⊔ Z (j + 1)) *
            weightAtMost p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d =>
                m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (Construction6.weightAtMost_mono6 hOffsetLe4)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (Construction6.weightAtMost_mono6 hOffsetLe4)
        · exact (PeriodBounds.QuotientAndDeterminantSizeBounds.span_mul_weight_at_most_le_of_mem ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (Construction6.weightAtMost_mono6 hTotalLeK))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine Construction6.mem_null_succ2 (j := j + 1) (Construction6.weightAtMost_mono6 hOffsetLe4 hIndexWeightEq)
            (hFWeightTau b j hjLt4) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle hFProp
      exact ⟨Construction6.mem_product_weightAtMost_of_mem hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have hEvAll : ∀ l, ev K (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ × Fin d => m + 1) x
      (wittFrobeniusSubstitution p (fun _ : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
          α β μ × Fin d => m + 1) K (X l)) =
          (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [EffectiveChain.MultiBlockRelations.ev_frobeniusLift_eq, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with hdNonneg | hOneLeD
  · subst hdNonneg
    exfalso
    have h1 := hx' 1 (Construction6.mem_null_succ2 (j := 0) (Construction6.one_mem_weightAtMost2
        (Nat.cast_nonneg _))
      (Construction6.one_mem_weightAtMost2 (by simpa using hGamma)) fun f => by
        cases f
        rw [hUZeroEq, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : CoordPolynomial K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ baseSubmodule) * weightAtMost p _ K 1 (k' : ℝ) :=
          Construction6.mem_span_one_sup_sup_mul_weight_at_most ⊥ baseSubmodule (Construction6.one_mem_weightAtMost2 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact Construction6.mem_product_weightAtMost_mono le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have hDetEq : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← hDetEq]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply hSumEq4 i
    rw [EffectiveChain.MultiBlockRelations.homogeneous_eq_sum_monomials mon hMon hsurj (hSurjI i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have hExistsSumNeZero : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have hFrobDetZero :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← imported_bound_spec b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hMapDet := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, hMapDet]
      exact hFrobDetZero
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using hExistsSumNeZero
  have hxFd := hx' _ ((hFMem b d le_rfl).2 hOneLeD)
  have hFdEq : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, frobLifts2 i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [hFdEq, hg, map_mul, map_prod, map_prod] at hxFd
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) hxFd
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [hCoeffBound2]
      rw [hEvAll]
      exact pow_ne_zero _ (hnz i).1
    · simp only [hDen2]
      rw [EffectiveChain.MultiBlockRelations.ev_frobeniusLift_eq, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [EffectiveChain.MultiBlockRelations.coeff_zero_pow_eval] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hEvAll]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [hFrame]
      rw [hEvAll]
      exact pow_ne_zero _ (hnz i').2.2.1

end ArithBounds.ProjectiveEstimates.CommonModelForValuationBounds
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ProjectiveEstimates.CommonModelForValuationBounds

theorem ForwardStepInputs.multipoint_vanishing_of_forward_step :
    holdsAfterForwardStep EffectiveChain.multiPointWittVanishing := fun _ _ _ h =>
  multipoint_vanishing_of_bounds (degree_product_le_next_growth h) (chain_complexity_le_next_growth h)

end ArithBounds.ProjectiveEstimates.OrderedLevels
