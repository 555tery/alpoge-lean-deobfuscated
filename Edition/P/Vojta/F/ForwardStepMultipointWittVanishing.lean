/- Reading edition
Combines degree product and chain complexity estimates to derive multipoint Witt vanishing
after a forward growth step.
-/

import P.Vojta.P.ProductChainGrowthBounds
import P.Vojta.M.MultiBlockFrobeniusRelations
import P.Vojta.W.WittInputsAndLatticeCore

open scoped BigOperators
noncomputable section

namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.HasSmallRelation3 ArithmeticCore.V.QuotientClosure
  ArithmeticCore.V.QuotientClosure.Construction14 ArithmeticCore.V.Vojta.TransferCertificate.MultiBlockRelations

set_option maxHeartbeats 4000000 in
private theorem multi_point_witt_vanishing_of_bounds {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (hIndexWeightEq : ∀ d N n k a a' κ E s offset9 : ℕ,
      offset9 ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + offset9 ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    WittDeterminantCoeffZeroVanishing G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨offset9, hOffsetLe4, hD⟩ :=
    ArithmeticCore.V.FourPointHypotheses.product_chain_weight_bound_quartic d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at hOffsetLe4
  have hk₀ := (hIndexWeightEq d N n k a a' κ E _ offset9 hOffsetLe4).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden hMon hsurj hτ hParam hBound hGamma hγ
    x hx
  obtain ⟨-, -, -, hPAux2, -⟩ := ArithmeticCore.V.witt_polynomial_inputs_hold p K (m + 1)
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
  unfold IsLiftData at hBound
  choose 𝒳 hXMem hXSpec2 hloc form hSumEq4 hSurjI hBasisSpec9 using hBound
  set τ' := fun q : AuxiliaryRelationVar α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → CoordPolynomial K (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set FormAlgebra := relationSpace p K (m + 1) k' (blockRelations p K (m + 1) den num e u a E mon) with hNLeReal
  set Z := fun j => null p K (m + 1) k' (blockRelations p K (m + 1) den num e u a E mon) τ' γ U j with hDataZ
  have hx' : ∀ Q ∈ Z (d + 1), ev K (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) x Q = 0 := hx
  set frobeniusPower := fun i : Fin d => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with hCoeffBound2
  set AlgebraicIntegers := fun i : Fin d => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with hFamilyAux
  set existsBounded := fun i : Fin d => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with hUDef8
  set ambient := fun i : Fin d => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with hFrame
  set ub := fun i : Fin d => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with hUpperBound7
  set hScaled3 := fun i : Fin d => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
    (rename (fun l => blockEmbedding (μ := μ) i (Sum.inl l)) (map (iteratedFrobeniusCoeff K m) (den i))) with hDen2
  set heightsBoundedBy := fun i : Fin d => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
    (rename (fun s => blockEmbedding (μ := μ) i (Sum.inl (e s))) (form i)) with hForm
  set P := fun i : Fin d => pull p K (m + 1) (blockEmbedding (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have hUZeroEq : U 0 () = ∏ i, existsBounded i := by simp only [hU, hUDef8, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, ambient i) ^ Γ j := fun j => by
    simp only [hU, hFrame, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : AuxiliaryRelationVar α β μ) (i : Fin d),
      wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (l, i)) ∈ weightAtMost p _ K 1 1 :=
    fun l i => frobenius_lift_X_mem_weight_at_most6 m 1 (l, i) zero_le_one
  have hActionMem : ∀ (l : AuxiliaryRelationVar α β μ) (i : Fin d),
      wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (l, i)) ∈ weightAtMost p _ K τ' (τ l) :=
    fun l i => frobenius_lift_X_mem_weight_at_most6 m τ' (l, i) (hTauNonneg l)
  have hWeight1 : ∀ i, hScaled3 i ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine weight_at_most_mono9 ?_ (frobenius_lift_weight_bound m
      (rename (fun l => blockEmbedding (μ := μ) i (Sum.inl l)) (map (iteratedFrobeniusCoeff K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le (fun l => blockEmbedding (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((total_degree_map_le8 (iteratedFrobeniusCoeff K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have hWeightTau : ∀ i, hScaled3 i ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine weight_at_most_mono9 ?_ (frobenius_lift_weight_bound m
      (rename (fun l => blockEmbedding (μ := μ) i (Sum.inl l)) (map (iteratedFrobeniusCoeff K m) (den i))) τ' t htNonneg fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le (fun l => blockEmbedding (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((total_degree_map_le8 (iteratedFrobeniusCoeff K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) htNonneg
  have hWeightK : ∀ i, heightsBoundedBy i ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine weight_at_most_mono9 ?_ (frobenius_lift_weight_bound m
      (rename (fun s => blockEmbedding (μ := μ) i (Sum.inl (e s))) (form i)) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le (fun s => blockEmbedding (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (hSurjI i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have hWeightTauK : ∀ i, heightsBoundedBy i ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine weight_at_most_mono9 ?_ (frobenius_lift_weight_bound m
      (rename (fun s => blockEmbedding (μ := μ) i (Sum.inl (e s))) (form i)) τ' t htNonneg fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le (fun s => blockEmbedding (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (hSurjI i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) htNonneg
  have hR1 : ∀ i, frobeniusPower i - AlgebraicIntegers i * hScaled3 i ∈ FormAlgebra := fun i => frobeniusLift_linkRelation_mem den num e u a E mon m k' hOneLeK i
  have hSubMem : ∀ i, existsBounded i - ub i ^ a * frobeniusPower i ^ E ∈ FormAlgebra :=
    fun i => frobeniusLift_auxRelation_mem_relationSpace den num e u a E mon m k' hOneLeK i
  have hPdeg : ∀ i (ω : AuxiliaryRelationVar α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ weightAtMost p (fun _ : α ⊕ β => m + 1) K (ω ∘ blockEmbedding (μ := μ) i) c →
        P i A ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K ω c :=
    fun i => (hPAux2 (blockEmbedding i) (blockEmbedding_injective i)).1
  have hRelationMapLe : ∀ i,
      (relationSpace p K (m + 1) k (rel p K (m + 1) (den i) (num i))).map (P i).toLinearMap ≤ FormAlgebra :=
    fun i => (Submodule.map_mono (ArithmeticCore.UniformSelection.HasSmallRelation3.relationSpace_mono8 hkLeTarget _)).trans
      (map_pull_relationSpace den num e u a E mon (m + 1) k' hPAux2 i)
  have hMapSubProp : ∀ i (M : Submodule K (CoordPolynomial K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * weightAtMost p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have hPDen : ∀ i, P i (denominatorFrobeniusPower p K (m + 1) (β := β) (den i)) = hScaled3 i := fun i => by
    rw [lift_succ_eq]
    exact pull_rename_blockEmbedding (m + 1) hPAux2 i Sum.inl _
  have hPEq2 : ∀ i, P i (leftVariableFrobeniusPower p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [left_variable_eq_lift_X, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (pull_rename_blockEmbedding (m + 1) hPAux2 i Sum.inl (X u)).trans (by rw [rename_X]; try rfl)
  have hMapForm : ∀ i, P i (wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) (form i))) = heightsBoundedBy i :=
    fun i => pull_rename_blockEmbedding (m + 1) hPAux2 i _ _
  have hVAux2 : ∀ i, V i ≤ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (hXMem i hQ))
  have hVLe : ∀ i, V i ≤ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (hXSpec2 i hQ))
  have hQMem : ∀ q : Fin d → CoordPolynomial K (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, frobeniusPower i ^ E * q i ∈ Z 1 := by
    intro q hq
    have hFilter : ∀ i, q i ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 k :=
      fun i => hVAux2 i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 k ∧
        frobeniusPower i ^ E * q i - existsBounded i * B ∈ FormAlgebra * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have hPQEq : P i Q = q i := hQq
      obtain ⟨B, hB, hBSpec2⟩ := hloc i Q hQ
      have hBControl : P i B ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, hBControl, ?_⟩
      have hrel : hScaled3 i ^ E * (q i - ub i ^ a * P i B) ∈ FormAlgebra * weightAtMost p
          (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 k := by
        have h1 := hMapSubProp i _ k _ hBSpec2
        simp only [map_mul, map_pow, map_sub] at h1
        rw [hPDen, hPEq2, hPQEq] at h1
        exact mul_le_mul' (hRelationMapLe i) le_rfl h1
      have hx1 : frobeniusPower i ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 (N + 1) :=
        weight_at_most_mono9 (by linarith) (hX1 _ i)
      have hy1 : AlgebraicIntegers i * hScaled3 i ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 (N + 1) :=
        weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (hX1 _ i) (hWeight1 i))
      have hPowBound8 := pow_sub_pow_mem_mul_weight_at_most3 (M := FormAlgebra) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (weight_at_most_mono9 (by linarith) (hFilter i)) ?_
        exact weight_at_most_mono9 (le_of_eq (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _ i) a) hBControl)
      have e1 : frobeniusPower i ^ E * q i - existsBounded i * P i B =
          (frobeniusPower i ^ E - (AlgebraicIntegers i * hScaled3 i) ^ E) * (q i - ub i ^ a * P i B) +
            (hScaled3 i ^ E * (q i - ub i ^ a * P i B)) * AlgebraicIntegers i ^ E -
              (existsBounded i - ub i ^ a * frobeniusPower i ^ E) * P i B := by ring
      have hBoundNonneg : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact mem_mul_weightAtMost_mono le_rfl (by linarith) (mul_mem_submodule_mul_weight_at_most6 hPowBound8 hdiff)
      · exact mem_mul_weightAtMost_mono le_rfl (by linarith) (mul_mem_submodule_mul_weight_at_most6 hrel (pow_mem_weight_le (hX1 _ i) E))
      · exact mem_mul_weightAtMost_mono le_rfl
          (by linarith) (mul_mem_submodule_mul_weight_at_most6 (mem_mul_weightAtMost_of_mem3 le_rfl (hSubMem i)) hBControl)
    choose B hB hBSpec18 using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := prod_sub_prod_mem_mul_weight_at_most2 (M := FormAlgebra) Finset.univ (fun i => frobeniusPower i ^ E * q i)
        (fun i => existsBounded i * B i) hc0
      (fun i _ => weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _ i) E) (hFilter i)))
      (fun i _ => weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (hX1 _ i) (hB i))) (fun i _ => hBSpec18 i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have hMem5 : ∏ i, existsBounded i * B i ∈
        Submodule.span K {∏ i, existsBounded i} * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := prod_mem_weight_at_most_sum9 Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine mem_null_succ4 (j := 0) ?_ ?_ ?_
    · have h1 := prod_mem_weight_at_most_sum9 Finset.univ (fun i => frobeniusPower i ^ E * q i) (fun _ => (E + k : ℝ))
        fun i _ =>
        weight_at_most_mono9 (le_of_eq (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _ i) E) (hFilter i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact weight_at_most_mono9 hA1 h1
    · have h1 := prod_mem_weight_at_most_sum9 Finset.univ (fun i => frobeniusPower i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          weight_at_most_mono9 (le_of_eq (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (hActionMem _ i) E) (hVLe i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact weight_at_most_mono9 hGamma h1
    · intro f
      cases f
      rw [hUZeroEq]
      have e2 : ∏ i, frobeniusPower i ^ E * q i =
          ∏ i, existsBounded i * B i + (∏ i, frobeniusPower i ^ E * q i - ∏ i, existsBounded i * B i) := by ring
      rw [e2]
      refine add_mem (mem_mul_weightAtMost_mono (le_sup_left.trans le_sup_left) ?_ hMem5)
        (mem_mul_weightAtMost_mono (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) hdNonneg
        linarith
      · linarith
  have hPowerAux : ∀ i, hScaled3 i ^ E * heightsBoundedBy i ^ a' ∈
      (V i ⊔ FormAlgebra) * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := hMapSubProp i _ k _ (hBasisSpec9 i)
    simp only [map_mul, map_pow] at h1
    rw [hPDen, hMapForm, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (hRelationMapLe i)) le_rfl h1
  have hProdMem : ∏ i, frobeniusPower i ^ E * (hScaled3 i ^ E * heightsBoundedBy i ^ a') ∈
      (Z 1 ⊔ FormAlgebra) * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := span_mem_mul V FormAlgebra (Z 1) (fun i => frobeniusPower i ^ E) (fun i => hScaled3 i ^ E * heightsBoundedBy i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) hkNonneg hc₁ hENonneg
      (fun i => (hVAux2 i).trans (weight_at_most_mono9 (by
        have := mul_nonneg hENonneg hNNonneg
        have := mul_nonneg hKappaNonneg haNonneg
        linarith)))
      (fun i => weight_at_most_mono9 (le_of_eq (by ring)) (pow_mem_weight_le (hX1 _ i) E))
      hQMem hPowerAux
      (fun i => weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (pow_mem_weight_le (hWeight1 i) E) (pow_mem_weight_le (hWeightK i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, frobeniusPower i ^ E * hScaled3 i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl (b i))), i)) with hDistinct
  set linComb := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, false))), i))
            with hVEq
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, ambient i' ^ Γ i else heightsBoundedBy i ^ a'
        with hF'
  have hLin : ∀ i, heightsBoundedBy i = ∑ j, α' i j • wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
      (rename (fun s => blockEmbedding (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg (fun F => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
      (rename (fun s => blockEmbedding (μ := μ) i (Sum.inl (e s))) F))
          (isHomogeneous_eq_sum_monomials mon hMon hsurj (hSurjI i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have hEllSubMem : ∀ b i, ℓ b i - (tt b i * heightsBoundedBy i + ambient i * linComb b i) ∈ FormAlgebra := fun b i => by
    rw [hLin i]
    simp only [hℓ, hVEq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (frobeniusLift_monomialRelation_mem den num e u a E mon m k' hOneLeK i (b i) j)
  have hCastEq : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have hTermNonneg : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have hOneLeBound : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [hCastEq]; linarith
  have hEq3 : g ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := prod_mem_weight_at_most_sum9 Finset.univ (fun i => frobeniusPower i ^ E * hScaled3 i ^ E) (fun _ => (E + E * N : ℝ))
        fun i _ =>
      weight_at_most_mono9 (le_of_eq (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _ i) E) (pow_mem_weight_le (hWeight1 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact weight_at_most_mono9 (by rw [hCastEq]; linarith) h1
  have hSumFlag : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (weight_at_most_mono9 hOneLeBound (hX1 _ i))
  have hFStepWeight : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ weightAtMost p _ K 1 offset9 ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, ambient i) ^ Γ j} ⊔ FormAlgebra ⊔ Submodule.span K {F' b j}) *
        weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 offset9 :=
    fun b => hD p K (AuxiliaryRelationVar α β μ × Fin d) (m + 1) FormAlgebra g heightsBoundedBy (ℓ b) (tt b) ambient (linComb b) hEq3 fun i =>
      ⟨weight_at_most_mono9 (by rw [hCastEq]; linarith) (hWeightK i), hSumFlag b i true,
        weight_at_most_mono9 hOneLeBound (hX1 _ i), weight_at_most_mono9 hOneLeBound (hX1 _ i), hSumFlag b i false, hEllSubMem b i⟩
  have hgTau : g ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := prod_mem_weight_at_most_sum9 Finset.univ (fun i => frobeniusPower i ^ E * hScaled3 i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        mul_mem_weightAtMost (weight_at_most_mono9 (mul_le_mul_of_nonneg_left (hτ _).2 hENonneg) (pow_mem_weight_le (hActionMem _ i) E))
          (pow_mem_weight_le (hWeightTau i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hFNextWeight : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j hjLt4
    have hOneLeD : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with hAAux5
    set tailWeight : ℝ := (a' : ℝ) * (t * κ) with hScaleDef9
    have hTailNonneg : 0 ≤ tailWeight := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, ambient i' ^ Γ i
        else heightsBoundedBy i ^ a') ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else tailWeight) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have hEllMem : ℓ b i ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (weight_at_most_mono9 (hParam (b i) j) (hActionMem _ i))
        have h1 := prod_mem_weight_at_most_sum9 (Finset.univ.erase i) (fun i' => ambient i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => pow_mem_weight_le (hActionMem _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact mul_mem_weightAtMost (pow_mem_weight_le hEllMem (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact pow_mem_weight_le (hWeightTauK i) a'
    have hProdBound := prod_mem_weight_at_most_sum9 Finset.univ _ (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else tailWeight)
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
    have hdMulEq : (d : ℝ) * tailWeight = d * a' * t * κ := by rw [hScaleDef9]; ring
    refine weight_at_most_mono9 ?_ (mul_mem_weightAtMost hgTau hProdBound)
    linarith [hsum, hSumAfEq, hGammaJ, hdMulEq]
  have derivation_triangular_induction : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ FormAlgebra) * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, frobeniusPower i ^ E * (hScaled3 i ^ E * heightsBoundedBy i ^ a') := by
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
      have hle : (Submodule.span K {(∏ i, ambient i) ^ Γ j} ⊔ FormAlgebra ⊔ Submodule.span K {F' b j}) *
            weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 offset9 ≤
          (Submodule.span K {(∏ i, ambient i) ^ Γ j} ⊔ FormAlgebra ⊔ Z (j + 1)) *
            weightAtMost p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (weight_at_most_mono9 hOffsetLe4)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (weight_at_most_mono9 hOffsetLe4)
        · exact (mem_mul_weight_le ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (weight_at_most_mono9 hTotalLeK))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine mem_null_succ4 (j := j + 1) (weight_at_most_mono9 hOffsetLe4 hIndexWeightEq) (hFNextWeight b j hjLt4) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle hFProp
      exact ⟨mem_mul_weightAtMost_of_mem3 hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have hEvalFix : ∀ l, ev K (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) x
      (wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X l)) = (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [ev_frobeniusLift3, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with hdNonneg | hOneLeD
  · subst hdNonneg
    exfalso
    have h1 := hx' 1 (mem_null_succ4 (j := 0) (one_mem_weight_at_most7 (Nat.cast_nonneg _))
      (one_mem_weight_at_most7 (by simpa using hGamma)) fun f => by
        cases f
        rw [hUZeroEq, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : CoordPolynomial K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ FormAlgebra) * weightAtMost p _ K 1 (k' : ℝ) :=
          mem_sup_of_mem ⊥ FormAlgebra (one_mem_weight_at_most7 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact mem_mul_weightAtMost_mono le_sup_left le_rfl h2)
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
    rw [isHomogeneous_eq_sum_monomials mon hMon hsurj (hSurjI i)]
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
  have hxFd := hx' _ ((derivation_triangular_induction b d le_rfl).2 hOneLeD)
  have hFdEq : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, ambient i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [hFdEq, hg, map_mul, map_prod, map_prod] at hxFd
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) hxFd
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [hCoeffBound2]
      rw [hEvalFix]
      exact pow_ne_zero _ (hnz i).1
    · simp only [hDen2]
      rw [ev_frobeniusLift3, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [coeff_zero_eval_pow_eq_eval_map_frobenius] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hEvalFix]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [hFrame]
      rw [hEvalFix]
      exact pow_ne_zero _ (hnz i').2.2.1

end ArithmeticCore.V.Vojta.TransferCertificate

namespace ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta.TransferCertificate

theorem ArithmeticBoundInputs.multipoint_witt_vanishing_after_forward_step : holdsAfterForwardStep WittDeterminantCoeffZeroVanishing := fun _ _ _ h =>
  multi_point_witt_vanishing_of_bounds (multipoint_degree_le_forward_growth h) (multipoint_complexity_le_forward_growth h)

end ArithmeticCore.V.FourPointHypotheses
