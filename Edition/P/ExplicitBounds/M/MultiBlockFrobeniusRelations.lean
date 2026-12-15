/- Reading edition
Constructs a relation family over d copies of Witt variables and proves that Frobenius
lifts of the block relations lie in the relation space, with renaming and evaluation
compatibility lemmas.
-/

import P.ExplicitBounds.F.FrobeniusLiftConstructionBounds
import P.ExplicitBounds.P.PeriodTransferConditions
import P.ExplicitBounds.F.FrobeniusLiftAndProductWeights
import P.CoordinateModels.M.MonomialPowerSubstitution
import P.ExplicitBounds.A.ArithmeticAuxiliaryPolynomialData

noncomputable section
namespace ArithBounds.EffectiveChain.MultiBlockRelations

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds (AuxiliaryGraphVariable auxiliaryRelations2
    frobeniusConstantCoeff2 frobenius_constant_coeff_apply frobenius_constant_coeff_eval_witt)

def liftedRelationFamily (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    CoordinateFamily p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (CoordPolynomial K fun _ : AuxiliaryGraphVariable α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => wittVariables p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => n) K (l, q.2))
    (auxiliaryRelations2 (den q.2) (num q.2) e u a E mon q.1)

def blockEmbedding {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → AuxiliaryGraphVariable α β μ × Fin d :=
  fun l => (.inl l, i)

theorem blockEmbedding_injective {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (blockEmbedding (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem frobenius_relation_mem_relationSpace (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (frobeniusConstantCoeff2 K m) (auxiliaryRelations2 (den q.2) (num q.2) e u a E mon q.1))) ∈
      ArithmeticCore.relationSpace p K (m + 1) k (liftedRelationFamily p K (m + 1) den num e u a E mon) := by
  have he : (liftedRelationFamily p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (frobeniusConstantCoeff2 K m) (auxiliaryRelations2 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← frobenius_constant_coeff_apply]
    exact frobenius_constant_coeff_eval_witt m (fun l => (l, q.2)) _
  rw [← he]
  exact AbcCriteria.coeff_zero_pow_mem_relation_space m _ k q hk

theorem frobenius_ratio_relation_mem (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
                (rename (fun l => blockEmbedding (μ := μ) i (Sum.inl l)) (map (frobeniusConstantCoeff2 K m) (den i))) ∈
      ArithmeticCore.relationSpace p K (m + 1) k (liftedRelationFamily p K (m + 1) den num e u a E mon) := by
  simpa only [auxiliaryRelations2, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, blockEmbedding] using
    frobenius_relation_mem_relationSpace den num e u a E mon m k hk (.inr (.inl false), i)

theorem frobenius_power_relation_mem (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      ArithmeticCore.relationSpace p K (m + 1) k (liftedRelationFamily p K (m + 1) den num e u a E mon) := by
  simpa only [auxiliaryRelations2, map_sub, map_mul, map_pow, map_X, rename_X] using
    frobenius_relation_mem_relationSpace den num e u a E mon m k hk (.inr (.inl true), i)

theorem frobenius_product_relation_mem (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
                  (rename (fun s => blockEmbedding (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                wittFrobeniusSubstitution p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      ArithmeticCore.relationSpace p K (m + 1) k (liftedRelationFamily p K (m + 1) den num e u a E mon) := by
  simpa only [auxiliaryRelations2, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, blockEmbedding] using
    frobenius_relation_mem_relationSpace den num e u a E mon m k hk (.inr (.inr (b, j)), i)

omit [CharP K p] in
private theorem map_rename_wittVariables {σ ι : Type} (n : ℕ) (e : σ → ι) (s : σ) :
    WittVector.map (Construction6.renameWittVariables p K n e).toRingHom (wittVariables p (fun _ : σ => n) K s) =
      wittVariables p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [wittVariables, Construction6.renameWittVariables, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [wittVariables, h]

omit [CharP K p] in
private theorem map_rename_eval_wittVariables {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (Construction6.renameWittVariables p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  · funext l
    exact map_rename_wittVariables n e (y l)

omit [CharP K p] in
theorem map_block_relation_eq (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (Construction6.renameWittVariables p K n (blockEmbedding (μ := μ) i)).toRingHom
        (Construction6.clearedFractionVector p K n (den i) (num i) l) =
      liftedRelationFamily p K n den num e u a E mon (.inl l, i) := by
  simp only [Construction6.clearedFractionVector, liftedRelationFamily, Construction6.wittEval, MvPolynomial.algebraMap_eq,
    coe_eval₂Hom, map_sub, map_mul, map_rename_eval_wittVariables, map_rename_wittVariables, auxiliaryRelations2, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def, blockEmbedding]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem relationSpace_map_block_le (n k : ℕ) (hSpanData : Construction6.renameCompatibility p K n) (i : Fin d) :
    (ArithmeticCore.relationSpace p K n k (Construction6.clearedFractionVector p K n (den i) (num i))).map
        (Construction6.renameWittVariables p K n (blockEmbedding (μ := μ) i)).toLinearMap ≤
      ArithmeticCore.relationSpace p K n k (liftedRelationFamily p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (hSpanData (blockEmbedding i) (blockEmbedding_injective i)).2.2.2.2
    (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i)) _ _ k
    (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l _ _ => by
      rw [map_block_relation_eq den num e u a E mon n i l]

omit [CharP K p] in
theorem rename_block_frobeniusLift (n : ℕ) (hSpanData : Construction6.renameCompatibility p K n) (i : Fin d) {γ : Type}
    (g : γ → α ⊕ β) (P : MvPolynomial γ K) :
    Construction6.renameWittVariables p K n (blockEmbedding (μ := μ) i) (wittFrobeniusSubstitution p _ K (rename g P)) =
      wittFrobeniusSubstitution p _ K (rename (fun x => blockEmbedding (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(hSpanData (blockEmbedding i) (blockEmbedding_injective i)).2.2.2.1, rename_rename]
  rfl

end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem ev_frobeniusLift_eq (m : ℕ) {ι : Type} (x : CoordinateFamily p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hX : wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
      rw [wittFrobeniusSubstitution, aeval_X]
      simp only [wittVariables, WittVector.coeff_mk, Nat.succ_pos m, Nat.add_sub_cancel]
      rfl
    rw [AlgHom.comp_apply, hX, map_pow, aeval_X, ev]
    exact congrArg (· ^ p ^ m) (aeval_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_zero_pow_eval (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (frobeniusConstantCoeff2 K m) P) := by
  rw [← frobenius_constant_coeff_apply, ← eval₂_id, eval₂_comp_left, eval_map]
  rfl

theorem homogeneous_eq_sum_monomials {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hInj20 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hInj20 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))

end values

end ArithBounds.EffectiveChain.MultiBlockRelations
