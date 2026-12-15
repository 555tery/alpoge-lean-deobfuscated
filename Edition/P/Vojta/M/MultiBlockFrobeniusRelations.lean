/- Reading edition
Defines lifted relation families from substituted numerators and denominators across
blocks, showing Frobenius relations lie in the relation space, block embeddings are
injective, and homogeneous polynomials expand in monomials.
-/

module
public import P.Vojta.W.WeightedProductsModuloSubmodules

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate.MultiBlockRelations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.HasSmallRelation3 ArithmeticCore.V.QuotientClosure
  ArithmeticCore.V.QuotientClosure.Construction14

def blockRelations (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    CoordinateFamily p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (CoordPolynomial K fun _ : AuxiliaryRelationVar α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) K (l, q.2))
    (clearedSubstitution (den q.2) (num q.2) e u a E mon q.1)

def blockEmbedding {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → AuxiliaryRelationVar α β μ × Fin d :=
  fun l => (.inl l, i)

theorem blockEmbedding_injective {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (blockEmbedding (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem frobeniusLift_map_auxiliaryRelation_mem (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (iteratedFrobeniusCoeff K m) (clearedSubstitution (den q.2) (num q.2) e u a E mon q.1))) ∈
      relationSpace p K (m + 1) k (blockRelations p K (m + 1) den num e u a E mon) := by
  have he : (blockRelations p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (iteratedFrobeniusCoeff K m) (clearedSubstitution (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← iteratedFrobeniusCoeff_apply]
    exact frobeniusCoeff_eval_eq_frobeniusLift m (fun l => (l, q.2)) _
  rw [← he]
  exact witt_coeff_degree_bound m _ k q hk

theorem frobeniusLift_linkRelation_mem (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
                (rename (fun l => blockEmbedding (μ := μ) i (Sum.inl l)) (map (iteratedFrobeniusCoeff K m) (den i))) ∈
      relationSpace p K (m + 1) k (blockRelations p K (m + 1) den num e u a E mon) := by
  have h := frobeniusLift_map_auxiliaryRelation_mem den num e u a E mon m k hk (.inr (.inl false), i)
  simpa only [clearedSubstitution, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, blockEmbedding] using h

theorem frobeniusLift_auxRelation_mem_relationSpace (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      relationSpace p K (m + 1) k (blockRelations p K (m + 1) den num e u a E mon) := by
  have h := frobeniusLift_map_auxiliaryRelation_mem den num e u a E mon m k hk (.inr (.inl true), i)
  simpa only [clearedSubstitution, map_sub, map_mul, map_pow, map_X, rename_X] using h

theorem frobeniusLift_monomialRelation_mem (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
                  (rename (fun s => blockEmbedding (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      relationSpace p K (m + 1) k (blockRelations p K (m + 1) den num e u a E mon) := by
  have h := frobeniusLift_map_auxiliaryRelation_mem den num e u a E mon m k hk (.inr (.inr (b, j)), i)
  simpa only [clearedSubstitution, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, blockEmbedding] using h

omit [CharP K p] in
theorem map_pull_rel_eq_blockRelations (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (pull p K n (blockEmbedding (μ := μ) i)).toRingHom (rel p K n (den i) (num i) l) =
      blockRelations p K n den num e u a E mon (.inl l, i) := by
  simp only [rel, blockRelations, evalWittPolynomial, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    map_pull_eval_wittVariables, map_pull_wittVariables, clearedSubstitution, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X,
    Function.comp_def, blockEmbedding]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem map_pull_relationSpace (n k : ℕ) (hInjPullback : HasInjectivePullbackProperties p K n) (i : Fin d) :
    (relationSpace p K n k (rel p K n (den i) (num i))).map (pull p K n (blockEmbedding (μ := μ) i)).toLinearMap ≤
      relationSpace p K n k (blockRelations p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (hInjPullback (blockEmbedding i) (blockEmbedding_injective i)).2.2.2.2 (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i))
    _ _ k (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l j _ => by
      rw [map_pull_rel_eq_blockRelations den num e u a E mon n i l]

omit [CharP K p] in
theorem pull_rename_blockEmbedding (n : ℕ) (hInjPullback : HasInjectivePullbackProperties p K n) (i : Fin d) {γ : Type} (g : γ → α ⊕ β)
    (P : MvPolynomial γ K) :
    pull p K n (blockEmbedding (μ := μ) i) (wittFrobeniusSubstitution p _ K (rename g P)) =
      wittFrobeniusSubstitution p _ K (rename (fun x => blockEmbedding (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(hInjPullback (blockEmbedding i) (blockEmbedding_injective i)).2.2.2.1, rename_rename]
  rfl
end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem ev_frobeniusLift3 (m : ℕ) {ι : Type} (x : CoordinateFamily p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, frobenius_lift_X3, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (ev_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_zero_eval_pow_eq_eval_map_frobenius (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (iteratedFrobeniusCoeff K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← iteratedFrobeniusCoeff_apply, h, eval₂_comp_left, eval_map]
  rfl

theorem isHomogeneous_eq_sum_monomials {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hInj20 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hInj20 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

end ArithmeticCore.V.Vojta.TransferCertificate.MultiBlockRelations
