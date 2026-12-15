/- Reading edition
Shows finite unions of integer lattice cosets are closed under finite unions and
intersections and contain solution sets of multiplicative equations in commutative groups,
via relation kernel subgroups.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private theorem finite_union_cosets_of_family {k : ℕ} {ι : Type} [Finite ι] (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : IsFiniteUnionOfCosets {x | ∃ l, x - c l ∈ H l} := by
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, c ∘ e.symm, H ∘ e.symm, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨e l, by simpa using hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨e.symm l, hl⟩

private theorem is_finite_union_of_cosets_empty {k : ℕ} : IsFiniteUnionOfCosets (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem single_coset_finite_union {k : ℕ} (c : Fin k → ℤ) (H : AddSubgroup (Fin k → ℤ)) :
    IsFiniteUnionOfCosets {x | x - c ∈ H} :=
  ⟨1, fun _ => c, fun _ => H, by ext x; simp⟩

private theorem finite_union_cosets_iUnion {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, IsFiniteUnionOfCosets (E i)) : IsFiniteUnionOfCosets (⋃ i, E i) := by
  choose m c H hExpandEq using hE
  have hU : ⋃ i, E i = {x | ∃ p : (Σ i, Fin (m i)), x - c p.1 p.2 ∈ H p.1 p.2} := by
    ext x
    simp only [Set.mem_iUnion, hExpandEq, Set.mem_ofPred_eq, Sigma.exists]
  rw [hU]
  exact finite_union_cosets_of_family (fun p : (Σ i, Fin (m i)) => c p.1 p.2)
    (fun p : (Σ i, Fin (m i)) => H p.1 p.2)

private theorem coset_intersection_finite_union {k : ℕ} {ι : Type} (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : IsFiniteUnionOfCosets {x | ∀ i, x - c i ∈ H i} := by
  by_cases h : ∃ x₀, ∀ i, x₀ - c i ∈ H i
  · obtain ⟨x₀, hx₀⟩ := h
    have hC : {x | ∀ i, x - c i ∈ H i} = {x | x - x₀ ∈ ⨅ i, H i} := by
      ext x
      simp only [Set.mem_ofPred_eq, AddSubgroup.mem_iInf]
      refine forall_congr' fun i => ?_
      have hx : x - c i = (x - x₀) + (x₀ - c i) := by abel
      rw [hx]
      exact add_mem_cancel_right (hx₀ i)
    rw [hC]
    exact single_coset_finite_union x₀ _
  · have hC : {x | ∀ i, x - c i ∈ H i} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    rw [hC]
    exact is_finite_union_of_cosets_empty

private theorem finite_union_cosets_iInter {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, IsFiniteUnionOfCosets (E i)) : IsFiniteUnionOfCosets (⋂ i, E i) := by
  choose m c H hExpandEq using hE
  have hI : ⋂ i, E i = ⋃ f : (∀ i, Fin (m i)), {x | ∀ i, x - c i (f i) ∈ H i (f i)} := by
    ext x
    simp only [Set.mem_iInter, hExpandEq, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact Classical.skolem
  rw [hI]
  exact finite_union_cosets_iUnion _ fun f => coset_intersection_finite_union _ _

private def multiplicativeRelationKernel {G : Type} [CommGroup G] {k m : ℕ} (γ : Fin m → Fin k → G) :
    AddSubgroup (Fin k → ℤ) where
  carrier := {n | ∀ l, ∏ i, γ l i ^ n i = 1}
  zero_mem' := by
    intro l
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro l
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ha l, hb l, mul_one]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro l
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, ha l, inv_one]

private theorem mem_relation_kernel_iff {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (n : Fin k → ℤ) :
    n ∈ multiplicativeRelationKernel γ ↔ ∀ l, ∏ i, γ l i ^ n i = 1 :=
  Iff.rfl

private theorem multiplicative_equation_solutions_cosets {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (c : Fin m → G) :
    IsFiniteUnionOfCosets {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} := by
  by_cases h : ∃ n₀ : Fin k → ℤ, ∀ l, ∏ i, γ l i ^ n₀ i = c l
  · obtain ⟨n₀, hn₀⟩ := h
    have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} =
        {n | n - n₀ ∈ multiplicativeRelationKernel γ} := by
      ext n
      simp only [Set.mem_ofPred_eq, mem_relation_kernel_iff]
      refine forall_congr' fun l => ?_
      simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hn₀ l,
        mul_inv_eq_one]
    rw [hC]
    exact single_coset_finite_union n₀ _
  · have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hn => h ⟨n, hn⟩
    rw [hC]
    exact is_finite_union_of_cosets_empty

theorem finite_union_cosets_closure : CosetEquationAndClosureLaws := by
  unfold CosetEquationAndClosureLaws
  refine ⟨?_, ?_, ?_⟩
  · intro G _ k m γ c
    exact multiplicative_equation_solutions_cosets γ c
  · intro k ι _ E hE
    exact finite_union_cosets_iUnion E hE
  · intro k ι _ E hE
    exact finite_union_cosets_iInter E hE

end ArithmeticCore.Roth2.Subspace2
