/- Reading edition
Verifies the finite-rank trace axioms for linear maps with finite-dimensional range,
computing the trace through restriction to an invariant subspace and through a matrix on
linearly independent vectors.
-/

import P.Arithmetic.A.AbstractTraceIdentityStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

namespace FiniteRankTraceModel

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem finiteRank_of_range_le (E : X →ₗ[k] Y) (W : Submodule k Y) [FiniteDimensional k W]
    (h : LinearMap.range E ≤ W) : IsFiniteRank2 E :=
  Submodule.finiteDimensional_of_le h

theorem finiteRank_iff (E : X →ₗ[k] Y) : IsFiniteRank2 E ↔ FiniteDimensional k (LinearMap.range E) := Iff.rfl

theorem trace_eq_restrict_trace (E : End k X) (W : Submodule k X) [FiniteDimensional k W] (h : LinearMap.range E ≤ W) :
    finiteTrace E = LinearMap.trace k W (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) := by
  have : FiniteDimensional k (LinearMap.range E) := Submodule.finiteDimensional_of_le h
  let ι : LinearMap.range E →ₗ[k] W := Submodule.inclusion h
  let π : W →ₗ[k] LinearMap.range E := E.rangeRestrict ∘ₗ W.subtype
  have h1 : (E.restrict fun x _ => LinearMap.mem_range_self E x) = π ∘ₗ ι := by
    ext x; rfl
  have h2 : (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) = ι ∘ₗ π := by
    ext x; rfl
  unfold finiteTrace
  rw [h1, h2, LinearMap.trace_comp_comm']

theorem trace_comp_eq_trace_swap {R : Type} [AddCommGroup R] [Module k R] [FiniteDimensional k R]
    (f : R →ₗ[k] X) (g : X →ₗ[k] R) : finiteTrace (f ∘ₗ g) = LinearMap.trace k R (g ∘ₗ f) := by
  have hle : LinearMap.range (f ∘ₗ g) ≤ LinearMap.range f := LinearMap.range_comp_le_range g f
  rw [trace_eq_restrict_trace _ (LinearMap.range f) hle]
  let f' : R →ₗ[k] LinearMap.range f := f.rangeRestrict
  let g' : LinearMap.range f →ₗ[k] R := g ∘ₗ (LinearMap.range f).subtype
  have h1 : ((f ∘ₗ g).restrict fun x _ => hle (LinearMap.mem_range_self (f ∘ₗ g) x)) = f' ∘ₗ g' := by
    ext x; rfl
  rw [h1, LinearMap.trace_comp_comm']
  rfl


theorem finiteRank_trace_of_basis_matrix {ι : Type} [Fintype ι] (q : ι → X) (m : ι → ι → k) (E : End k X)
    (hq : LinearIndependent k q) (hE : ∀ f, E f ∈ Submodule.span k (Set.range q))
    (hm : ∀ i, E (q i) = ∑ j, m i j • q j) : IsFiniteRank2 E ∧ finiteTrace E = ∑ i, m i i := by
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  have h : LinearMap.range E ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩; exact hE f
  refine ⟨finiteRank_of_range_le E _ h, ?_⟩
  rw [trace_eq_restrict_trace E _ h]
  let b := Basis.span hq
  rw [LinearMap.trace_eq_matrix_trace k b]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  have : (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) (b i) = ∑ j, m i j • b j := by
    apply Subtype.ext
    simp [b, hm]
  rw [this, b.repr_sum_self]

end FiniteRankTraceModel

open FiniteRankTraceModel in
theorem finiteRankTrace_axioms_hold : FiniteRankTraceStep := by
  intro k A V _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E E' hE hEPrime
    have : FiniteDimensional k (LinearMap.range E) := hE
    have : FiniteDimensional k (LinearMap.range E') := hEPrime
    refine ⟨finiteRank_of_range_le _ (LinearMap.range E ⊔ LinearMap.range E') ?_,
      finiteRank_of_range_le _ (LinearMap.range E ⊔ LinearMap.range E') ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
  · intro W _ _ E E' h
    rcases h with h | h
    · have : FiniteDimensional k (LinearMap.range E) := h
      refine finiteRank_of_range_le _ (LinearMap.range (E' ∘ₗ (LinearMap.range E).subtype)) ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨E x, LinearMap.mem_range_self E x⟩, rfl⟩
    · have : FiniteDimensional k (LinearMap.range E') := h
      exact finiteRank_of_range_le _ (LinearMap.range E') (LinearMap.range_comp_le_range E E')
  · intro E E' a hE hEPrime
    have : FiniteDimensional k (LinearMap.range E) := hE
    have : FiniteDimensional k (LinearMap.range E') := hEPrime
    have h1 : LinearMap.range E ≤ LinearMap.range E ⊔ LinearMap.range E' := le_sup_left
    have h2 : LinearMap.range E' ≤ LinearMap.range E ⊔ LinearMap.range E' := le_sup_right
    have h3 : LinearMap.range (E + E') ≤ LinearMap.range E ⊔ LinearMap.range E' := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    have h4 : LinearMap.range (E - E') ≤ LinearMap.range E ⊔ LinearMap.range E' := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    have h5 : LinearMap.range (a • E) ≤ LinearMap.range E := by
      rintro _ ⟨x, rfl⟩
      exact ⟨a • x, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [trace_eq_restrict_trace _ _ h3, trace_eq_restrict_trace E _ h1, trace_eq_restrict_trace E' _ h2, ← map_add]
      congr 1
    · rw [trace_eq_restrict_trace _ _ h4, trace_eq_restrict_trace E _ h1, trace_eq_restrict_trace E' _ h2, ← map_sub]
      congr 1
    · rw [trace_eq_restrict_trace _ _ h5, trace_eq_restrict_trace E _ le_rfl, ← smul_eq_mul, ← map_smul]
      congr 1
  · intro u v hu
    have : FiniteDimensional k (LinearMap.range u) := hu
    have e1 : u ∘ₗ v = (LinearMap.range u).subtype ∘ₗ (u.rangeRestrict ∘ₗ v) := by ext; rfl
    have e2 : v ∘ₗ u = (v ∘ₗ (LinearMap.range u).subtype) ∘ₗ u.rangeRestrict := by ext; rfl
    rw [e1, e2, trace_comp_eq_trace_swap, trace_comp_eq_trace_swap]
    rfl
  · intro r q m E hq hE hm
    obtain ⟨h1, h2⟩ := finiteRank_trace_of_basis_matrix q m E hq hE hm
    exact ⟨h1, h2⟩
  · intro I s E hE
    let q : s → (I →₀ k) := fun x => Finsupp.single x.1 1
    have hq : LinearIndependent k q :=
      (Finsupp.linearIndependent_single_one k I).comp _ Subtype.val_injective
    have homogeneous_eq_span_variable_pow : ∀ f : I →₀ k, f.support ⊆ s → f ∈ Submodule.span k (Set.range q) := by
      intro f hf
      rw [← Finsupp.sum_single f, Finsupp.sum_of_support_subset f hf _ (by simp)]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    have hExp : ∀ f : I →₀ k, f.support ⊆ s → f = ∑ y : s, f y • q y := by
      intro f hf
      conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum_of_support_subset f hf _ (by simp)]
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [q]
    obtain ⟨h1, h2⟩ := finiteRank_trace_of_basis_matrix q (fun x y => E (q x) y) E hq (fun f => homogeneous_eq_span_variable_pow _ (hE f))
      (fun x => hExp _ (hE _))
    refine ⟨h1, ?_⟩
    rw [h2, ← Finset.sum_coe_sort s]

end ArithmeticCore.ValuedFunctionFields.Conjugation
