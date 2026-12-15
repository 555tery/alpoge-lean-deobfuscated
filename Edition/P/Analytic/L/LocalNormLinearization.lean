/- Reading edition
Under a multiplicative filtration hypothesis on local shifted subgroups, shows the norm of
1+x agrees with 1 plus the Galois trace of x up to the next filtration level.
-/

import Mathlib
import P.Analytic.L.LocalNormalBasisFiltration

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem prod_one_add_sub_linear_mem (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
      x * y ∈ galoisOrbitLattice K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (a : Gal(M/K) → (v.adicCompletion K ⊗[K] M))
    (ha : ∀ τ, a τ ∈ galoisOrbitLattice K M v α i) (s : Finset Gal(M/K)) :
    (∏ τ ∈ s, (1 + a τ)) - (1 + ∑ τ ∈ s, a τ) ∈ galoisOrbitLattice K M v α (2 * i - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert τ s hτ ih =>
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ]
    have hS : (∑ σ ∈ s, a σ) ∈ galoisOrbitLattice K M v α i := AddSubgroup.sum_mem _ (fun σ _ => ha σ)
    have key : (1 + a τ) * (∏ σ ∈ s, (1 + a σ)) - (1 + (a τ + ∑ σ ∈ s, a σ)) =
        ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) + a τ * (∑ σ ∈ s, a σ) +
          a τ * ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) := by ring
    rw [key]
    refine add_mem (add_mem ih ?_) ?_
    · have h1 := hmul i i _ _ (ha τ) hS
      rw [show (2 : ℤ) * i - c = i + i - c by ring]
      exact h1
    · have h2 := hmul i (2 * i - c) _ _ (ha τ) ih
      exact localShiftPoint_antitone α (by omega) h2

theorem norm_one_add_sub_trace_mem (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
      x * y ∈ galoisOrbitLattice K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ galoisOrbitLattice K M v α i) :
    norm2 K M (v.adicCompletion K) (1 + x) - (1 + ∑ τ : Gal(M/K), act2 K M (v.adicCompletion K) τ x) ∈
      galoisOrbitLattice K M v α (i + 1) := by
  have h := prod_one_add_sub_linear_mem α c hmul i hi (fun τ => act2 K M (v.adicCompletion K) τ x)
    (fun τ => localShiftPoint_galois_stable α τ i x hx) Finset.univ
  have hn : norm2 K M (v.adicCompletion K) (1 + x) =
      ∏ τ : Gal(M/K), (1 + act2 K M (v.adicCompletion K) τ x) := by
    simp only [norm2, map_add, map_one]
  rw [hn]
  exact localShiftPoint_antitone α (by omega) h

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
