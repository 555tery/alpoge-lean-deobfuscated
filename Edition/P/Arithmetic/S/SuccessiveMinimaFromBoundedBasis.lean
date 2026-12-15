/- Reading edition
Combines a bounded lattice basis with seminorm properties to produce a reduced basis and
scales whose distortion constant is controlled by the jump of the growth function and
discriminant.
-/

module
public import P.Arithmetic.R.ReducedBasisUniformBound
public import P.Arithmetic.I.IntegralBasisPairsFromLatticeBounds
import all P.Arithmetic.I.IntegralBasisPairsFromLatticeBounds

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain StatementData
open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem BoundedLatticeBasis.exists_integral_basis_pair_of_bounds {G : ℕ → ℕ} (hG : Good G) {F K : Type} [Field F]
    [NumberField F] [Field K]
    [Algebra F K] {b m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ}
    {u : Fin m → K} (h : BoundedLatticeBasis E Λ N M u) (hd : finrank ℚ F ≤ b) (hm : m ≤ b)
    (hAdd2 : ∀ v s t, N v (s + t) ≤ N v s + N v t) (hSmulCompat : ∀ v (a : F) s, N v (a • s) = v a * N v s) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ),
      IsReducedBasis E Λ N ((jump2 G b : ℕ) * ((discr F).natAbs : ℝ) ^ jump2 G b) f lam := by
  have : FiniteDimensional F E := Module.Finite.of_basis (basisOfBounds h)
  have hMul1 : finrank F E = m := by simpa using Module.finrank_eq_card_basis (basisOfBounds h)
  obtain ⟨b', lam, N₀, C, hmem, hN₀, hint, hnorm, hCoord, hNLe11, hUpperBound3⟩ :=
    ReducedBasisEstimates.reduced_basis_jump_bound hG hd (hMul1 ▸ hm) (infinitePlaceNormsOfBounds h hAdd2 hSmulCompat)
        (restricted_lattice_fg h)
      (span_restricted_lattice_eq_top h)
  subst hMul1
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, hNLe11, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ restrictedLattice E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := hCoord a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right hUpperBound3 (norm_nonneg_of_add_le_smul hAdd2 hSmulCompat v _)

end ArithmeticCore.FrobeniusProjectiveFiltration
