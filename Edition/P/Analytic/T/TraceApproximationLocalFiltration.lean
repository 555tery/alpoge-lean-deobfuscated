/- Reading edition
In the local tensor completion with a cyclic Galois action, an element at filtration level
i whose σ-difference lies one level deeper is congruent to a full Galois trace modulo the
next level.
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

theorem exists_trace_approx_of_sigma_fixed_mod (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ galoisOrbitLattice K M v α i) (hDiffMem8 : act2 K M (v.adicCompletion K) σ x - x ∈ galoisOrbitLattice K M v α (i + 1)) :
    ∃ y ∈ galoisOrbitLattice K M v α i, x - ∑ τ : Gal(M/K), act2 K M (v.adicCompletion K) τ y ∈ galoisOrbitLattice K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, hBasisProp⟩ := exists_normal_basis_filtration (v := v) α hα
  set c := B.repr x with hc
  have hGaloisEquivariance : ∀ ρ τ : Gal(M/K), act2 K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, arithmetic_action_tmul, AlgEquiv.mul_apply]
  have hact : act2 K M (v.adicCompletion K) σ x = ∑ ρ : Gal(M/K), c (σ⁻¹ * ρ) • B ρ := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => c (σ⁻¹ * ρ) • B ρ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, hGaloisEquivariance]
    simp [Equiv.coe_mulLeft, inv_mul_cancel_left, hc]
  have hReprShift : ∀ ρ : Gal(M/K), B.repr (act2 K M (v.adicCompletion K) σ x) (σ * ρ) = c ρ := by
    intro ρ
    rw [hact, B.repr_sum_self]
    simp
  have h1 : ∀ ρ : Gal(M/K), Valued.v (c ρ - c (σ * ρ)) ≤ valuationThreshold (i + 1) := by
    intro ρ
    have := (hBasisProp (i + 1) _).1 hDiffMem8 (σ * ρ)
    rw [map_sub, Finsupp.sub_apply, hReprShift] at this
    exact this
  have hPowDiffLe : ∀ k : ℕ, Valued.v (c (σ ^ k) - c 1) ≤ valuationThreshold (i + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c (σ ^ (k + 1)) - c 1 = -(c (σ ^ k) - c (σ * σ ^ k)) + (c (σ ^ k) - c 1) := by
        rw [pow_succ']; ring
      rw [e1]
      refine Valuation.map_add_le _ ?_ ih
      rw [Valuation.map_neg]
      exact h1 _
  have hDiffLe : ∀ τ : Gal(M/K), Valued.v (c τ - c 1) ≤ valuationThreshold (i + 1) := by
    intro τ
    have hτ : τ ∈ Submonoid.powers σ := (mem_powers_iff_mem_zpowers).2 (hσ τ)
    obtain ⟨k, rfl⟩ := hτ
    exact hPowDiffLe k
  have hsum : ∑ τ : Gal(M/K), act2 K M (v.adicCompletion K) τ (c 1 • B 1) =
      ∑ τ : Gal(M/K), (fun _ => c 1) τ • B τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, hGaloisEquivariance, mul_one]
  refine ⟨c 1 • B 1, ?_, ?_⟩
  · rw [hBasisProp]
    intro τ
    rw [map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact (hBasisProp i x).1 hx 1
    · simp
  · rw [hsum, hBasisProp]
    intro τ
    rw [map_sub, Finsupp.sub_apply, B.repr_sum_self]
    exact hDiffLe τ

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
