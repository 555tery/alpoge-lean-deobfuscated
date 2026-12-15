/- Reading edition
For a finite Galois extension tensored with a field F, proves Galois-fixed elements come
from F, so traces and norms over the Galois group lie in the image of F.
-/

import Mathlib
import P.Analytic.T.TensorProductArithmeticNorm
import P.Analytic.T.TensorArithmeticActionLaws

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

private theorem trace_mem_range_algebraMap [FiniteDimensional K M] [IsGalois K M] (y : F ⊗[K] M) :
    ∑ τ : M ≃ₐ[K] M, act2 K M F τ y ∈ Set.range (algebraMap F (F ⊗[K] M)) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c m =>
    refine ⟨algebraMap K F (Algebra.trace K M m) * c, ?_⟩
    simp only [arithmetic_action_tmul]
    rw [← TensorProduct.tmul_sum, ← _root_.trace_eq_sum_automorphisms,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    refine ⟨a' + b', ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ha', hb']

theorem fixed_mem_range_algebraMap [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M)
    (hx : ∀ τ : M ≃ₐ[K] M, act2 K M F τ x = x) : ∃ c : F, x = algebraMap F (F ⊗[K] M) c := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : M, Algebra.trace K M n ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := (_root_.traceForm_nondegenerate K M).1 1 (fun n => by simpa using h n)
    exact one_ne_zero h1
  set m₀ : M := algebraMap K M (Algebra.trace K M n)⁻¹ * n with hMZeroDef
  have hm₀ : Algebra.trace K M m₀ = 1 := by
    rw [hMZeroDef, ← Algebra.smul_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  have hsum : ∑ τ : M ≃ₐ[K] M, τ m₀ = 1 := by
    rw [← _root_.trace_eq_sum_automorphisms, hm₀, map_one]
  obtain ⟨c, hc⟩ := trace_mem_range_algebraMap (K := K) (M := M) (F := F) (x * (1 ⊗ₜ[K] m₀))
  refine ⟨c, ?_⟩
  rw [hc]
  simp only [map_mul, hx, arithmetic_action_tmul]
  rw [← Finset.mul_sum, ← TensorProduct.tmul_sum, hsum, ← Algebra.TensorProduct.one_def, mul_one]

theorem norm_mem_range_algebraMap [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M) :
    ∃ c : F, norm2 K M F x = algebraMap F (F ⊗[K] M) c := by
  classical
  apply fixed_mem_range_algebraMap
  intro ρ
  unfold norm2
  rw [map_prod]
  simp only [← arithmetic_action_mul2]
  exact Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ (fun _ => rfl)

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
