/- Reading edition
Builds valuation threshold bounds and proves that the filtration of the completed tensor
product spanned by Galois conjugates of an integral α contains 1 and is multiplicative up
to a fixed shift c.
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

private theorem valuationThreshold_mul (a b : ℤ) : valuationThreshold a * valuationThreshold b = valuationThreshold (a + b) := by
  unfold valuationThreshold
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

private theorem exists_le_valuation_bound_neg (w : WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, w ≤ valuationThreshold (-(n : ℤ)) := by
  induction w using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe x =>
    refine ⟨(Multiplicative.toAdd x).toNat, ?_⟩
    unfold valuationThreshold
    rw [WithZero.coe_le_coe, neg_neg]
    exact Multiplicative.toAdd_le.mp (by simp)

private theorem valuation_bound_neg_mono {a b : ℕ} (h : a ≤ b) :
    valuationThreshold (-(a : ℤ)) ≤ valuationThreshold (-(b : ℤ)) := by
  unfold valuationThreshold
  rw [WithZero.coe_le_coe, neg_neg, neg_neg]
  exact Multiplicative.toAdd_le.mp (by simpa using h)

private theorem exists_uniform_valuationThreshold_bound {ι : Type} [Fintype ι] (f : ι → WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, ∀ i, f i ≤ valuationThreshold (-(n : ℤ)) := by
  choose g hg using fun i => exists_le_valuation_bound_neg (f i)
  exact ⟨Finset.univ.sup g, fun i =>
    (hg i).trans (valuation_bound_neg_mono (Finset.le_sup (Finset.mem_univ i)))⟩

omit [IsGalois K M] in
private theorem tmul_mem_localShiftPoint_of_bounds (α : M) (b : Module.Basis Gal(M/K) K M)
    (hb : ∀ σ, b σ = σ α) (m : M) (e k : ℤ)
    (hm : ∀ σ, Valued.v (algebraMap K (v.adicCompletion K) (b.repr m σ)) ≤ valuationThreshold e)
    (x : v.adicCompletion K) (hx : Valued.v x ≤ valuationThreshold k) :
    x ⊗ₜ[K] m ∈ galoisOrbitLattice K M v α (e + k) := by
  rw [← b.sum_repr m, TensorProduct.tmul_sum]
  refine AddSubgroup.sum_mem _ fun σ _ => ?_
  rw [← TensorProduct.smul_tmul, hb σ]
  refine AddSubgroup.subset_closure ⟨b.repr m σ • x, σ, ?_, rfl⟩
  rw [Algebra.smul_def, map_mul, ← valuationThreshold_mul]
  exact mul_le_mul' (hm σ) hx

theorem exists_localShiftPoint_mul_shift (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) :
    ∃ c : ℕ, (1 : (v.adicCompletion K ⊗[K] M)) ∈ galoisOrbitLattice K M v α (-(c : ℤ)) ∧
      ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ galoisOrbitLattice K M v α i → y ∈ galoisOrbitLattice K M v α j →
        x * y ∈ galoisOrbitLattice K M v α (i + j - c) := by
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ σ, b σ = σ α := fun σ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  obtain ⟨c₁, hc₁⟩ := exists_uniform_valuationThreshold_bound
    (fun σ : Gal(M/K) => Valued.v (algebraMap K (v.adicCompletion K) (b.repr 1 σ)))
  obtain ⟨c₂, hc₂⟩ := exists_uniform_valuationThreshold_bound
    (fun p : Gal(M/K) × Gal(M/K) × Gal(M/K) =>
      Valued.v (algebraMap K (v.adicCompletion K) (b.repr (p.1 α * p.2.1 α) p.2.2)))
  refine ⟨max c₁ c₂, ?_, ?_⟩
  · rw [Algebra.TensorProduct.one_def]
    have h := tmul_mem_localShiftPoint_of_bounds (v := v) α b hb 1 (-(max c₁ c₂ : ℕ) : ℤ) 0
      (fun σ => (hc₁ σ).trans (valuation_bound_neg_mono (le_max_left _ _))) 1
      (by simp [valuationThreshold])
    simpa using h
  · intro i j x y hx hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, τ, ha, rfl⟩ := hx
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a', ρ, ha', rfl⟩ := hy
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        have h := tmul_mem_localShiftPoint_of_bounds (v := v) α b hb (τ α * ρ α) (-(max c₁ c₂ : ℕ) : ℤ) (i + j)
          (fun σ => (hc₂ (τ, ρ, σ)).trans (valuation_bound_neg_mono (le_max_right _ _))) (a * a')
          (by rw [map_mul, ← valuationThreshold_mul]; exact mul_le_mul' ha ha')
        have he : (-(max c₁ c₂ : ℕ) : ℤ) + (i + j) = i + j - (max c₁ c₂ : ℕ) := by ring
        rwa [he] at h
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | neg y _ hy => rw [mul_neg]; exact neg_mem hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
