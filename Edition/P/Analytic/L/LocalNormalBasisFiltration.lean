/- Reading edition
Uses a normal basis element to build a decreasing Galois-stable filtration of the
completed tensor product by valuation thresholds, compatible with scalar multiplication
and with trivial intersection.
-/

import Mathlib
import P.Analytic.L.LocalTensorNormSubgroups
import P.Analytic.T.TensorArithmeticActionLaws

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private lemma tmul_eq_smul_one_tmul2 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : v.adicCompletion K) (m : M) :
    c ⊗ₜ[K] m = c • ((1 : v.adicCompletion K) ⊗ₜ[K] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma valuationThreshold_antitone2 (i j : ℤ) (h : i ≤ j) : valuationThreshold j ≤ valuationThreshold i := by
  unfold valuationThreshold
  exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (neg_le_neg h))

private lemma valuationThreshold_add (i j : ℤ) : valuationThreshold (i + j) = valuationThreshold i * valuationThreshold j := by
  unfold valuationThreshold
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

private lemma eq_zero_of_le_all_thresholds (a : WithZero (Multiplicative ℤ)) (h : ∀ j : ℤ, a ≤ valuationThreshold j) :
    a = 0 := by
  by_contra ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  have hb := h (-(Multiplicative.toAdd b) + 1)
  unfold valuationThreshold at hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd] at hb
  omega

theorem exists_normal_basis_filtration (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) :
    ∃ B : Module.Basis Gal(M/K) (v.adicCompletion K) (v.adicCompletion K ⊗[K] M),
      (∀ τ, B τ = 1 ⊗ₜ[K] τ α) ∧ ∀ (j : ℤ) (x : (v.adicCompletion K ⊗[K] M)),
        x ∈ galoisOrbitLattice K M v α j ↔ ∀ τ, Valued.v (B.repr x τ) ≤ valuationThreshold j := by
  classical
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  let B := Algebra.TensorProduct.basis (v.adicCompletion K) b
  have hB : ∀ τ, B τ = 1 ⊗ₜ[K] τ α := fun τ => by
    simp [B, b, Algebra.TensorProduct.basis_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨B, hB, fun j x => ?_⟩
  have hReprTensor : ∀ (c : v.adicCompletion K) τ, B.repr (c ⊗ₜ[K] τ α) = Finsupp.single τ c := by
    intro c τ
    rw [tmul_eq_smul_one_tmul2 K M v, ← hB, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, τ, hc, rfl⟩ := hy
      intro σ
      rw [hReprTensor, Finsupp.single_apply]
      split_ifs
      · exact hc
      · simp
    | zero => intro σ; simp
    | add y z _ _ hy hz =>
      intro σ
      rw [map_add, Finsupp.add_apply]
      exact (Valuation.map_add _ _ _).trans (max_le (hy σ) (hz σ))
    | neg y _ hy =>
      intro σ
      rw [map_neg, Finsupp.neg_apply, Valuation.map_neg]
      exact hy σ
  · intro hx
    rw [← B.sum_repr x]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, τ, hx τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem localShiftPoint_galois_stable (α : M) (σ : Gal(M/K)) (j : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ galoisOrbitLattice K M v α j) : act2 K M (v.adicCompletion K) σ x ∈ galoisOrbitLattice K M v α j := by
  unfold galoisOrbitLattice at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, τ, hc, rfl⟩ := hy
    rw [arithmetic_action_tmul]
    exact AddSubgroup.subset_closure ⟨c, σ * τ, hc, by rw [AlgEquiv.mul_apply]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

theorem localShiftPoint_antitone (α : M) {i j : ℤ} (h : i ≤ j) : galoisOrbitLattice K M v α j ≤ galoisOrbitLattice K M v α i := by
  unfold galoisOrbitLattice
  refine AddSubgroup.closure_mono ?_
  rintro y ⟨c, τ, hc, rfl⟩
  exact ⟨c, τ, hc.trans (valuationThreshold_antitone2 i j h), rfl⟩

theorem smul_mem_of_valuation_le (α : M) (i j : ℤ) (c : v.adicCompletion K) (hc : Valued.v c ≤ valuationThreshold i)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ galoisOrbitLattice K M v α j) : c • x ∈ galoisOrbitLattice K M v α (i + j) := by
  unfold galoisOrbitLattice at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, τ, hd, rfl⟩ := hy
    refine AddSubgroup.subset_closure ⟨c * d, τ, ?_, ?_⟩
    · rw [Valuation.map_mul, valuationThreshold_add]
      exact mul_le_mul' hc hd
    · rw [TensorProduct.smul_tmul', smul_eq_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact neg_mem hy

theorem eq_zero_of_mem_all_localShiftPoint (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : ∀ j, x ∈ galoisOrbitLattice K M v α j) : x = 0 := by
  obtain ⟨B, -, hB⟩ := exists_normal_basis_filtration (v := v) α hα
  have h : ∀ τ, B.repr x τ = 0 := fun τ =>
    (Valuation.zero_iff _).1 (eq_zero_of_le_all_thresholds _ fun j => (hB j x).1 (hx j) τ)
  rw [← B.sum_repr x]
  simp [h]

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
