/- Reading edition
Bounds the degrees and coefficient size of polynomials produced by repeated derivation
steps, giving explicit degree bounds of order δ⁸ and an exponential growth factor in Λ and
δ.
-/

import P.ExplicitBounds.D.DifferentialNumeratorSizeBounds

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private theorem foldl_step_degree_size_bound (M : BoundedMonicModel K δ Λ) (hδ : 1 ≤ δ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4) (A : (𝓞 K)[X][X]) (k n : ℕ)
    (hk : k + l.length ≤ 2 * δ ^ 5) (hn : n + 6 * δ ^ 3 * l.length ≤ 14 * δ ^ 8)
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (iterateModelDifferential M l A k).natDegree ≤ n + 6 * δ ^ 3 * l.length ∧
      (∀ j, ((iterateModelDifferential M l A k).coeff j).natDegree ≤ n + 6 * δ ^ 3 * l.length) ∧
      bivariateHouseNorm (iterateModelDifferential M l A k) ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * bivariateHouseNorm A := by
  induction l generalizing A k n with
  | nil => simpa [iterateModelDifferential] using ⟨hA, hA'⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.1 ≤ δ ∧ q.2 ≤ 2 * δ ^ 4 := fun q hq => hl q (by simp [hq])
    simp only [List.length_cons] at hk hn ⊢
    have hConsEq : iterateModelDifferential M (p :: l) A k = iterateModelDifferential M l
        (modelDifferentialStep M p.1 p.2 k A) (k + 1) := rfl
    obtain ⟨hd, hd'⟩ := numerator_step_degree_bounds M p.1 p.2 k n A hA hA'
    have hh := numerator_step_house_sum_le M hδ p.1 p.2 k n hp.1 hp.2 (by omega) (by nlinarith) A hA hA'
    obtain ⟨h1, h2, h3⟩ := ih hl' (modelDifferentialStep M p.1 p.2 k A) (k + 1) (n + 6 * δ ^ 3) (by omega)
        (by nlinarith) hd hd'
    rw [hConsEq]
    refine ⟨by nlinarith, fun j => by nlinarith [h2 j], ?_⟩
    calc bivariateHouseNorm (iterateModelDifferential M l (modelDifferentialStep M p.1 p.2 k A) (k + 1))
        ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * bivariateHouseNorm (modelDifferentialStep M p.1 p.2 k A) := h3
      _ ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * (Real.exp (3 * Λ + 100 * δ) * bivariateHouseNorm A) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = Real.exp (3 * Λ + 100 * δ) ^ (l.length + 1) * bivariateHouseNorm A := by ring

theorem iterated_derivation_poly_bounds (M : BoundedMonicModel K δ Λ) (hδ : 1 ≤ δ) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ 2 * δ ^ 3)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ 2 * δ ^ 3) :
    (modelDifferentialBlock M δ (2 * δ ^ 4) A).natDegree ≤ 14 * δ ^ 8 ∧
      (∀ j, ((modelDifferentialBlock M δ (2 * δ ^ 4) A).coeff j).natDegree ≤ 14 * δ ^ 8) ∧
      bivariateHouseNorm (modelDifferentialBlock M δ (2 * δ ^ 4) A) ≤ Real.exp
          ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * bivariateHouseNorm A := by
  set l := (List.range δ).flatMap fun e => (List.range (2 * δ ^ 4)).map fun i =>
      (e + 1, 2 * δ ^ 4 - i) with hl
  have hlen : l.length = 2 * δ ^ 5 := by
    simp [hl, List.length_flatMap, List.sum_replicate]
    ring
  have hmem : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4 := by
    intro p hp
    simp only [hl, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨e, he, i, -, rfl⟩ := hp
    exact ⟨by simp; omega, by simp⟩
  have hDeltaPowBound : 2 * δ ^ 3 + 6 * δ ^ 3 * (2 * δ ^ 5) ≤ 14 * δ ^ 8 := by
    have : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    nlinarith
  obtain ⟨h1, h2, h3⟩ := foldl_step_degree_size_bound M hδ l hmem A 0 (2 * δ ^ 3) (by omega)
      (by rw [hlen]; exact hDeltaPowBound) hA hA'
  rw [hlen] at h1 h2 h3
  refine ⟨h1.trans hDeltaPowBound, fun j => (h2 j).trans hDeltaPowBound, ?_⟩
  change bivariateHouseNorm (iterateModelDifferential M l A 0) ≤ _
  rw [← Real.exp_nat_mul] at h3
  convert h3 using 3
  push_cast
  ring

end ArithBounds.FunctionFieldReduction
