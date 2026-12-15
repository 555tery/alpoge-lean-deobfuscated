/- Reading edition
Reindexes mixed big tensor products by fiber multiplicities, proves height restriction
monotonicity for tensor powers, and combines these to bound mixed products of tensor-power
restricted factors.
-/

module

public import P.Auxiliary.S.SumHeightRestrictionAlgebra

@[expose] public section

open Finset

namespace AuxiliaryTheory.AsympRestriction

open ExponentialEstimates

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem intRestricts_bigTensor_const {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    IntRestricts (bigTensor (X := fun _ : κ => X) fun _ => T) (scale2 (Fintype.card κ) T) :=
  IntRestricts.sub' (fun _ x i => x ((Fintype.equivFin κ).symm i)) fun x =>
    ((Fintype.equivFin κ).symm.prod_comp fun k => T fun v => x v k).symm

theorem intRestricts_bigTensor_pow_pair (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    IntRestricts (bigTensor fun i => scale2 (n i) (tensor2 (scale2 (a i) S) (scale2 (c i) T)))
      (tensor2 (scale2 (∑ i, n i * a i) S) (scale2 (∑ i, n i * c i) T)) := by
  have hcard : ∀ b : ι → ℕ, Fintype.card (Σ i, Fin (n i) × Fin (b i)) = ∑ i, n i * b i := fun b => by simp
  rw [← hcard, ← hcard]
  refine IntRestricts.trans (IntRestricts.sub' (fun _ x => (fun k => (x k.1 k.2.1).1 k.2.2, fun k => (x k.1 k.2.1).2 k.2.2))
    fun x => ?_) ((intRestricts_bigTensor_const S).tensor2 (intRestricts_bigTensor_const T))
  simp only [bigTensor, scale2, tensor2, prod_mul_distrib, Fintype.prod_sigma, Fintype.prod_prod_type]

def count2 {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem sum_count_mul {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) : ∑ i, count2 ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [count2]

theorem sum_count {j : ℕ} (ω : Fin j → ι) : ∑ i, count2 ω i = j := by
  simpa using sum_count_mul ω fun _ => 1

theorem exists_fiber_reindex_bigTensor {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (count2 ω i) → X v, ∀ x,
      bigTensor (X := fun _ => X) (fun l => B (ω l)) x = bigTensor (fun i => scale2 (count2 ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ x i k => x ((Fintype.equivFin {l // ω l = i}).symm k), fun x => ?_⟩
  rw [bigTensor, ← Fintype.prod_fiberwise ω]
  refine prod_congr rfl fun i _ => ?_
  rw [← (Fintype.equivFin {l // ω l = i}).symm.prod_comp]
  exact prod_congr rfl fun k _ => by rw [((Fintype.equivFin {l // ω l = i}).symm k).2]

variable [Nonempty V]

theorem heightRestricts_tensorPow_of_le {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    HeightRestricts (Real.exp (coeffAbsSum2 T * n)) (scale2 m T) (scale2 n T) := by
  refine (HeightRestricts.power_le_power hT.1 hT.2 (abs_coeff_le_coeffAbsSum T) h).mono ((pow_le_exp_mul
      (coeffAbsSum_nonneg T) _).trans ?_)
  gcongr
  exacts [coeffAbsSum_nonneg T, Nat.sub_le _ _]

theorem SumHeightRestricts.fixedMultiplicityTensor {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), SumHeightRestricts (K i * Real.exp (η * n)) (H ^ n) (scale2 n (B i)) (scale2 n (tensor2
        (scale2 (a i) S) (scale2 (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    SumHeightRestricts ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (coeffAbsSum2 S * α) * Real.exp (coeffAbsSum2 T * β)))
      (bigTensor (X := fun _ => X) fun l => B (ω l)) (tensor2 (scale2 α S) (scale2 β T)) := by
  obtain ⟨g, hg⟩ := exists_fiber_reindex_bigTensor ω B
  rw [← sum_count_mul] at hα hβ
  have key := (((SumHeightRestricts.bigTensor fun i => h i (count2 ω i)).trans_intRestricts
      (intRestricts_bigTensor_pow_pair S T _ a c)).intRestricts_trans
    ((heightRestricts_tensorPow_of_le hS hα).tensor2 (heightRestricts_tensorPow_of_le hT hβ))).sub2 g hg
  rwa [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, prod_pow_eq_pow_sum, sum_count] at key

end AuxiliaryTheory.AsympRestriction
