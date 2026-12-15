/- Reading edition
Proves matrix operators on prime-indexed subobjects are monotone, vanish for zero, are
subadditive in sums, and send powers of stable points into powers on the target index.
-/

import P.NumberFields.A.ArithmeticModelStatementsPart2

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F}
namespace ArithmeticModel2

private theorem op_mono (B : ArithmeticModel2 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toSubmoduleModel.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem op_zero_eq_bot (B : ArithmeticModel2 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toSubmoduleModel.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.op_intMatrix ℓ (0 : Matrix κ ι ℤ) S
  rw [SubmoduleModel.Sub.map_zero2] at h
  simpa [intMatrixCast] using h

private theorem op_sum_le_sup (B : ArithmeticModel2 A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toSubmoduleModel.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_zero_eq_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem single_eq_coordinate_product {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = intMatrixCast (𝓞 F) (coordinateMatrix ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * intMatrixCast (𝓞 F) (coordinateMatrix ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, coordinateMatrix, intMatrixCast, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem op_stable_pow_le (B : ArithmeticModel2 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.IsStableUnderIntegers ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [single_eq_coordinate_product, B.op_mul, B.op_mul, B.op_intMatrix, B.op_intMatrix]
  have hMapPowLe : (n.pt.1.pow ι).map (coordinateMatrix ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [SubmoduleModel.Sub.pow_unit] using SubmoduleModel.Sub.map_pow_le (coordinateMatrix ℤ fun _ : Unit => i) n.pt.1
  have hSubBound := (op_mono B ℓ _ hMapPowLe).trans (hn (t k i))
  refine (SubmoduleModel.Sub.map_mono2 _ hSubBound).trans ?_
  simpa [SubmoduleModel.Sub.pow_unit] using SubmoduleModel.Sub.map_pow_le (coordinateMatrix ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)

end ArithmeticModel2

end ArithmeticCore.NumberFields
