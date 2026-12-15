/- Reading edition
Computes the absolute coefficient sum of tensor powers, proves tensor power rearrangement
identities, and derives asymptotic restriction from exponential approximation bounds.
-/

module

public import P.Auxiliary.B.BinaryExpansionToSignedDyadic
public import P.Auxiliary.S.SignContractionApproximationTransfers
public import P.Auxiliary.T.ThresholdTransferAndExponentialDecay

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace ExponentialEstimates

noncomputable def coeffAbsSum2 (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem coeffAbsSum_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ coeffAbsSum2 T := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coeff_le_coeffAbsSum (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ coeffAbsSum2 T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem coeffAbsSum_tensorPow (n : ℕ) (T : (∀ v, Y v) → ℚ) : coeffAbsSum2 (scale2 n T) = coeffAbsSum2 T ^ n := by
  rw [coeffAbsSum2, coeffAbsSum2, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [scale2, abs_prod, Equiv.piComm]

theorem coeffAbsSum_tensorPow_le_exp (n : ℕ) (T : (∀ v, Y v) → ℚ) : coeffAbsSum2 (scale2 n T) ≤ Real.exp (coeffAbsSum2 T * n) :=
  (coeffAbsSum_tensorPow n T).trans_le (pow_le_exp_mul (coeffAbsSum_nonneg T) n)

theorem card_pi_fin_arrow (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def flattenFinEquiv (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem tensorPow_tensorPow (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    scale2 l (scale2 m T) z = scale2 (l * m) T fun v => flattenFinEquiv l m _ (z v) := by
  simp only [scale2]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [flattenFinEquiv]

theorem exists_tensorPow_mul_add_split (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v) (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, scale2 (l * m + r) S x = scale2 r S (fun v => g₀ v (x v)) * scale2 l (scale2 m S) fun v => g₁ v (x v) := by
  refine ⟨fun v x i => x (Fin.natAdd _ i), fun v x => (flattenFinEquiv l m _).symm fun i => x (Fin.castAdd r i), fun x => ?_⟩
  rw [tensorPow_tensorPow, mul_comm (scale2 r S _)]
  simp only [Equiv.apply_symm_apply, scale2, Fin.prod_univ_add]

theorem tensorPow_tensor2 (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin n → X v × Y v) :
    scale2 n (tensor2 S T) z = tensor2 (scale2 n S) (scale2 n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [scale2, tensor2, prod_mul_distrib]

theorem tensorPow_diagonalIndicator {A : Type} [DecidableEq A] (n : ℕ) :
    scale2 n (diagonalIndicator (A := A) (univ : Finset V)) = diagonalIndicator (A := Fin n → A) univ := by
  funext z
  simp only [scale2, diagonalIndicator, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end ExponentialEstimates

open ExponentialEstimates

variable {O : GrowthClass} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem SignedDyadicApprox.mono {θ acc acc' : ℝ} {J : ℕ} (h : SignedDyadicApprox θ acc J S T) (ha : acc ≤ acc') :
    SignedDyadicApprox θ acc' J S T :=
  let ⟨A, e, W, h⟩ := h
  ⟨A, e, W, fun x => (h x).trans ha⟩

theorem AsympRestricts.of_double_exp_approx (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      BoundedExpansion θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n))) (scale2 n S) (scale2 n T)) :
    AsympRestricts O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with hEtaBound11
  have hEtaPrimePos : 0 < η' := by positivity
  refine ((GrowthClass.HoldsAbove.scale_same_index (h η' hEtaPrimePos) one_le_two).conj2 (O.holdsAbove_const_le ((9 +
      4 / η' ^ 2) / η'))).mono ?_
  rintro C hC n ⟨⟨hNLower, h⟩, hn⟩ θ
  obtain ⟨a, ha, hPowDecay⟩ := exists_pow_two_decay_bound hEtaPrimePos hC (by linarith) hn
  obtain ⟨J, hIndexJ, hA⟩ := (h θ).exists_signed_dyadic_approx (hT.scale2 n) a
  refine ⟨J, hIndexJ.trans ?_, hA.mono ?_⟩
  · calc _ ≤ Real.exp (η' * n) * Real.exp (2 * (η' * n)) ^ (Fintype.card V + 1) := by gcongr
      _ = Real.exp (η * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, hEtaBound11]
        congr 1
        push_cast
        field_simp
        ring
  · have h1 : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC (by linarith)
    rw [neg_mul, neg_mul]
    exact (add_le_add le_rfl hPowDecay).trans (exp_neg_add_exp_neg_le (by linarith) le_rfl)

theorem AsympRestricts.of_exp_approx (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.HoldsAbove fun C n => ∀ θ : ℝ,
      BoundedExpansion θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (scale2 n S) (scale2 n T)) : AsympRestricts O S T :=
  AsympRestricts.of_double_exp_approx hT fun η hη => ((h η hη).conj2 (O.holdsAbove_const_le (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
    (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (linear_le_exp_of_large hη hn.2))

theorem AsympRestricts.approx (h : AsympRestricts O S T) : ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      BoundedExpansion θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (scale2 n S) (scale2 n T) := by
  refine ⟨coeffAbsSum2 T, coeffAbsSum_nonneg T, fun η hη => GrowthClass.HoldsAbove.mono (h η hη) fun C _ n hn θ => ?_⟩
  obtain ⟨J, hIndexJ, hA⟩ := hn θ
  exact (hA.to_boundedExpansion (Real.one_le_exp (mul_nonneg (coeffAbsSum_nonneg T) n.cast_nonneg))
      (coeffAbsSum_tensorPow_le_exp n T)).mono le_rfl hIndexJ le_rfl

end AuxiliaryTheory
