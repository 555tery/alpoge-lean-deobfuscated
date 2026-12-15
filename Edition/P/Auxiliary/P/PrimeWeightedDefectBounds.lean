/- Reading edition
Bounds a log-prime weighted sum of value defects by h + j for integral tensors with a
spreading gain hypothesis, both directly and after tensoring with auxiliary prime-indexed
factors, and builds a prime-indexed functional.
-/

module

public import P.Auxiliary.P.PrimePowerCongruenceHeightBound
public import P.Auxiliary.S.StabilizedPadicTensorValuation
import P.Auxiliary.P.PrimeWeightedValuationDeficitBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem prime_sum_tensor_defect_le (C : MinimalFlatLiouvilleData) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 :
    T ≠ 0) (y : V → EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {spreadMargin j h G : ℝ} (hMarginPos : 0 < spreadMargin) (hj : 0 ≤ j)
    (hG : Flat.halfSupportIntegral y ≤ G) (hGPos3 : 0 < G) (hSpreadGain : HasUniformSpreadGain T y (C.F.val
        (mkLabeled T y) - spreadMargin) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → DiagonalProductData V) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled (tensor2 T (z ℓ).toTensor2) y) -
        asymptoticValuation C.F.toTensorValuation ℓ G (tensor2 T (z ℓ).toTensor2) y) ≤
      h + j := by
  have _ : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := DiagonalProductData.exists_equivalent_big_tensor fun ℓ : S => z ℓ
  obtain ⟨ord, hOrd, ht⟩ := SequentialTensorBounds.exists_injective_order_min t
  have hTensorCertificate : SequentialTensorBounds.HasSequentialCertificate (tensor2 T w.toTensor2) y ord (h + 0) (j + 0)
      {F | C.F.val (mkLabeled (tensor2 T w.toTensor2) y) - spreadMargin ≤ F.val (mkLabeled (tensor2 T w.toTensor2) y)} := by
    refine (SequentialTensorBounds.certificate_of_fiber_sum_bound hOrd ht A hA (fun F hF =>
        hSpreadGain F ?_) hh).tensor2 (SequentialTensorBounds.certificate_diagonal_product hOrd w) h0
        w.diagonal_product_ne_zero
    rw [Set.mem_ofPred_eq, C.F.mul _ _ y h0 w.diagonal_product_ne_zero, F.mul _ _ y h0 w.diagonal_product_ne_zero,
        SequentialTensorBounds.flat_val_diagonal_product_eq F C.F] at hF
    linarith
  rw [add_zero, add_zero] at hTensorCertificate
  refine le_trans (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ))
    (hTensorCertificate.sum_log_mul_deficit_le C (hT.tensor2 w.curve_coordinates_integral_over_x)
        (tensor_ne_zero h0 w.diagonal_product_ne_zero) hMarginPos hj hG hGPos3 hS)
  exact SequentialTensorBounds.deficit_tensor_le_diagonal_product (hS ℓ hℓ) ((C.F.g_eq_half_support_integral
      y).trans_le hG) hGPos3 hw h0 ⟨ℓ, hℓ⟩

theorem pairModel_property (C : MinimalFlatLiouvilleData) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V →
    EuclideanPlane) {G : ℝ} (hG : Flat.halfSupportIntegral y ≤ G)
    (hGPos3 : 0 < G) : ShiftChainCondition C.F.toTensorValuation ℓ G y := by
  intro z
  let one : (V → Unit) → ℚ := diagonalIndicator univ
  have hOneApply : ∀ x, one x = 1 := fun x => by simp [one, diagonalIndicator]
  have hSpreadGain : HasUniformSpreadGain one y (C.F.val (mkLabeled one y) - 1) (Real.log (univ : Finset Unit).card - 0) := fun F _ => by
    simpa using diagonal_indicator_growth_bound (M := Unit) F univ_nonempty y
  have hA := prime_sum_tensor_defect_le C (integral_diagonal _) (diagonal_ne_zero _) y (Classical.arbitrary V) univ
      (fun _ _ => mem_univ _)
    (h := 0) one_pos le_rfl hG hGPos3 hSpreadGain (fun a => by simp [diagonalIndicator]) {ℓ} (by simpa) fun _ => z
  have he : Equivalent (tensor2 one z.toTensor2) z.toTensor2 :=
    Equivalent.of_equiv3 (fun _ => Equiv.punitProd _) fun x => by simp [tensor2, hOneApply]
  have hd := SequentialTensorBounds.valuation_deficit_congr hℓ ((C.F.g_eq_half_support_integral y).trans_le
      hG) hGPos3 he z.diagonal_product_ne_zero
  rw [sum_singleton, add_zero, ← SequentialTensorBounds.totalIntegralDrop, hd, SequentialTensorBounds.totalIntegralDrop] at hA
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hA (Real.log_pos (by exact_mod_cast hℓ.one_lt)))

theorem prime_sum_defect_le (C : MinimalFlatLiouvilleData) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V →
    EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {spreadMargin j h G : ℝ} (hMarginPos : 0 < spreadMargin) (hj : 0 ≤ j)
    (hG : Flat.halfSupportIntegral y ≤ G) (hGPos3 : 0 < G) (hSpreadGain : HasUniformSpreadGain T y (C.F.val
        (mkLabeled T y) - spreadMargin) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled T y) - diagonalStabilizedCost C.F.toTensorValuation ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz (ℓ : ℕ) : ∃ z : DiagonalProductData V, asymptoticValuation C.F.toTensorValuation ℓ G (tensor2 T z.toTensor2) y -
      C.F.val (mkLabeled z.toTensor2 y) <
      diagonalStabilizedCost C.F.toTensorValuation ℓ G T y + ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : DiagonalProductData V, r = asymptoticValuation C.F.toTensorValuation ℓ G
          (tensor2 T z.toTensor2) y - C.F.val (mkLabeled z.toTensor2 y)})
      ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ hε
    exact ⟨z, hz⟩
  choose z hz using hz
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled T y) - diagonalStabilizedCost C.F.toTensorValuation ℓ G T y) ≤
      ∑ ℓ ∈ S, (Real.log ℓ *
      (C.F.val (mkLabeled (tensor2 T (z ℓ).toTensor2) y) - asymptoticValuation C.F.toTensorValuation ℓ G
          (tensor2 T (z ℓ).toTensor2) y) + Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [← mul_add, C.F.mul _ _ y h0 (z ℓ).diagonal_product_ne_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith [prime_sum_tensor_defect_le C hT h0 y t A hA hMarginPos hj hG hGPos3 hSpreadGain hh S hS z]

def _root_.AuxiliaryTheory.MinimalFlatLiouvilleData.primeLocalFunctional (C : MinimalFlatLiouvilleData)
    [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → EuclideanPlane)
    (hy : 0 < Flat.halfSupportIntegral y) : WeightedValuationBounds V :=
  PlanarValuation.primeLocalFunctional hℓ (C.F.g_eq_half_support_integral y).le hy (pairModel_property C hℓ y le_rfl hy)

end AuxiliaryTheory.PlanarValuation
