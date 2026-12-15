/- Reading edition
Shows the general tower base locus statement reduces to the normalized case, by rescaling
coordinates with nonzero factors and using weighted homogeneity so vanishing and a nonzero
Jacobian survive.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open NumberField Height MvPolynomial Module

namespace NormalizedCaseReduction

section InfiniteDepthScaling
variable {F : Type} [Field F]

def bidegreeScale (a b : F) (d : Bool → ℕ) : F := a ^ d true * b ^ d false

theorem bool_monomial_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (d : Bool → ℕ) : bidegreeScale a b d ≠ 0 := by
  simp [bidegreeScale, ha, hb]

theorem prod_bool_monomial_pow_eq_weight {ι : Type} (a b : F) (ω : ι → Bool → ℕ) (m : ι →₀ ℕ) :
    m.prod (fun l k => bidegreeScale a b (ω l) ^ k) = bidegreeScale a b (Finsupp.weight ω m) := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    bidegreeScale, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  simp only [mul_comm]

end InfiniteDepthScaling

section Eval
variable {ι F : Type} [Field F]

theorem aeval_scaled_eq_mul_of_const_weight (P : MvPolynomial ι ℤ) (w x : ι → F) (g : F)
    (hg : ∀ m, P.coeff m ≠ 0 → m.prod (fun l k => w l ^ k) = g) :
    aeval (fun l => w l * x l) P = g * aeval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hg m (mem_support_iff.mp hm)]
  simp only [mul_pow, Finsupp.prod_mul]
  ring

theorem aeval_scaled_pderiv_mul_eq (P : MvPolynomial ι ℤ) (w x : ι → F) (g : F)
    (hg : ∀ m, P.coeff m ≠ 0 → m.prod (fun l k => w l ^ k) = g) (j : ι) :
    aeval (fun l => w l * x l) (pderiv j P) * w j = g * aeval x (pderiv j P) := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, pderiv_monomial, aeval_monomial, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases hj : m j = 0
  · simp [hj]
  · rw [← hg m (mem_support_iff.mp hm)]
    have hsplit : m.prod (fun l k => w l ^ k) = (m - Finsupp.single j 1).prod (fun l k => w l ^ k) * w j := by
      conv_lhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp [Finsupp.prod_single_index]
    rw [hsplit]
    simp only [mul_pow, Finsupp.prod_mul]
    ring

end Eval

section State
variable {κ τ F : Type} [Field F]

def sideScale (a b : F) (l : κ ⊕ τ) : F := bidegreeScale a b (Pi.single l.isLeft 1)

theorem sum_elim_smul_eq_scale_mul (a b : F) (c : κ → F) (z : τ → F) :
    Sum.elim (a • c) (b • z) = fun l => sideScale a b l * Sum.elim c z l := by
  funext l
  cases l <;> simp [sideScale, bidegreeScale]

theorem prod_scale_pow_of_weighted_homogeneous {P : MvPolynomial (κ ⊕ τ) ℤ} {k : Bool → ℕ}
    (hk : P.IsWeightedHomogeneous (fun l => Pi.single (Sum.isLeft l) 1) k) (a b : F) (m : κ ⊕ τ →₀ ℕ)
    (hm : P.coeff m ≠ 0) : m.prod (fun l e => sideScale a b l ^ e) = bidegreeScale a b k := by
  rw [← hk hm]
  exact prod_bool_monomial_pow_eq_weight a b _ m

variable [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

def rescaledState {c : κ → F} {z : τ → F} {n : ℕ} (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : NonsingularRelationSystem Sum.isLeft (Sum.elim (a • c) (b • z)) n where
  D := S.D
  R := S.R
  small := S.small
  base := S.base
  zero l hl := by
    obtain ⟨k, hk⟩ := (S.small l hl).1
    rw [sum_elim_smul_eq_scale_mul, aeval_scaled_eq_mul_of_const_weight _ _ _ _ (prod_scale_pow_of_weighted_homogeneous hk a b), S.zero l hl, mul_zero]
  jacobian := by
    classical
    choose k hk using fun i : S.D => (S.small i.1 i.2).1
    have hw : ∀ l : κ ⊕ τ, sideScale a b l ≠ 0 := fun l => bool_monomial_ne_zero ha hb _
    have hM : (Matrix.of fun i j : S.D => aeval (Sum.elim (a • c) (b • z)) (pderiv j.1 (S.R i.1))) =
        Matrix.diagonal (fun i : S.D => bidegreeScale a b (k i)) *
          (Matrix.of fun i j : S.D => aeval (Sum.elim c z) (pderiv j.1 (S.R i.1))) *
          Matrix.diagonal (fun j : S.D => (sideScale a b j.1)⁻¹) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, sum_elim_smul_eq_scale_mul,
        eq_mul_inv_iff_mul_eq₀ (hw j.1)]
      exact aeval_scaled_pderiv_mul_eq _ _ _ _ (prod_scale_pow_of_weighted_homogeneous (hk i) a b) j.1
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => bool_monomial_ne_zero ha hb _) S.jacobian)
      (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hw j.1))


end State

theorem exists_scalar_normalizing {κ F : Type} [Field F] (c : κ → F) :
    ∃ a : F, a ≠ 0 ∧ (a • c = 0 ∨ ∃ k, (a • c) k = 1) := by
  by_cases h : ∃ k, c k ≠ 0
  · obtain ⟨k, hk⟩ := h
    exact ⟨(c k)⁻¹, inv_ne_zero hk, Or.inr ⟨k, by simp [hk]⟩⟩
  · simp only [not_exists, not_not] at h
    exact ⟨1, one_ne_zero, Or.inl (by ext k; simp [h])⟩

end NormalizedCaseReduction

theorem normalized_case_reduction_holds : NormalizedCaseReduction := by
  intro hN κ τ F _ _ _ _ _ _ c z n S s hcard hs hD
  obtain ⟨a, ha, hc⟩ := NormalizedCaseReduction.exists_scalar_normalizing c
  have hb : (z s)⁻¹ ≠ 0 := inv_ne_zero hs
  have h := hN κ τ F (a • c) ((z s)⁻¹ • z) n (NormalizedCaseReduction.rescaledState S ha hb) s hcard
    (by simp [hs]) hc hD
  rwa [logHeight_smul_eq_logHeight _ hb, logHeight_smul_eq_logHeight _ ha] at h

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
