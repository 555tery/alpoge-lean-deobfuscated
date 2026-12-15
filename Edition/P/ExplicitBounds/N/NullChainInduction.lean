/- Reading edition
Proves by induction along a chain of polynomials, each controlled by the previous one plus
relations and generators, that the final member lies in the last null stage.
-/

import P.ExplicitBounds.I.InitialProductNullMembership
import P.ExplicitBounds.I.InterpolatedProductStepMembership
import P.ExplicitBounds.I.InterpolatedProductWeightBounds

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem mem_null_succ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k j : ℕ} {rel : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → CoordPolynomial K fun _ : ι => n} {x : CoordPolynomial K fun _ : ι => n}
    (h₁ : x ∈ weightAtMost p (fun _ : ι => n) K 1 k) (h₂ : x ∈ weightAtMost p (fun _ : ι => n) K τ (γ j))
    (h₃ : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ ArithmeticCore.relationSpace p K n k rel ⊔
      ArithmeticCore.null p K n k rel τ γ U j) * weightAtMost p (fun _ : ι => n) K 1 k) :
    x ∈ ArithmeticCore.null p K n k rel τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h₁, h₂⟩, (Submodule.mem_iInf _).2 h₃⟩)

private theorem null_chain_induction {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k d lowerWeight : ℕ} {rel : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → CoordPolynomial K fun _ : ι => n} (F : ℕ → CoordPolynomial K fun _ : ι => n) (hd : 1 ≤ d)
    (hk : 2 * lowerWeight ≤ k)
    (h₀ : F 0 ∈ (ArithmeticCore.null p K n k rel τ γ U 1 ⊔ ArithmeticCore.relationSpace p K n k rel) *
      weightAtMost p (fun _ : ι => n) K 1 (lowerWeight : ℝ))
    (hStepDistLe : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ ArithmeticCore.relationSpace p K n k
        rel ⊔
      Submodule.span K {F j}) * weightAtMost p (fun _ : ι => n) K 1 (lowerWeight : ℝ))
    (hIndexWeightEq : ∀ j, 1 ≤ j → j ≤ d → F j ∈ weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ weightAtMost p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ ArithmeticCore.null p K n k rel τ γ U (d + 1) := by
  have hWeightAtMostLe : weightAtMost p (fun _ : ι => n) K 1 (lowerWeight : ℝ) ≤ weightAtMost p _ K 1 (k : ℝ) :=
    weight_at_most_mono3 (by exact_mod_cast (by omega : lowerWeight ≤ k))
  suffices ∀ j, 1 ≤ j → j ≤ d → F j ∈ ArithmeticCore.null p K n k rel τ γ U (j + 1) from this d hd le_rfl
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hjBound
    obtain ⟨hDegreeAux, hTotalDegLe⟩ := hIndexWeightEq (j + 1) (by omega) hjBound
    refine mem_null_succ hDegreeAux hTotalDegLe fun f => ?_
    set S := Submodule.span K {U (j + 1) f} ⊔ ArithmeticCore.relationSpace p K n k rel ⊔
      ArithmeticCore.null p K n k rel τ γ U (j + 1)
    have hF : Submodule.span K {F j} * weightAtMost p _ K 1 (lowerWeight : ℝ) ≤ S * weightAtMost p _ K 1 (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · calc Submodule.span K {F 0} * weightAtMost p _ K 1 (lowerWeight : ℝ)
            ≤ (ArithmeticCore.null p K n k rel τ γ U 1 ⊔ ArithmeticCore.relationSpace p K n k rel) *
                weightAtMost p _ K 1 (lowerWeight : ℝ) *
                weightAtMost p _ K 1 (lowerWeight : ℝ) :=
              mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 h₀) le_rfl
          _ = (ArithmeticCore.null p K n k rel τ γ U 1 ⊔ ArithmeticCore.relationSpace p K n k rel) *
                (weightAtMost p _ K 1 (lowerWeight : ℝ) * weightAtMost p _ K 1 (lowerWeight : ℝ)) := mul_assoc _ _ _
          _ ≤ S * weightAtMost p _ K 1 (k : ℝ) :=
              mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                ((weightAtMost_mul_le _ _).trans (weight_at_most_mono3 (by exact_mod_cast (by omega : lowerWeight + lowerWeight ≤ k))))
      · exact mul_le_mul'
          ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega)) |>.trans le_sup_right) hWeightAtMostLe
    have hle : (Submodule.span K {U (j + 1) f} ⊔ ArithmeticCore.relationSpace p K n k rel ⊔ Submodule.span K {F
        j}) *
        weightAtMost p _ K 1 (lowerWeight : ℝ) ≤ S * weightAtMost p _ K 1 (k : ℝ) := by
      rw [Submodule.sup_mul]
      exact sup_le (mul_le_mul' le_sup_left hWeightAtMostLe) hF
    exact hle (hStepDistLe j (by omega) f)

theorem interpolated_chain_mem_null (p : ℕ) [Fact p.Prime] (d r m k lowerWeight : ℕ) (τ :
    ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) (γ : ℕ →
    ℝ)
    (g : ℕ → ℕ) (F : ℕ → CoordPolynomial (PrimeFieldClosure p) (uniformDepthProd d r m)) (hd : 1 ≤ d) (hk : 2 * lowerWeight ≤ k)
    (h₀ : F 0 ∈ (ArithmeticCore.HeightElimination.relationNullSubmodule p (PrimeFieldClosure p) d r m k τ γ g 1 ⊔
        relationSubspaceProd p (PrimeFieldClosure p) d r m
        k) *
      weightAtMost p (uniformDepthProd d r m) _ 1 (lowerWeight : ℝ))
    (hStepDistLe : ∀ j < d, F (j + 1) ∈
      (Submodule.span (PrimeFieldClosure p) {(∏ i, wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (X
          (ArithmeticCore.HeightElimination.AuxVar2.c, i))) ^ g
          (j + 1)} ⊔
          relationSubspaceProd p (PrimeFieldClosure p) d r m k ⊔ Submodule.span (PrimeFieldClosure p) {F j}) *
        weightAtMost p (uniformDepthProd d r m) _ 1 (lowerWeight : ℝ))
    (hIndexWeightEq : ∀ j, 1 ≤ j → j ≤ d → F j ∈ weightAtMost p (uniformDepthProd d r m) _ 1 (k : ℝ) ∧
      F j ∈ weightAtMost p (uniformDepthProd d r m) _ (fun x => τ x.1) (γ j)) :
    F d ∈ ArithmeticCore.HeightElimination.relationNullSubmodule p (PrimeFieldClosure p) d r m k τ γ g (d + 1) :=
  null_chain_induction F hd hk h₀ (fun j hj _ => hStepDistLe j hj) hIndexWeightEq

theorem algebraic_step_of_aux_and_split : ArithmeticCore.HeightElimination.nullMembershipStatement := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨hr₂, hκ, -⟩ := encode_dominates_parameters s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, hLocalSpec⟩ := hC p (PrimeFieldClosure p) (r ^ 2) (by omega) (by omega)
  refine ⟨cExponent d κ δ, mExponent d κ, ?_⟩
  rw [← interpolatedProduct_full_eq (PrimeFieldClosure p) d r κ δ h]
  exact interpolated_chain_mem_null p d r m k (ArithmeticCore.HeightElimination.requiredDegree d r s l m κ /
      2) τ (ArithmeticCore.HeightElimination.indicatorWeight d r s l m κ τ)
      (ArithmeticCore.HeightElimination.vanishingOrders d s l m κ)
    (fun j => wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (interpolatedProduct
        (PrimeFieldClosure p) d r h κ δ j)) hd (by omega)
    (interpolatedProduct_zero_mem s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ hLocalSpec τ hτ)
    (fun j hj => interpolatedProduct_succ_mem s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    fun j hj₁ hj₂ =>
      have hF := interpolatedProduct_weight_bounds s l m κ d r hd hr p h δ hh hδ τ hτ j hj₁ hj₂
      ⟨mem_weight_at_most_of_le hF.1 (by exact_mod_cast hk), hF.2⟩

end ArithBounds.AlgebraicStep
