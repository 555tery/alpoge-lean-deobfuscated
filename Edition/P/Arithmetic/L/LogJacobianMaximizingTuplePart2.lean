/- Reading edition
Uses a maximizer favoring units and determinant size estimates to select a tuple whose
specialized logarithmic Jacobian ratios satisfy weak and conditional strict bounds.
-/

module
public import P.Arithmetic.L.LogJacobianRatioReductionStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open Fintype (card)

namespace BoundedRatioTupleExists

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, PolynomialBoundProperties.polynomial_bound_mono h hb, he⟩

theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  simp only [RationalPoint2.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem val_one2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  simp only [RationalPoint2.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem mem_and_val_mul {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [RationalPoint2.val, ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem val_inv_of_val_ne_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, val_zero2])
  have h1 : z.val a * z.val a⁻¹ = 1 := by rw [← mem_and_val_mul z ha hi, mul_inv_cancel₀ ha0, val_one2]
  exact eq_inv_of_mul_eq_one_right h1

end BoundedRatioTupleExists

open BoundedRatioTupleExists in
theorem ratio_bounds_of_unit_maximizer : RatioTupleOfUnitMaximizer := by
  intro hIteratedEstimate G hG _ finite_of_bound hInvSize E g s γ _ c D τ₀ hc hs hD hTauHalf F _ z w hz hz₀
  have hgLe : g ≤ G g := (hG.lowerTail g).le
  have hτ : card E.τ ≤ G g := hc.1.trans hgLe
  let S : Set E.K := {f | f ∈ gen c ∧ AlgOfSize2 (G g) E.y f}
  have hfin : S.Finite := (finite_of_bound E (G g) hτ).1.subset fun f hf => hf.2
  have : Fintype S := hfin.fintype
  have hle : G^[4] (G g) ≤ G^[12] g := by
    rw [← Function.iterate_succ_apply]
    exact hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hmem : ∀ σ : Fin s → E.K, (∀ a, AlgOfSize2 (G g) E.y (σ a)) →
      logJacobianDet D σ ∈ z.A ∧ (logJacobianDet D σ)⁻¹ ∈ z.A := by
    intro σ hσ
    have h := hInvSize E (G g) s D σ hτ (hs.trans hgLe) (fun a i => alg_of_size_mono2 hgLe (hD a i)) hσ
    exact ⟨hz _ (alg_of_size_mono2 hle h.1), hz _ (alg_of_size_mono2 hle h.2)⟩
  let j : (Fin s → S) → F := fun σ => z.val (logJacobianDet D (Subtype.val ∘ σ))
  let τ₁ : Fin s → S := fun a => ⟨τ₀ a, hTauHalf a⟩
  have hj : j ≠ 0 := fun h => hz₀ (congrFun h τ₁)
  obtain ⟨σ, hSigma, hσ⟩ := hIteratedEstimate F S w s (fun f => z.val f.1) j hj
  refine ⟨Subtype.val ∘ σ, fun a => (σ a).2, fun h => hSigma ?_, hSigma, ?_⟩
  · change z.val (logJacobianDet D (Subtype.val ∘ σ)) = 0
    rw [h, val_zero2]
  intro b f hf hFrameEstimate
  let f₁ : S := ⟨f, hf, hFrameEstimate⟩
  have hUpdate : Function.update (Subtype.val ∘ σ) b f = Subtype.val ∘ Function.update σ b f₁ :=
    (Function.comp_update Subtype.val σ b f₁).symm
  have hm₁ := hmem (Subtype.val ∘ Function.update σ b f₁) fun a => (Function.update σ b f₁ a).2.2
  have hm₀ := hmem (Subtype.val ∘ σ) fun a => (σ a).2.2
  have hVal2 : z.val (logJacobianRatio D (Subtype.val ∘ σ) b f) = j (Function.update σ b f₁) * (j σ)⁻¹ := by
    rw [logJacobianRatio, hUpdate, div_eq_mul_inv, mem_and_val_mul z hm₁.1 hm₀.2, val_inv_of_val_ne_zero2 z hm₀.1 hm₀.2 hSigma]
  have hpos : 0 < w (j σ) := w.pos hSigma
  rw [hVal2, map_mul, map_inv₀, ← div_eq_mul_inv]
  exact ⟨(div_le_one hpos).2 (hσ b f₁).1, fun h1 h2 => (div_lt_one hpos).2 ((hσ b f₁).2 h1 h2)⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
