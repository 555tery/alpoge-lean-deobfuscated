/- Reading edition
Proves that admissibility transfers to a larger size parameter when the original growth
function dominates sufficiently many iterates of the target function.
-/

module
public import P.Vojta.S.SpecializationAndVolumeBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7
open StatementData NumberField MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field

private theorem ht_rat_nonneg (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem bounded_mono46 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono46 h hb, hz⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx

private theorem has_small_aux_polynomial_mono2 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (he : e ≤ e') (hr : r ≤ r') (h : ArithmeticCore.V.HasBoundedRelation e r t) : ArithmeticCore.V.HasBoundedRelation e' r' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hr, hz⟩

namespace GaussianRayAgreement
variable (X : GaussianRayAgreement)

private theorem size_mono17 {g g₁ : ℕ} (h : g ≤ g₁) (hX : X.Size2 g) : X.Size2 g₁ := by
  obtain ⟨hi, hb, ht, hc, ⟨h1, h2, h3⟩⟩ := hX
  exact ⟨hi, hb, ht, hc.trans h, fun j => alg_of_size_mono2 h (h1 j), fun l => alg_of_size_mono2 h (h2 l),
    fun i => alg_of_size_mono2 h (h3 i)⟩

private theorem coordinate_height_bound_mono {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (hIndexJ : 0 ≤ J) (hX : X.CoordinateHeightBound g J) : X.CoordinateHeightBound g₁ J := by
  have hm : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hIndexJ
  exact ⟨fun l => (hX.1 l).trans hm, fun i => (hX.2 i).trans hm⟩

private theorem polynomial_bound_antitone {N N₁ : ℕ} {J : ℝ} (h : N₁ ≤ N) (hX : X.SmallHeight N J) : X.SmallHeight N₁ J := by
  refine ⟨(Nat.cast_le.mpr h).trans hX.1, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (ht_rat_nonneg _)).trans (hX.2 k)

private theorem exceptional_or_low_relation_mono {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (hX : X.ExceptionalOrSmallAuxPolynomial e r) : X.ExceptionalOrSmallAuxPolynomial e' r' :=
  hX.imp (exceptional_mono he) (has_small_aux_polynomial_mono2 he hr)

end GaussianRayAgreement

theorem specialization_growth_transfer : AdmissibleSpecializationTransfer := by
  intro G G' X g g₁ k J hG hg hg₁ hG' ⟨hsize, hLowerBound16, g', hg', hPolyBound, hExit⟩
  have hIndexJ : 0 ≤ J := (Nat.cast_nonneg _).trans hPolyBound.1
  have h₁ : g₁ ≤ G^[k] g' := hg₁.trans (hG.iterate_growth_le_tower le_rfl hg')
  have h₂ : G (g' + g₁) ≤ G' g' := by
    have hs : g' + g₁ ≤ G^[k + 1] g' := hG.val_add_le (hG.le_growth_iterate k g') h₁
    exact ((hG.growth_le_step hs).trans (hG.iterate_growth_le_tower (by omega) le_rfl)).trans (hG' g' hg')
  have h₃ : G g₁ ≤ G' g :=
    ((hG.growth_le_step hg₁).trans (hG.iterate_growth_le_tower (by omega) le_rfl)).trans (hG' g le_rfl)
  have h₄ : J / ((g' + g₁ : ℕ) + 1 : ℝ) ≤ J / (g' + 1 : ℝ) :=
    div_le_div_of_nonneg_left hIndexJ (by positivity) (by push_cast; linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)])
  refine ⟨X.size_mono17 hg hsize, X.coordinate_height_bound_mono hg hIndexJ hLowerBound16, g' + g₁, by omega, X.polynomial_bound_antitone h₂ hPolyBound,
    fun hx => hExit (X.exceptional_or_low_relation_mono h₃ h₄ hx)⟩
