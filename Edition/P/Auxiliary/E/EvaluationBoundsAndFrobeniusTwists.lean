/- Reading edition
Bounds a scaled degree by an evaluation of a kernel vector for invertible two-by-two
matrices, and shows evaluations transform by scaling under Frobenius lifts and iterated
Frobenius twists.
-/

module

public import P.Auxiliary.S.SupportFiltrationTransformations
import P.Auxiliary.H.HasseDerivativeJetBounds
import P.Auxiliary.P.PolynomialActionJetMoments
import P.Auxiliary.F.FrobeniusTwistProductSections

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem degree_div_le_eval (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.IsAdapted (kernelVector g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : SaturatedFiltration M) :
    D.supportFiltration.genericInner c / ξ ≤ c.localPairing g (ξ⁻¹ • D.supportFiltration.eval2 (kernelVector g)) :=
        PolynomialAction.degree_div_le_eval hg D hk hoff hξ h0 c
theorem height_bound_of_offdiag (hM : M.mass2 = 1) (D : Data2 M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.IsAdapted (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : IsIntegerStep z' R') : let x := (D.eval2 (-g 0 1, g 0 0)).center2
    norm2 x ^ 2 / ξ - dist z'.center2 (ξ⁻¹ • x) * norm2 x ≤
      (D.h hM).truncatedLocalPairing g z' R' - z'.mean2 * ∑ v, (D.z v).mean2 := by
  have := PolynomialAction.localPairing_lower_bound hg D hk hoff hξ h0 hM z'
  rw [D.supportFiltration.localPairing_eq_truncated hg hz, kernelVector, D.supportFiltration_degree_eq_sum hoff.1,
      D.supportFiltration_eval_of_adapted hoff] at this
  exact le_sub_iff_add_le.2 this
theorem eval_frobeniusLift (Λ : FrobeniusData K) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.supportFiltration.eval2 p = (Λ.q : ℝ≥0) • D.supportFiltration.eval2 (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.action_eq_iff_eventually, Λ.action_eq_iff_eventually]
  exact PolynomialAction.genericFiber_frobenius_noRadius (PolynomialAction.isFrobeniusPower_of_data Λ) D D' (fun v a =>
      (hg v a).trans (Λ.action_eq_iff_eventually _)) hz hp
theorem iterateFrobenius2 (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data2 M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.supportFiltration.eval2 p = ((P : ℝ≥0) ^ i) • D.supportFiltration.eval2 (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  simpa only [Nat.cast_pow] using PolynomialAction.genericFiber_frobenius_noRadius
      (PolynomialAction.isFrobeniusPower_prime_pow P i) D D' hg (by simpa only [Nat.cast_pow] using hz) hp
end LocalModels
end AuxiliaryTheory
