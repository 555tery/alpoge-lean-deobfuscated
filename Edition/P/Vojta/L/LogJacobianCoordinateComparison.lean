/- Reading edition
Combines the polynomial chain rule, nonvanishing of coordinates and a lifted growth bound
in a conditional comparison involving logarithmic Jacobians.
-/

module

public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.S.SingleCoordinateFrameExchange

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial
open Fintype (card)

namespace LogJacobianComparisonStatement

theorem bounded_mono73 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono73 h hb, hz⟩

theorem growth_succ_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hPowLe⟩, hle⟩ := hG
  have hGrowthLe3 : ∀ b, b + 1 ≤ G b := fun b =>
    ((Nat.le_succ (b + 1)).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hPowLe b)
  have auxiliaryBlockCompatibility : id ≤ G := fun b => (Nat.le_succ b).trans (hGrowthLe3 b)
  calc G (g + 1) ≤ G (G g) := hmono (hGrowthLe3 g)
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := by exact Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 97 (G^[2] g)
    _ = G^[99] g := by rw [← Function.iterate_add_apply]
    _ ≤ G' g := hle g

theorem derivation_aeval_eq_sum_pderiv16 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    have aux : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, aux, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem ne_zero_of_log_jacobian_det_ne_zero4 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : logJacobianDet D u ≠ 0) (i : Fin s) : u i ≠ 0 := fun h0 =>
  hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

end LogJacobianComparisonStatement

open LogJacobianComparisonStatement in
theorem log_jacobian_comparison_of_chain_rule : LogJacobianComparisonStatement := by
  intro G G' hG hL g X τ γ ι _ _ _ y c w hS η η' i₀ hAtomCount2 hη hHalf heq
  let E : IndependentParameterField := ⟨X.K, τ, y, hS.indep⟩
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η with hz
  have hcard := hS.card_le
  have hc : E.StructuralData (g + 1) c :=
    ⟨by change card τ ≤ g + 1; omega, by omega, fun j => alg_of_size_mono2 (Nat.le_succ g) (hS.size.1 j)⟩
  have hzAux6 : E.StructuralData (g + 1) z := by
    refine ⟨by change card τ ≤ g + 1; omega, by simp; omega, fun o => ?_⟩
    cases o with
    | none => exact alg_of_size_mono2 (Nat.le_succ g) (hAtomCount2 i₀).2
    | some i => exact alg_of_size_mono2 (Nat.le_succ g) (hAtomCount2 i).1
  have hOneLe : ¬ AlgebraicIndependent X.κ z := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hS.base] at hOneLe
  obtain ⟨P, hPb, hP0, j, hj⟩ := hL.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc hzAux6 hOneLe
  have hRealization : ∀ Q, evaluationHom2 c z Q = aeval (Sum.elim c z) Q := fun Q => by
    simp [evaluationHom2, aeval_eq_eval₂Hom, algebraMap_int_eq]
  have hc0 : ∀ a k, X.D a (c k) = 0 := fun a k =>
    X.vertical a (c k) (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have := derivation_aeval_eq_sum_pderiv16 (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at this
    simpa [hc0] using this.symm
  obtain ⟨auxiliaryBlockCompatibility, hZeroTerm⟩ := Derivations2.logDerivDet_exchange_relation X.D η η' i₀ hη hHalf heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (hZeroTerm h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at auxiliaryBlockCompatibility
    exact hnone ((mul_eq_zero.mp auxiliaryBlockCompatibility).resolve_left (mul_ne_zero hHalf (ne_zero_of_log_jacobian_det_ne_zero4 X.D hHalf i₀)))
  refine ⟨P, bounded_mono73 (growth_succ_le_lift hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [hRealization]; exact hP0
  · rw [hRealization]; exact hnone
  · rw [hRealization]; exact hsome
  · rw [hRealization, hRealization]; exact auxiliaryBlockCompatibility


end ArithmeticCore.V.Vojta.Field
