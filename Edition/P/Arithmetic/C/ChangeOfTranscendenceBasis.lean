/- Reading edition
Shows coordinate elements have algebraic size one, proves any extra element breaks
algebraic independence over a transcendence basis, bounds algebraic size after basis
change, and proves the basis-change statement.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Arithmetic.P.PairHeightTransferPreliminaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace ChangeOfTranscendenceBasis

theorem algOfSize_self {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    AlgOfSize2 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem not_algIndependent_option_of_basis {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (x : K) (y : Fin n → K) :
    ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x y := by
  intro h
  have h1 := h.cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg] at h1
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1
  have h2 : n + 1 ≤ n := by exact_mod_cast h1
  omega

theorem algOfSize_change_base {G : ℕ → ℕ} (hD : Size2.HasTranscendenceBound G) {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {t b y : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (hb : AlgebraicIndependent ℚ b) (hm : n + 1 ≤ m)
    (hy : ∀ l, AlgOfSize2 m b (y l)) {x : K} (hx : AlgOfSize2 m b x) : AlgOfSize2 (G m) y x := by
  let E : IndependentParameterField := ⟨K, Fin n, b, hb⟩
  refine hD E m (Option (Fin n)) (fun o => o.elim x y) ⟨?_, ?_, ?_⟩ (not_algIndependent_option_of_basis ht x y)
  · change Fintype.card (Fin n) ≤ m
    rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_option, Fintype.card_fin]
    exact hm
  · rintro (_ | l)
    exacts [hx, hy l]

end ChangeOfTranscendenceBasis

theorem change_of_transcendence_basis : ChangeOfTranscendenceBasis := by
  intro hS G G' hL hEstimates g K _ _ n z z' hSpan hz' hZPrime
  have hD : Size2.HasTranscendenceBound G := hEstimates.2.2.1
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hSpan
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  have fwd : ∀ m, g ≤ m → n + 1 ≤ m → ∀ x, AlgOfSize2 m z x → AlgOfSize2 (G m) z' x := fun m hgm hnm x hx =>
    ChangeOfTranscendenceBasis.algOfSize_change_base hD hb hz hnm (fun l =>
        EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 hgm (hZPrime l)) hx
  have hzAux : ∀ l, AlgOfSize2 (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (by omega) (z l)
      (EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (by omega) (ChangeOfTranscendenceBasis.algOfSize_self z l))
  have hgLe : ∀ b, b + 2 ≤ G b := hG.add_two_le_growth
  have hGOne : ∀ h, G (h + 1) ≤ G' h := fun h =>
    hL.le (i := 2) (show G (h + 1) ≤ G (G h) from hG.1 (by have := hgLe h; omega)) (by norm_num)
  refine ⟨⟨hz', hn.trans (hL.le (i := 0) le_rfl (by norm_num)), s, hs.trans (hL.le (i := 0) le_rfl (by norm_num)),
    w, fun l => EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (hGOne g) (fwd (g + 1) (by omega) (by omega) (w l)
      (EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (by omega) (hw l))), hgen⟩, fun h hh x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (hGOne h)
      (fwd (h + 1) (by omega) (by omega) x (EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (by omega) hx))
  · have hLower : h + 1 ≤ G (h + 1) := by have := hgLe (h + 1); omega
    have hInvSmul := ChangeOfTranscendenceBasis.algOfSize_change_base         hD hb hz' (m := G (h + 1)) (by omega)
      (fun l => EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2     (hG.1 (by omega)) (hzAux l))
      (EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2              (by omega) hx)
    refine EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2          ?_ hInvSmul
    exact hL.le (i := 3) (show G (G (h +    1)) ≤ G (G (G h)) from hG.1 (hG.1 (by have := hgLe h; omega)))
      (by norm_num)

end ArithmeticCore.ProofSteps
