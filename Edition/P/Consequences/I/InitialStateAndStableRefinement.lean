/- Reading edition
Constructs a standard initial state with constant residue data and combines decomposition
and counting hypotheses to obtain a stable state under small sumset and product set
bounds.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma valuation_sub_lower_bound_trans {q : HeightOneSpectrum (𝓞 K)} {n : ℤ} {x y z : K} (hxz : x ≠ z)
    (h₁ : n ≤ valuationOrder2 q (x - y)) (h₂ : n ≤ valuationOrder2 q (y - z)) : n ≤ valuationOrder2 q (x - z) := by
  by_cases hxy : x - y = 0
  · rwa [sub_eq_zero.1 hxy]
  by_cases hyz : y - z = 0
  · rwa [← sub_eq_zero.1 hyz]
  have hxSubNe : x - z ≠ 0 := sub_ne_zero.2 hxz
  have hWitness : ∀ t : K, t ≠ 0 → q.valuation K t ≠ 0 := fun t ht => (Valuation.ne_zero_iff _).2 ht
  have hsum : x - z = (x - y) + (y - z) := by ring
  have hle := (q.valuation K).map_add (x - y) (y - z)
  rw [← hsum] at hle
  unfold valuationOrder2 at h₁ h₂ ⊢
  rcases le_max_iff.1 hle with h | h
  · have := (WithZero.log_le_log (hWitness _ hxSubNe) (hWitness _ hxy)).2 h
    omega
  · have := (WithZero.log_le_log (hWitness _ hxSubNe) (hWitness _ hyz)).2 h
    omega

private lemma residue_subset_of_order_bounds {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ} {x x' : K}
    (h : ∀ q, n q ≤ valuationOrder2 q (x - x') ∧ n q ≤ valuationOrder2 q (x' - x)) (q : HeightOneSpectrum (𝓞 K)) :
    localBallFamily P n x q ⊆ localBallFamily P n x' q := by
  unfold localBallFamily
  split_ifs
  · rintro y (rfl | hy)
    · exact Or.inr (h q).1
    · by_cases hyx : y = x'
      · exact Or.inl hyx
      · exact Or.inr (valuation_sub_lower_bound_trans hyx hy (h q).1)
  · exact subset_rfl

private lemma residue_eq_of_order_bounds {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ}
    {x x' : K} (h : ∀ q, n q ≤ valuationOrder2 q (x - x') ∧ n q ≤ valuationOrder2 q (x' - x)) : localBallFamily P n x =
        localBallFamily P n x' :=
  funext fun q => (residue_subset_of_order_bounds h q).antisymm (residue_subset_of_order_bounds (fun q => (h q).symm) q)

private lemma initial_residue_constant (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) {a a' : K} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    localBallFamily P (fun q => -∑ p ∈ A ×ˢ A, |valuationOrder2 q (p.1 - p.2)|) a =
      localBallFamily P (fun q => -∑ p ∈ A ×ˢ A, |valuationOrder2 q (p.1 - p.2)|) a' := by
  refine residue_eq_of_order_bounds fun q => ?_
  have key : ∀ p ∈ A ×ˢ A, -∑ p ∈ A ×ˢ A, |valuationOrder2 q (p.1 - p.2)| ≤ valuationOrder2 q (p.1 - p.2) := fun p hp =>
    (neg_le_neg (single_le_sum (f := fun p : K × K => |valuationOrder2 q (p.1 - p.2)|) (fun _ _ => abs_nonneg _) hp)).trans
      (neg_abs_le _)
  exact ⟨key (a, a') (mem_product.2 ⟨ha, ha'⟩), key (a', a) (mem_product.2 ⟨ha', ha⟩)⟩

private lemma initial_state_standard (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (hA : A.Nonempty)
    (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (baseSetoid : Setoid K) : (SumProductState.initialState3 A n₀ baseSetoid).IsStandard P A C :=
  ⟨subset_rfl, hA, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ c _ _ => baseSetoid.iseqv.refl c⟩

theorem exists_stable_state_of_small_growth : ExistsStuckState := by
  intro hLocalCover3 exists_disjoint_cover hCount4 η κ R₀ K _ _ P A B C N baseSetoid hη hEtaLe hκ hCeilBound
      hR₀ hA hB hC hNonneg hCNonneg hAN hBN hScaled hP _
    hLogBound3 hLogNormBound hstart hAB hAC
  obtain ⟨L, hL, hdisj, hcover, hTotalBound2⟩ := exists_disjoint_cover hLocalCover3 (η / 70) κ R₀ K P A B C
    (SumProductState.initialState3 A (fun q => -∑ p ∈ A ×ˢ A, |valuationOrder2 q (p.1 - p.2)|) baseSetoid)
        (by positivity) hκ hCeilBound hB hC hP
    (initial_state_standard P A C hA _ baseSetoid)
  by_contra hno
  push Not at hno
  exact hCount4 hLocalCover3 η κ R₀ K P A B C N _ baseSetoid L hη hEtaLe hκ hCeilBound hR₀ hA hB hC hNonneg
      hCNonneg hAN hBN hScaled hLogBound3 hLogNormBound
    hstart hAB hAC (fun a ha a' ha' => initial_residue_constant P A ha ha')
    (fun τ hτ => ⟨(hL τ hτ).1, (hL τ hτ).2.2.2.1, ((hL τ hτ).2.2.2.2.2).resolve_left (hno τ (hL τ hτ).2.2.2.1)⟩)
    hdisj hcover hTotalBound2

end ArithmeticResults.SumProduct2
