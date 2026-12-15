/- Reading edition
Decomposes the chain transfer operator into elementary single-step shears via partial
transfers and inductively propagates approximate renaming-action realization bounds across
all chains.
-/

import P.ExplicitBounds.C.ChainIndexWeightsAndShears
import P.ExplicitBounds.A.ApproximateMoveCompositionAndShears

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

section Partial
variable (K dep)

private def partialTransfer (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : ExtendedFrameIndex K dep → ℤ) :
    ExtendedFrameIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (chainIndex K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

private def chainStepShear (u : ℤ) (β : SignedDigitExpansion dep) (i : ℕ) (v : ExtendedFrameIndex K dep → ℤ) :
    ExtendedFrameIndex K dep → ℤ :=
  Function.update v (chainIndex K dep β (i + 1)) (v (chainIndex K dep β (i + 1)) + u * v (chainIndex K dep β i))

variable {K dep}

omit [Fintype ι] [DecidableEq ι] in
private theorem partialTransfer_zero (u : ℤ) : partialTransfer K dep u 0 = id := by
  funext v x
  cases x <;> simp [partialTransfer]

omit [Fintype ι] [DecidableEq ι] in
private theorem partialTransfer_stepCount_eq_transfer (u : ℤ) :
    partialTransfer K dep u (fun β => chainLength2 K τ (G.SignedDigitExpansion.slot β)) = chainPrefixTransform K dep τ u := by
  funext v x
  cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem chainIndex_succ_of_lt (β : SignedDigitExpansion dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    chainIndex K dep β (i + 1) = .inl (β, ⟨i, h⟩) :=
  chainIndex_inl_eq (β, ⟨i, h⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem partialTransfer_chainIndex_of_le (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : ExtendedFrameIndex K dep → ℤ)
    (β : SignedDigitExpansion dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    partialTransfer K dep u c v (chainIndex K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (chainIndex K dep β k) := by
  cases i with
  | zero => simp [partialTransfer, chainIndex]
  | succ j =>
    rw [chainIndex_succ_of_lt β (by omega)]
    simp [partialTransfer, hi]

omit [Fintype ι] in
private theorem partialTransfer_add_single (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (β : SignedDigitExpansion dep)
    (hc : c β < K.Q ^ 13 + 1) :
    partialTransfer K dep u (c + Pi.single β 1) =
      chainStepShear K dep u β (c β) ∘ partialTransfer K dep u c := by
  funext v x
  have hr := chainIndex_succ_of_lt (K := K) β hc
  simp only [Function.comp_apply, chainStepShear]
  by_cases hx : x = chainIndex K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, partialTransfer_chainIndex_of_le u c v β le_rfl hc.le, hr]
    simp only [partialTransfer, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β + 1 - k = c β - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have hSuccLeAddSingleIff : (i' : ℕ) + 1 ≤ (c + Pi.single β 1 : SignedDigitExpansion dep → ℕ) β' ↔ (i' : ℕ) + 1 ≤ c β' := by
        by_cases hb : β' = β
        · subst hb
          have hIndexNeCount : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [partialTransfer, hSuccLeAddSingleIff]
    · rfl

private theorem approxRealizes_partialTransfer (hs : DepthWeightBounds K dep τ) {q : Nat.Primes}
    {Z : ExtendedFrameIndex K dep → IntRandomVariable} {pt : A.X q} {u : ℤ} {p δ : ℝ} (hDataZ : ∀ α, Loc (Z α))
    (hStepDistLe : ∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ chainLength2 K τ (G.SignedDigitExpansion.slot β) →
      realizesMove Z pt (chainStepShear K dep u β i) p δ) (N : ℕ) :
    ∀ c : SignedDigitExpansion dep → ℕ, (∀ β, c β ≤ chainLength2 K τ (G.SignedDigitExpansion.slot β)) → ∑ β, c β = N →
      realizesMove Z pt (partialTransfer K dep u c) (N * p) (N * δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl : c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [partialTransfer_zero] using realizes_identity
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra! imported_bound_spec
      simp [imported_bound_spec] at hsum
    set c₀ := Function.update c β (c β - 1)
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hReducedSumEqN : ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have hReducedCountBound : ∀ β', c₀ β' ≤ chainLength2 K τ (G.SignedDigitExpansion.slot β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop : c₀ β + 1 ≤ chainLength2 K τ (G.SignedDigitExpansion.slot β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (stepCount_bounds hs (G.SignedDigitExpansion.slot β)).2.1
      omega
    have hComposite3 := (ih c₀ hReducedCountBound hReducedSumEqN).comp hDataZ (hStepDistLe β (c₀ β) htop)
    rw [← partialTransfer_add_single u c₀ β hQ, ← hsplit] at hComposite3
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]

end Partial

theorem approxRealizes_transfer (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) {q : Nat.Primes}
    {Z : ExtendedFrameIndex K dep → IntRandomVariable} {pt : A.X q} {u : ℤ} {p δ : ℝ} (hDataZ : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hStepDistLe : ∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ chainLength2 K τ (G.SignedDigitExpansion.slot β) → realizesMove Z pt
      (fun v => Function.update v (chainIndex K dep β (i + 1))
        (v (chainIndex K dep β (i + 1)) + u * v (chainIndex K dep β i))) p δ) :
    realizesMove Z pt (chainPrefixTransform K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ) := by
  have hN : ∑ β : SignedDigitExpansion dep, chainLength2 K τ (G.SignedDigitExpansion.slot β) ≤ K.Q ^ 15 :=
    calc ∑ β : SignedDigitExpansion dep, chainLength2 K τ (G.SignedDigitExpansion.slot β) ≤ ∑ _β :
        SignedDigitExpansion dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (stepCount_bounds hs _).2.1
      _ = Fintype.card (ChainPosition K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q ^ 15 := (card_indexTypes_le_pow h hs).2.1
  have hN' : ((∑ β : SignedDigitExpansion dep, chainLength2 K τ (G.SignedDigitExpansion.slot β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have hComposite3 := approxRealizes_partialTransfer hs hDataZ hStepDistLe _ _ (fun _ => le_rfl) rfl
  rw [partialTransfer_stepCount_eq_transfer] at hComposite3
  exact hComposite3.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end ArithBounds.InfiniteDepthScaling
