/- Reading edition
Factors partial integer transfers into successive chain shears and combines their
contraction estimates with errors proportional to the total number of steps.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable (K : ValueContext d n) (dep : ι → ℕ)

def partialShear3 (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : LayeredIndex K dep → ℤ) : LayeredIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (chainIndex K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

def elementaryRowAdd (u : ℤ) (β : SignedDigitExpansion dep) (i : ℕ) (v : LayeredIndex K dep → ℤ) : LayeredIndex K dep → ℤ :=
  Function.update v (chainIndex K dep β (i + 1)) (v (chainIndex K dep β (i + 1)) + u * v (chainIndex K dep β i))

variable {K dep}

theorem partialShear_zero (u : ℤ) : partialShear3 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [partialShear3]
  | inr x => rfl

theorem partialShear_full_eq (τ : ι → ℝ≥0) (u : ℤ) :
    partialShear3 K dep u (fun β => slotExponent K τ (G.SignedDigitExpansion.slot β)) = chainPowerSum K dep τ u := by
  funext v x
  cases x <;> rfl

theorem chainIndex_succ (β : SignedDigitExpansion dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    chainIndex K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem partialShear_apply_chain (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : LayeredIndex K dep → ℤ) (β : SignedDigitExpansion dep)
    {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    partialShear3 K dep u c v (chainIndex K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (chainIndex K dep β k) := by
  cases i with
  | zero => simp [partialShear3, chainIndex]
  | succ j =>
    rw [chainIndex_succ β (by omega)]
    simp only [partialShear3]
    rw [if_pos hi]

theorem partialShear_add_single (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (β : SignedDigitExpansion dep) (hc : c β < K.Q ^ 13 + 1) :
    partialShear3 K dep u (c + Pi.single β 1) = elementaryRowAdd K dep u β (c β) ∘ partialShear3 K dep u c := by
  funext v x
  have hr := chainIndex_succ (K := K) β hc
  simp only [Function.comp_apply, elementaryRowAdd]
  by_cases hx : x = chainIndex K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, partialShear_apply_chain u c v β le_rfl hc.le, hr]
    simp only [partialShear3, Pi.add_apply, Pi.single_eq_same, le_refl, if_true,
      show ¬ (c β + 1 ≤ c β) from by omega, if_false]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hSingleAddLeIff : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : SignedDigitExpansion dep → ℕ) β') ↔ ((i' : ℕ) + 1 ≤ c β') := by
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
        · simp [Pi.single_apply, hb]
      simp only [partialShear3]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · rw [if_pos h1, if_pos (hSingleAddLeIff.mpr h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (hSingleAddLeIff.mp h))]

end

theorem contraction_of_partialShear (hComp26 : singleStepContractionLaws) {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (additionLawsExistIff : ChainLayout K dep τ) {q : Nat.Primes} (Z : LayeredIndex K dep → IntegerObservable) (pt : A.X q) (u : ℤ) {p δ : ℝ}
    (hDataZ : ∀ α, Loc (Z α))
    (hStepDistLe : ∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot β) → HasAdaptedRenamingWithSmallDisplacement Z pt (elementaryRowAdd K dep u β i) p δ) :
    ∀ (N : ℕ) (c : SignedDigitExpansion dep → ℕ), (∀ β, c β ≤ slotExponent K τ (G.SignedDigitExpansion.slot β)) → ∑ β, c β = N →
      HasAdaptedRenamingWithSmallDisplacement Z pt (partialShear3 K dep u c) (N * p) (N * δ) := by
  obtain ⟨comparisonData, -, hcomp, -⟩ := hComp26 (A := A) (q := q) Z pt hDataZ
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [partialShear_zero] using comparisonData
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra imported_bound_spec
      push_neg at imported_bound_spec
      simp [imported_bound_spec] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hSumReduced : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hReducedLe : ∀ β', c₀ β' ≤ slotExponent K τ (G.SignedDigitExpansion.slot β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hReducedSuccEq : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot β) := hReducedSuccEq ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (additionLawsExistIff.hRowBounds (G.SignedDigitExpansion.slot β)).2.1
      omega
    have hFiberEstimate4 := hcomp _ _ _ _ _ _ (ih c₀ hReducedLe hSumReduced) (hStepDistLe β (c₀ β) htop)
    rw [← partialShear_add_single u c₀ β hQ, ← hsplit] at hFiberEstimate4
    convert hFiberEstimate4 using 1 <;> push_cast <;> ring

theorem shearStep_holds : ShearStepReduction := by
  intro hInitial hConstruct hComp26 A d n ι _ _ K dep τ hTransport hKey q Z pt u p δ hDataZ hp hδ hStepDistLe
  have additionLawsExistIff := hConstruct K dep τ hTransport hKey
  obtain ⟨-, hmono, -, -⟩ := hComp26 (A := A) (q := q) Z pt hDataZ
  have hN : ∑ β : SignedDigitExpansion dep, slotExponent K τ (G.SignedDigitExpansion.slot β) ≤ K.Q ^ 15 :=
    calc ∑ β : SignedDigitExpansion dep, slotExponent K τ (G.SignedDigitExpansion.slot β) ≤ ∑ _β : SignedDigitExpansion dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (additionLawsExistIff.hRowBounds _).2.1
      _ = Fintype.card (DigitLayerIndex K dep) := by simp [DigitLayerIndex, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := additionLawsExistIff.card.2.1
  have hN' : ((∑ β : SignedDigitExpansion dep, slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hN
  have hFiberEstimate4 := contraction_of_partialShear hComp26 additionLawsExistIff Z pt u hDataZ (fun β i hi => hStepDistLe β i hi) _
    (fun β => slotExponent K τ (G.SignedDigitExpansion.slot β)) (fun _ => le_rfl) rfl
  rw [partialShear_full_eq] at hFiberEstimate4
  exact hmono _ _ _ _ _ hFiberEstimate4 (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end ArithmeticCore.E.InfiniteDepthScaling
