/- Reading edition
Defines partial transfers that apply truncated power sums along chains, and proves they
compose from single coordinate additions. Derives contraction bounds for partial transfers
by induction on total chain length.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.E (IntegerObservable)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace LayeredContractionConclusion

variable {A : LocalExpansionData} {n : ℕ} {ι : Type}

theorem pointwise_lift_comp {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    mapFirstCoordinate (C := C) (ψ ∘ φ) = mapFirstCoordinate ψ ∘ mapFirstCoordinate φ := rfl

theorem pointwise_lift_id {σ C : Type} : mapFirstCoordinate (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : ValueContext A n) (dep : ι → ℕ)

def partialShear4 (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : LayeredIndex K dep → ℤ) : LayeredIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (chainIndex K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem partialShear_zero2 (u : ℤ) : partialShear4 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [partialShear4]
  | inr x => rfl

theorem partialTransfer_full_eq_chainPowerSum (τ : ι → ℝ≥0) (u : ℤ) :
    partialShear4 K dep u (fun β => slotExponent K τ (G.SignedDigitExpansion.slot β)) = chainPowerSum K dep τ u := by
  funext v x
  cases x <;> rfl

theorem chainIndex_succ2 (β : SignedDigitExpansion dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    chainIndex K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem partialTransfer_chainIndex (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : LayeredIndex K dep → ℤ)
    (β : SignedDigitExpansion dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    partialShear4 K dep u c v (chainIndex K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (chainIndex K dep β k) := by
  cases i with
  | zero => simp [partialShear4, chainIndex]
  | succ j =>
    rw [chainIndex_succ2 β (by omega)]
    simp only [partialShear4]
    simp only [hi, ↓reduceIte]

theorem partialShear_add_single2 [DecidableEq ι] (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (β : SignedDigitExpansion dep)
    (hc : c β < K.Q ^ 13 + 1) :
    partialShear4 K dep u (c + Pi.single β 1) =
      singleCoordinateShear (chainIndex K dep β (c β + 1)) (chainIndex K dep β (c β)) u ∘ partialShear4 K dep u c := by
  funext v x
  have hr := chainIndex_succ2 (K := K) β hc
  simp only [Function.comp_apply, singleCoordinateShear]
  by_cases hx : x = chainIndex K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, partialTransfer_chainIndex u c v β le_rfl hc.le, hr]
    simp only [partialShear4, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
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
      have hIff : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : SignedDigitExpansion dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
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
      simp only [partialShear4]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, hIff.mpr h1, ↓reduceIte]
      · have h2 := mt hIff.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem contraction_of_partialTransfer [Fintype ι] [DecidableEq ι] (hDecomp33 : singleStepContractionLaws) {K : ValueContext A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (additionLawsExistIff : LayeredChainIndexLaws K dep τ) {q : Nat.Primes}
    (Z : LayeredIndex K dep × K.C → IntegerObservable) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hDataZ : ∀ α, Loc (Z α))
    (hStepDistLe : ∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot β) →
      HasAdaptedRenamingWithSmallDisplacement Z pt (mapFirstCoordinate (singleCoordinateShear (chainIndex K dep β (i + 1)) (chainIndex K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : SignedDigitExpansion dep → ℕ), (∀ β, c β ≤ slotExponent K τ (G.SignedDigitExpansion.slot β)) → ∑ β, c β = N →
      HasAdaptedRenamingWithSmallDisplacement Z pt (mapFirstCoordinate (partialShear4 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨hMono, -, hcomp, -⟩ := hDecomp33 Z pt hDataZ
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [partialShear_zero2, pointwise_lift_id] using hMono
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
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
    rw [← pointwise_lift_comp, ← partialShear_add_single2 u c₀ β hQ, ← hsplit] at hFiberEstimate4
    convert hFiberEstimate4 using 1 <;> push_cast <;> ring

end LayeredContractionConclusion

open LayeredContractionConclusion in
theorem layered_contraction_reduction : partialShearReduction := by
  intro hBase hDecomp33 A n ι _ _ K dep τ hTau hDepSpec q Z pt u p δ hDataZ hp hδ hStepDistLe
  have additionLawsExistIff := hBase K dep τ hTau hDepSpec
  obtain ⟨-, hmono, -, -⟩ := hDecomp33 Z pt hDataZ
  have hN : ∑ β : SignedDigitExpansion dep, slotExponent K τ (G.SignedDigitExpansion.slot β) ≤ K.Q ^ 15 :=
    calc ∑ β : SignedDigitExpansion dep, slotExponent K τ (G.SignedDigitExpansion.slot β) ≤ ∑ _β : SignedDigitExpansion dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (additionLawsExistIff.hRowBounds _).2.1
      _ = Fintype.card (DigitLayerIndex K dep) := by simp [DigitLayerIndex, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := additionLawsExistIff.card.2.1
  have hN' : ((∑ β : SignedDigitExpansion dep, slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have hFiberEstimate4 := contraction_of_partialTransfer hDecomp33 additionLawsExistIff Z pt u hDataZ (fun β i hi => hStepDistLe β i hi) _
    (fun β => slotExponent K τ (G.SignedDigitExpansion.slot β)) (fun _ => le_rfl) rfl
  rw [partialTransfer_full_eq_chainPowerSum] at hFiberEstimate4
  exact hmono _ _ _ _ _ hFiberEstimate4 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
