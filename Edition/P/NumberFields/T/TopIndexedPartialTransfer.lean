/- Reading edition
Variant of partial transfers where coordinates switch to full chain power sums once a top
threshold is reached. Proves lift functoriality, evaluation along chains, and the
contraction bound by induction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.E (IntegerObservable)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace LayeredContractionConclusion

variable {A : LocalExpansionData} {n : ℕ} {ι : Type}

theorem empty_slot_lift_comp {σ : Type} {r : ℕ} (φ ψ : (σ → ℤ) → σ → ℤ) : mapEmptyColumn (r := r) (ψ ∘ φ) = mapEmptyColumn ψ ∘ mapEmptyColumn φ := by
  funext v l
  by_cases h : l.2 = ∅ <;> simp [mapEmptyColumn, h]

theorem empty_slot_lift_id {σ : Type} {r : ℕ} : mapEmptyColumn (r := r) (id : (σ → ℤ) → σ → ℤ) = id := by
  funext v ⟨α, I⟩
  by_cases h : I = ∅ <;> simp [mapEmptyColumn, h]

section
variable (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

def partialShear5 (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : LayeredIndex K dep → ℤ) : LayeredIndex K dep → ℤ
  | .inl x => if top K τ (G.SignedDigitExpansion.slot x.1) ≤ c x.1 + x.2 then chainPowerSum K dep τ u v (.inl x) else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep τ}

theorem partialShear_zero3 (u : ℤ) : partialShear5 K dep τ u 0 = id := by
  funext v x
  cases x with
  | inl x => simp +contextual [partialShear5, chainPowerSum, not_lt.2]
  | inr x => rfl

theorem partialTransfer_top_eq_chainPowerSum (u : ℤ) : partialShear5 K dep τ u (fun β => top K τ (G.SignedDigitExpansion.slot β)) = chainPowerSum K dep τ u := by
  funext v x
  cases x with
  | inl x => exact if_pos (Nat.le_add_right _ _)
  | inr x => rfl

variable [Fintype ι] (additionLawsExistIff : LayeredChainIndexLaws K dep τ)
include additionLawsExistIff

theorem partialShear_chainIndex (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (v : LayeredIndex K dep → ℤ) (β : SignedDigitExpansion dep) {i : ℕ}
    (hT : i ≤ top K τ (G.SignedDigitExpansion.slot β)) : partialShear5 K dep τ u c v (chainIndex K dep τ β i) =
      if i ≤ c β then ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (chainIndex K dep τ β k) else v (chainIndex K dep τ β i) := by
  cases i with
  | zero => simp [partialShear5, chainIndex]
  | succ j =>
    obtain ⟨x, hx⟩ : ∃ x, chainIndex K dep τ β (j + 1) = .inl x := ⟨_, rfl⟩
    obtain ⟨rfl, -, e⟩ := additionLawsExistIff.chainIndexInlSpec _ _ x hT hx
    simp only [hx, partialShear5, chainPowerSum, ← e, Nat.add_le_add_iff_right, Nat.add_sub_cancel,
      show (x.2 : ℕ) < j + 1 + x.2 by omega, ↓reduceIte]

theorem partialShear_add_single3 [DecidableEq ι] (u : ℤ) (c : SignedDigitExpansion dep → ℕ) (β : SignedDigitExpansion dep)
    (hc : c β + 1 ≤ top K τ (G.SignedDigitExpansion.slot β)) : partialShear5 K dep τ u (c + Pi.single β 1) =
      singleCoordinateShear (chainIndex K dep τ β (c β + 1)) (chainIndex K dep τ β (c β)) u ∘ partialShear5 K dep τ u c := by
  funext v x
  simp only [Function.comp_apply, singleCoordinateShear]
  by_cases hx : x = chainIndex K dep τ β (c β + 1)
  · subst hx
    rw [Function.update_self, partialShear_chainIndex additionLawsExistIff u c v β hc, partialShear_chainIndex additionLawsExistIff u _ v β hc,
      partialShear_chainIndex additionLawsExistIff u c v β (by omega), if_pos (by simp), if_neg (by omega), if_pos le_rfl,
      Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      refine if_congr ?_ rfl rfl
      by_cases hb : x.1 = β
      · subst hb
        have hNonzero : top K τ (G.SignedDigitExpansion.slot x.1) ≠ c x.1 + 1 + x.2 := fun he => hx (by
          rw [← additionLawsExistIff.hTop13 x (by omega), he, Nat.add_sub_cancel])
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hb]

end

theorem hasSmallDisplacement_partialShear [Fintype ι] [DecidableEq ι] (hDecomp33 : singleStepContractionLaws) {K : ValueContext A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (additionLawsExistIff : LayeredChainIndexLaws K dep τ) {q : Nat.Primes}
    (Z : LayeredIndex K dep × K.C → IntegerObservable) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hDataZ : ∀ α, Loc (Z α))
    (hStepDistLe : ∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ top K τ (G.SignedDigitExpansion.slot β) →
      HasAdaptedRenamingWithSmallDisplacement Z pt (mapEmptyColumn (singleCoordinateShear (chainIndex K dep τ β (i + 1)) (chainIndex K dep τ β i) u)) p δ) :
    ∀ (N : ℕ) (c : SignedDigitExpansion dep → ℕ), (∀ β, c β ≤ top K τ (G.SignedDigitExpansion.slot β)) → ∑ β, c β = N →
      HasAdaptedRenamingWithSmallDisplacement Z pt (mapEmptyColumn (partialShear5 K dep τ u c)) (N * p) (N * δ) := by
  obtain ⟨hMono, -, hcomp, -⟩ := hDecomp33 Z pt hDataZ
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [partialShear_zero3, empty_slot_lift_id] using hMono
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
    have hcZeroLe : ∀ β', c₀ β' ≤ top K τ (G.SignedDigitExpansion.slot β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hDigitSucc : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ top K τ (G.SignedDigitExpansion.slot β) := hDigitSucc ▸ hle β
    have hMapEq := hcomp _ _ _ _ _ _ (ih c₀ hcZeroLe hSumReduced) (hStepDistLe β (c₀ β) htop)
    rw [← empty_slot_lift_comp, ← partialShear_add_single3 additionLawsExistIff u c₀ β htop, ← hsplit] at hMapEq
    convert hMapEq using 1 <;> push_cast <;> ring

end LayeredContractionConclusion

open LayeredContractionConclusion in
theorem layered_contraction_reduction : partialShearReduction := by
  intro hBase hDecomp33 A n ι _ _ K dep τ hTau hDepSpec q Z pt u p δ hDataZ hp hδ hStepDistLe
  have additionLawsExistIff := hBase K dep τ hTau hDepSpec
  obtain ⟨-, hmono, -, -⟩ := hDecomp33 Z pt hDataZ
  have hN : ∑ β : SignedDigitExpansion dep, top K τ (G.SignedDigitExpansion.slot β) ≤ K.Q ^ 15 :=
    calc ∑ β : SignedDigitExpansion dep, top K τ (G.SignedDigitExpansion.slot β) ≤ ∑ _β : SignedDigitExpansion dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (additionLawsExistIff.top_mem _).2.2.1
      _ = Fintype.card (DigitLayerIndex K dep) := by simp [DigitLayerIndex, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := additionLawsExistIff.card.2.1
  have hN' : ((∑ β : SignedDigitExpansion dep, top K τ (G.SignedDigitExpansion.slot β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have hMapEq := hasSmallDisplacement_partialShear hDecomp33 additionLawsExistIff Z pt u hDataZ (fun β i hi => hStepDistLe β i hi) _
    (fun β => top K τ (G.SignedDigitExpansion.slot β)) (fun _ => le_rfl) rfl
  rw [partialTransfer_top_eq_chainPowerSum] at hMapEq
  exact hmono _ _ _ _ _ hMapEq (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
