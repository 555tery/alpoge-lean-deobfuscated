/- Reading edition
Derives profile renaming from coordinate shift estimates by counting product coordinates
and bounding both frame and shift errors by a quarter of π.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)

namespace ProfileRenaming

variable {A : LocalExpansionData} {n : ℕ}

theorem graded_family_mono19 {S : IntervalDimensionModel A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → IntegerObservable}
    {p p' : ℝ} (h : S.StructuralData Z p) (hp : p ≤ p') : S.StructuralData Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem card_prod_value_coordinates (K : ValueContext A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem frame_error_le_quarter_pi {K : ValueContext A n} (h : K.Admissible6) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.logP2 - K.hXAux) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.logP2 - K.hXAux)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_mul_pow_le_pow (i := 60) (j := 80) (by norm_num), h.prime_pow_real_pos 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.logP2 - K.hXAux) * 4 = 8 * c * Real.exp (n * K.S.logP2 - K.hXAux) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.logP2 - K.hXAux) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux) := by ring
    _ ≤ K.π := h.piBound2.2

theorem shift_error_le_pi_div_q_pow {K : ValueContext A n} (h : K.Admissible6) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.hXAux) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.logP2 := mul_nonneg (Nat.cast_nonneg n) h.xs2.2.1
  have he : Real.exp (-K.hXAux) ≤ Real.exp (n * K.S.logP2 - K.hXAux) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.hXAux)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_mul_pow_le_pow (i := 35) (j := 80) (by norm_num), h.prime_pow_real_pos 35]
  rw [le_div_iff₀ (h.prime_pow_real_pos 20)]
  calc 2 * c * Real.exp (-K.hXAux) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.logP2 - K.hXAux) * (K.Q : ℝ) ^ 20 := by
          have := h.prime_pow_real_pos 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux) := by ring
    _ ≤ K.π := h.piBound2.2

theorem pi_div_q_pow_le_quarter_pi {K : ValueContext A n} (h : K.Admissible6) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.piBound2.1.le (by norm_num)
    (by linarith [h.hundred_mul_pow_le_pow (i := 0) (j := 20) (by norm_num)])

end ProfileRenaming

open ProfileRenaming in
theorem profile_renaming_reduction : laminationConsequence := by
  intro hB A n K hK
  have hSumBound : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → IntegerObservable) (z : 𝒜 → ℝ) (i : ℕ),
      JointLawApproximation Z z 0 → (∀ α, K.hXAux ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.StructuralData Z (i * K.π) ∧ K.S.StructuralData Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i hDataZ hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := graded_family_mono19 ((hB Z z K.hXAux hDataZ).1 K.S hz) (frame_error_le_quarter_pi hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨graded_family_mono19 h4 ?_, h4⟩
    nlinarith [hK.piBound2.1]
  refine ⟨hSumBound, ?_⟩
  intro σ _ _ Z z hDataZ hσ
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_prod_value_coordinates]
    push_cast
    gcongr
    exact_mod_cast hσ
  suffices shearMatrix : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SeparatedByPoints top bot → (∀ β, K.hXAux ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.hXAux) ≤ Real.exp (z (top β) - K.agreeOff I)) →
      ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 (emptyComponentShear top bot c) Z) (K.π / (K.Q : ℝ) ^ 20) by
    refine ⟨fun _ i hi => (hSumBound Z (K.flipFirstBlock z) i hDataZ (fun _ => le_max_left _ _) ?_ hi).1, fun α γ u hαγ hγ hu => ?_,
      fun top bot c hs hz hc => (shearMatrix top bot c hs hz hc).imp fun _ hg => hg.trans (pi_div_q_pow_le_quarter_pi hK)⟩
    · rw [card_prod_value_coordinates]
      exact Nat.mul_le_mul_right _ (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num)))
    · have he : emptyComponentShear (fun _ : Unit => α) (fun _ => γ) (fun _ => (Pi.single ∅ u : K.C → ℤ)) = mapEmptyColumn (singleCoordinateShear α γ u) := by
        funext v ⟨a, I⟩
        by_cases hI : I = ∅ <;> by_cases hl : a = α <;> simp [emptyComponentShear, mapEmptyColumn, singleCoordinateShear, hI, hl, eq_comm (a := α)]
      refine he ▸ shearMatrix _ _ _ ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩ (fun _ => hγ) fun _ I => ?_
      by_cases hI : I = ∅
      · simpa [hI, ValueContext.agreeOff] using hu
      · simpa [hI] using (Real.exp_pos _).le
  · intro B _ top bot c hs hz hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hOneLe : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hBounded3 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.flipFirstBlock z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.flipFirstBlock z l - K.hXAux) := by
      intro v hWitness l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hWitness (bot β₀, ∅)
        have hcb := hc β₀ l.2
        rw [show K.flipFirstBlock z (bot β₀, ∅) = z (bot β₀) by simp [ValueContext.flipFirstBlock, ValueContext.agreeOff, hz β₀]] at hb
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀)) := by gcongr
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + K.hXAux) * Real.exp (-K.hXAux) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right]
          _ ≤ Real.exp (z (top β₀) - K.agreeOff l.2) * Real.exp (-K.hXAux) := by gcongr
          _ ≤ Real.exp (K.flipFirstBlock z l - K.hXAux) := by
              rw [← Real.exp_add, h₀]
              exact Real.exp_le_exp.2 (sub_le_sub_right (le_max_right _ _) _)
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.flipFirstBlock z) K.hXAux hDataZ).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hOneLe
      (fun v l hl => hnone v l hl) hBounded3
    exact ⟨g, hg.trans (shift_error_le_pi_div_q_pow hK hcard)⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
