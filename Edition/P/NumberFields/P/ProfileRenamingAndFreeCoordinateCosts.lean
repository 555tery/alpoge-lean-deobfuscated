/- Reading edition
Combines frame monotonicity, coordinate counts and exponential error bounds to derive
profile renaming from coordinate shift estimates and evaluates the empty free coordinate
cost.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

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

theorem free_coordinate_cost_nonneg {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ freeCoordinateCost x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold freeCoordinateCost
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem free_coordinate_cost_empty {r : ℕ} (x : ℝ) : freeCoordinateCost x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [freeCoordinateCost]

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
  have hx := hK.xs2.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_prod_value_coordinates]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (hSumBound Z (K.flipFirstBlock z) i hDataZ (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (free_coordinate_cost_nonneg hx l.2))
  · rw [card_prod_value_coordinates]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num)))
  · intro α γ u hαγ hu
    have hCoordinateDependence : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have hOffAlpha : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have hEventually34 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.flipFirstBlock z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.flipFirstBlock z l - K.hXAux) := by
      intro v hWitness l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := hWitness (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.flipFirstBlock z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.hXAux) * Real.exp (freeCoordinateCost K.x l.2 - K.hXAux) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [ValueContext.flipFirstBlock]; ring
          _ ≤ Real.exp (z α) * Real.exp (freeCoordinateCost K.x l.2 - K.hXAux) := by gcongr
          _ = Real.exp (K.flipFirstBlock z l - K.hXAux) := by
              rw [← Real.exp_add]; congr 1; simp only [ValueContext.flipFirstBlock, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.flipFirstBlock z) K.hXAux hDataZ).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) hCoordinateDependence hOffAlpha hEventually34
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        mapFirstCoordinate (singleCoordinateShear α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [mapFirstCoordinate, singleCoordinateShear]
      · simp [mapFirstCoordinate, singleCoordinateShear, hl]
    rw [he] at hg
    exact hg.trans (shift_error_le_pi_div_q_pow hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hCoordinateDependence : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hEventually34 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.flipFirstBlock z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.flipFirstBlock z l - K.hXAux) := by
      intro v hWitness l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hWitness (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : freeCoordinateCost K.x (∅ : K.C) ≤ 2 * K.x * K.r + freeCoordinateCost K.x l.2 := by
          rw [free_coordinate_cost_empty]; linarith [free_coordinate_cost_nonneg hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.flipFirstBlock z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.hXAux +
                (freeCoordinateCost K.x l.2 - K.hXAux)) := by
              gcongr; simp only [ValueContext.flipFirstBlock]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.hXAux) *
                Real.exp (freeCoordinateCost K.x l.2 - K.hXAux) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (freeCoordinateCost K.x l.2 - K.hXAux) := by gcongr
          _ = Real.exp (K.flipFirstBlock z l - K.hXAux) := by
              rw [← Real.exp_add]; congr 1; simp only [ValueContext.flipFirstBlock, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.flipFirstBlock z) K.hXAux hDataZ).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hCoordinateDependence
      (fun v l hl => hnone v l hl) hEventually34
    exact ⟨g, hg.trans ((shift_error_le_pi_div_q_pow hK hcard).trans (pi_div_q_pow_le_quarter_pi hK))⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
