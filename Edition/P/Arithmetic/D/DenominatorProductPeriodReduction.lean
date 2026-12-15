/- Reading edition
Combines Witt membership, specialization height estimates, and explicit period
independence to obtain period independence after a forward growth step.
-/

import P.Arithmetic.P.ProjectiveHeightEstimateAssembly
import P.NumberFields.Q.QuotientHeightStepProofPart2

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.SplitGadget HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.QuotientClosure (specialize IsLiftData WeightedCopyFamily hasSmallHomogeneousRelation)
open ArithmeticCore.V.Vojta (Bounded2)
open Fintype (card)

namespace DenominatorProductBound

theorem fourth_pow_add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem four_mul_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := fourth_pow_add_two_le_growth hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem nested_product_le_fourth_pow {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤ (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end DenominatorProductBound

open DenominatorProductBound ArithmeticCore.V.Vojta.TransferCertificate.WeightedCopiesToRelationOfBounds in
theorem denominator_product_bound : DenominatorProductBound := by
  intro hL a G G' hOcticSplit hQuantMember bound hIngredients γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg hden hnum hr
  classical
  have hG := hOcticSplit.1
  have hmono := hG.1
  have hDenDeg : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have hNumDeg : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, htSpec⟩ := hQuantMember n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', hEAddBound, hk'⟩ := htSpec k κ A
  set gShift : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ gShift := by omega
  obtain ⟨ρ, hρ, hRhoSpec⟩ := hIngredients γ α β σ den num e u n (max k k') A A κ E gShift Q r hσ hn hsize
    (bounded_mono98 hden (by omega)) (fun l => bounded_mono98 (hnum l) (by omega)) hr
  have h1 := four_mul_le_growth hG g
  have h2 := four_mul_le_growth hG (G g)
  have h3 := four_mul_le_growth hG (G (G g))
  have h4 := four_mul_le_growth hG (G (G (G g)))
  have h5 := four_mul_le_growth hG (G (G (G (G g))))
  have hGrowthFive := four_mul_le_growth hG (G (G (G (G (G g)))))
  have h7 := four_mul_le_growth hG (G (G (G (G (G (G g))))))
  have hGrowthSeven := four_mul_le_growth hG (G (G (G (G (G (G (G g)))))))
  have hGrowthEight := four_mul_le_growth hG (G (G (G (G (G (G (G (G g))))))))
  have htLe : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hALe : A ≤ G (G (G g)) := (nested_product_le_fourth_pow (by omega) htLe).trans (fourth_pow_add_two_le_growth hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have hEKLe : E + k' ≤ G (G (G (G (G g)))) := hEAddBound.trans (hmono hsum)
  have hExpLe : gShift ≤ G (G (G (G (G (G g))))) := by omega
  have hGExpLe : G gShift ≤ G' g := by
    refine (hmono hExpLe).trans (le_trans ?_ (hOcticSplit.2 g))
    have hNineIterEq : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hNineIterEq]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G gShift := by positivity
  have hRhoPos : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hGExpLe) hRhoPos.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm hScale
  have hJPos : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.transferCost)) hRhoPos.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (HeightElimination.logHouse_nonneg2 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hRhoSpec F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (NumberFields.Constants2.ExplicitInequalities2.quotientHeightStep.integral_presentation_mono hL hP (le_max_left _ _) hGExpLe hJPos.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hSFirst hSSecond
    exact hasWeightedAuxiliarySubspace_mono2 (hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hDenDeg _ _) (fun l => hNumDeg l _ _) hSSecond hτ
      (hScale p s (lt_of_le_of_lt (le_max_left _ _) hp) hSFirst)) (le_max_right _ _)

end ArithmeticCore.UniformExplicitBoundsForm
