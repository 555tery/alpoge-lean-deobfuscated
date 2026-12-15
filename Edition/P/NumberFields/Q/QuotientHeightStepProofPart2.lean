/- Reading edition
Shows integral presentation data is monotone in its degree and bound parameters, then
proves the quotient height step deriving weighted membership relations from modular ones.
-/

import P.NumberFields.A.AuxiliaryRelationReductionInterfaces
import P.Vojta.L.LiftingBoundTransferAssembly

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.SplitGadget HeightElimination
open ArithmeticCore.V.QuotientClosure (specialize IsLiftData WeightedCopyFamily hasSmallHomogeneousRelation)
open ArithmeticCore.V.Vojta (Bounded2)
open ArithmeticCore.V.Vojta.TransferCertificate.WeightedCopiesToRelationOfBounds (hasWeightedAuxiliarySubspace_mono2 bounded_mono98)
open Fintype (card)

namespace quotientHeightStep

theorem integral_presentation_mono (hL : heightScaleProperties) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : IntegralPresentationData den num k B ρ J c z τ M) (hk : k ≤ k')
    (hB : B' ≤ B) (hIndexJ : 0 ≤ J) : IntegralPresentationData den num k' B' ρ J c z τ M where
  transferCost := ((hL F).2 B').2.2 B hB |>.trans h.transferCost
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  hDenom6 := h.hDenom6
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hIndexJ)⟩

end quotientHeightStep

open quotientHeightStep in
theorem quotient_height_step : quotientHeightStep := by
  intro hL G G' hG hExistsT bound hRepresent γ α β σ _ _ _ _ den num e u n k κ g r hn hk hg hden hnum hr
  classical
  have hDenDeg : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have hNumDeg : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hTSpec⟩ := hExistsT n g hn
  set a : ℕ := k * (k * t + 1) with ha
  obtain ⟨E, k', hkSpec, hk'⟩ := hTSpec k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, hRhoSpec⟩ := hRepresent γ α β σ den num e u n (max k k') a a κ E g' r hn hsize
    (bounded_mono98 hden hgg) (fun l => bounded_mono98 (hnum l) hgg) hr'
  have hRhoPos : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have hGLe : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have hKLe : k ≤ G^[0] g := by simp; omega
    have hKappaLe : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.val_add_le hn1 h0
    have hTLe : t ≤ G^[2] g := ht.trans (hG.1.growth_le_step hng)
    have hKTLe : k * t ≤ G^[3] g := hG.1.val_prod_le_add (hG.1.up hKLe (by norm_num)) hTLe
    have hOneLe : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have hKTSuccLe : k * t + 1 ≤ G^[4] g := hG.1.val_add_le hKTLe hOneLe
    have hALe : a ≤ G^[5] g := hG.1.val_prod_le_add (hG.1.up hKLe (by norm_num)) hKTSuccLe
    have hNGKLe : n + g + k ≤ G^[2] g := hG.1.val_add_le (hG.1.up hng (by norm_num)) (hG.1.up hKLe (by norm_num))
    have hNGKKappaLe : n + g + k + κ ≤ G^[3] g := hG.1.val_add_le hNGKLe (hG.1.up hKappaLe (by norm_num))
    have hSumLe : n + g + k + κ + a ≤ G^[6] g := hG.1.val_add_le (hG.1.up hNGKKappaLe (by norm_num)) hALe
    have hGSumLe : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.growth_le_step hSumLe
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.add_two_le_growth g; omega) (by norm_num)
    have hTwoALe : 2 * a ≤ G^[6] g := hG.1.val_prod_le_add htwo hALe
    have hGTwoALe : g + 2 * a ≤ G^[7] g := hG.1.val_add_le (hG.1.up h0 (by norm_num)) hTwoALe
    have hgPrimeLe : g' ≤ G^[8] g := hG.1.val_add_le hGTwoALe hGSumLe
    exact hG.le (hG.1.growth_le_step hgPrimeLe) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hGLe) hRhoPos.le),
    fun F _ _ J γ' c z τ M hP hγ hnorm hBound => ?_⟩
  have hIndexJ : 0 < J := pos_of_mul_pos_right
    (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.transferCost)) hRhoPos.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (logHouse_nonneg2 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hKNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hRhoSpec F J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (integral_presentation_mono hL hP (le_max_left _ _) hGLe hIndexJ.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (a : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hSFirst hSSecond
    exact hasWeightedAuxiliarySubspace_mono2 (hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hDenDeg _ _) (fun l => hNumDeg l _ _) hSSecond hτ
      (hBound p s (lt_of_le_of_lt (le_max_left _ _) hp) hSFirst)) (le_max_right _ _)

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
