/- Reading edition
Gathers monotonicity facts for weighted spans, relation spaces and section data, plus
nonnegativity of log heights, and assembles them into a lifting bound from transfer
ingredients.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

namespace WeightedCopiesToRelationOfBounds

theorem weightAtMost_mono12 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    weightAtMost p (fun _ : ν => n) K 1 (k : ℝ) ≤ weightAtMost p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem relationSpace_mono6 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weightAtMost_mono12 h))

theorem hasWeightedAuxiliarySubspace_mono2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : IsLiftData p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    IsLiftData p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hHNonneg, hHStep, hH⟩ := h
  refine ⟨𝒳, h1.trans (weightAtMost_mono12 hk), h2, fun Q hQ => ?_, H, hHNonneg, hHStep,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (relationSpace_mono6 _ hk) _) (weightAtMost_mono12 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weightAtMost_mono12 hk hB, SetLike.le_def.1 (mul_le_mul' (relationSpace_mono6 _ hk) (weightAtMost_mono12 hk)) hB'⟩

theorem integralRootLifting_mono2 {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : BoundedRationalSpecialization den num k ρ J c z τ M) (hk : k ≤ k') (hIndexJ : 0 ≤ J) :
    BoundedRationalSpecialization den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  hDenom6 := h.hDenom6
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hIndexJ)⟩

theorem bounded_mono98 {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem logHouse_nonneg2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logHouse x :=
  Real.log_nonneg (le_max_left _ _)

theorem one_le_lD2 (F : Type) [Field F] [NumberField F] : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

end WeightedCopiesToRelationOfBounds

open WeightedCopiesToRelationOfBounds in
theorem lifting_bound_of_transfer_ingredients : WeightedCopiesToRelationOfBounds := by
  intro G G' hG hExistsT bound hSpecialize γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum hr
  classical
  have hDenDeg : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have hNumDeg : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, htSpec⟩ := hExistsT n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hkSpec, hk'⟩ := htSpec k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, hRhoBound⟩ := hSpecialize γ α β σ den num e u n (max k k') d a a κ E g' r hn hsize
    (bounded_mono98 hden hgg) (fun l => bounded_mono98 (hnum l) hgg) hr'
  have hRhoPos : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have hGLe : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have hkLe : k ≤ G^[0] g := by simp; omega
    have hdLe : d ≤ G^[0] g := by simp; omega
    have hKappaLe : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.val_add_le hn1 h0
    have htLe : t ≤ G^[2] g := ht.trans (hG.1.growth_le_step hng)
    have hdk : d * k ≤ G^[1] g := hG.1.val_prod_le_add hdLe hkLe
    have hDKT : d * k * t ≤ G^[3] g := hG.1.val_prod_le_add (hG.1.up hdk (by norm_num)) htLe
    have hOneLe : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have hDKTSucc : d * k * t + 1 ≤ G^[4] g := hG.1.val_add_le hDKT hOneLe
    have haLe : a ≤ G^[5] g := hG.1.val_prod_le_add (hG.1.up hkLe (by norm_num)) hDKTSucc
    have hNGKLe : n + g + k ≤ G^[2] g := hG.1.val_add_le (hG.1.up hng (by norm_num)) (hG.1.up hkLe (by norm_num))
    have hNGKKappaLe : n + g + k + κ ≤ G^[3] g := hG.1.val_add_le hNGKLe (hG.1.up hKappaLe (by norm_num))
    have hSumLe : n + g + k + κ + a ≤ G^[6] g := hG.1.val_add_le (hG.1.up hNGKKappaLe (by norm_num)) haLe
    have hGSumLe : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.growth_le_step hSumLe
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.add_two_le_growth g; omega) (by norm_num)
    have hTwoALe : 2 * a ≤ G^[6] g := hG.1.val_prod_le_add htwo haLe
    have hGTwoALe : g + 2 * a ≤ G^[7] g := hG.1.val_add_le (hG.1.up h0 (by norm_num)) hTwoALe
    have hgPrimeLe : g' ≤ G^[8] g := hG.1.val_add_le hGTwoALe hGSumLe
    exact hG.le (hG.1.growth_le_step hgPrimeLe) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hGLe) hRhoPos.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm hPos => ?_⟩
  have hIndexJ : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((one_le_lD2 F).trans hP.discr)) hRhoPos.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (logHouse_nonneg2 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hRhoBound F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (integralRootLifting_mono2 hP (le_max_left _ _) hIndexJ.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hpBound s hs
    exact hasWeightedAuxiliarySubspace_mono2 (hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hDenDeg _ _) (fun l => hNumDeg l _ _) hs hτ
      (hPos p (lt_of_le_of_lt (le_max_left _ _) hp) hpBound s)) (le_max_right _ _)

end ArithmeticCore.V.Vojta.TransferCertificate
