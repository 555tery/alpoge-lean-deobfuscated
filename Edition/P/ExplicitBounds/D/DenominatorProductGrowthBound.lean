/- Reading edition
Combines monotonicity of relation spaces and arithmetic hypotheses with specialization and
discriminant estimates to establish the denominator product bound.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.G.GrowthAndScaleTransferEstimates

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField
    Module ArithmeticCore.V.Vojta
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

private theorem AdmissibleGrowth.add_two_pow_four_le {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

private theorem AdmissibleGrowth.four_mul_le_growth2 {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.add_two_pow_four_le x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

private theorem weight_at_most_nat_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    weightAtMost p (fun _ : ν => n) K 1 (k : ℝ) ≤ weightAtMost p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem relation_space_mono2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') :
    relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_at_most_nat_mono h))

private theorem independent_section_condition_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : PeriodBounds.QuotientAndDeterminantSizeBounds.BoundedFrobeniusLiftReduction p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    PeriodBounds.QuotientAndDeterminantSizeBounds.BoundedFrobeniusLiftReduction p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hHNonneg, hHStep, hH⟩ := h
  refine ⟨𝒳, h1.trans (weight_at_most_nat_mono hk), h2, fun Q hQ => ?_, H, hHNonneg, hHStep,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (relation_space_mono2 _ hk) _) (weight_at_most_nat_mono hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weight_at_most_nat_mono hk hB,
    SetLike.le_def.1 (mul_le_mul' (relation_space_mono2 _ hk) (weight_at_most_nat_mono hk)) hB'⟩

private theorem arithmetic_section_data_mono {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : PeriodBounds.QuotientAndDeterminantSizeBounds.IntegralPresentationBounds den num k ρ J c z τ M) (hk : k ≤ k') (hIndexJ : 0 ≤ J) :
    PeriodBounds.QuotientAndDeterminantSizeBounds.IntegralPresentationBounds den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  den_ne_zero6 := h.den_ne_zero6
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hIndexJ)⟩

private theorem one_le_log_discriminant (F : Type) [Field F] [NumberField F] : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant]
  linarith

theorem denominator_product_bound2 : LevelPropagation := by
  intro a G G' hGrowth2 hExistsVanish bound ingredients γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := hGrowth2.1
  have hmono := hG.1
  have hDenBound := (bound γ α den g hden).1
  have hNumBound := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hVanish⟩ := hExistsVanish n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', hEAddBound, hk'⟩ := hVanish k κ A
  set gShift : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ gShift := by
    omega
  obtain ⟨ρ, hρ, hRhoAux⟩ := ingredients γ α β σ den num e u n (max k k') d A A κ E gShift Q r hσ hn hsize
    (bounded_mono12 hden (by omega)) (fun l => bounded_mono12 (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.four_mul_le_growth2 g; omega
  have htLeDoubleG : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.four_mul_le_growth2 g
    have h2 := hG.four_mul_le_growth2 (G g)
    omega
  have hALeTripleG : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.add_two_pow_four_le _)
    have hkLeDoubleG : k ≤ G (G g) := by omega
    have hdLeDoubleG : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul hdLeDoubleG hkLeDoubleG) htLeDoubleG
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul hkLeDoubleG (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.four_mul_le_growth2 (G (G g)); omega)
  have hEAddLeFiveIter : E + k' ≤ G (G (G (G (G g)))) := by
    refine hEAddBound.trans (hmono ?_)
    have := hG.four_mul_le_growth2 (G (G (G g)))
    omega
  have hShiftLeSixIter : gShift ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.four_mul_le_growth2 (G (G (G g)))
    have h5 := hG.four_mul_le_growth2 (G (G (G (G g))))
    have hGrowthAtFiveIter := hG.four_mul_le_growth2 (G (G (G (G (G g)))))
    omega
  have hGShiftLe : G gShift ≤ G' g := by
    refine (hmono hShiftLeSixIter).trans ?_
    refine le_trans ?_ (hGrowth2.2 g)
    have hGrowthAtSevenIter := hG.four_mul_le_growth2 (G (G (G (G (G (G (G g)))))))
    have h7 := hG.four_mul_le_growth2 (G (G (G (G (G (G g))))))
    have hGrowthAtEightIter := hG.four_mul_le_growth2 (G (G (G (G (G (G (G (G g))))))))
    have hNineIterEq : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hNineIterEq]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G gShift := by positivity
  have hRhoPos : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hGShiftLe) hRhoPos.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm hM
  have hIndexJ : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((one_le_log_discriminant F).trans hP.discr)) hRhoPos.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hkCastNeZero : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hRhoAux F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (arithmetic_section_data_mono hP (le_max_left _ _) hIndexJ.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hpAux s hs
    exact independent_section_condition_mono (hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ
        (PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (s ∘ c) den)
      (fun l => PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hDenBound _ _)
          (fun l => hNumBound l _ _) hs
      hτ (hM p (lt_of_le_of_lt (le_max_left _ _) hp) hpAux s)) (le_max_right _ _)

end ArithBounds.ProjectiveEstimates.OrderedLevels
