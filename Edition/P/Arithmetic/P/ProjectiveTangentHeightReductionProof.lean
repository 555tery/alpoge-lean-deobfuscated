/- Reading edition
Proves the projective tangent height bound reduction by choosing maximizing coordinates at
each place and applying the main data-level reduction from the single-tangent logarithm
sum inequality and finite-place discriminant bounds.
-/

import P.Arithmetic.P.ProjectiveTangentLocalToGlobalBound
import P.Arithmetic.P.ProjectiveQuotientHeightAndCardinality
import P.Arithmetic.L.LiftedGrowthFunctionBounds

noncomputable section

namespace ArithmeticCore.TangentBounds

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria.Compatibility NumberField Height Module StatementData
open Fintype (card)

namespace ProjectiveTangentHeight

theorem quotient_derivative_height_bound (hSetup26 : FinitePlaceRamificationDiscriminantBounds) {G G' : ℕ → ℕ} (hL : Lift G G') (hQ : QuotientHeightBound G)
    (hT : SingleTangentLogSumBound G) {g : ℕ} {ι κ μ ν F : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    [Field F] [NumberField F] (D : Data2 ι κ μ ν F) (hcard : card ι + card κ + card μ + card ν ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded2 g (D.p j k))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i) ∧ Bounded2 g (D.f i).1 ∧
      Bounded2 g (D.f i).2)
    (hIndexWeightEq : finrank ℚ F ≤ g) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) :
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → Bounded2 g r → aeval D.y r = 0 →
        weightTarget D.y v r = 0) ∧
      ((∃ a b, v a * D.y b ≠ D.y a * v b) ∨ logHeight D.y ≤ G' g) ∧
      (∀ i, aeval D.y (D.f i).2 ≠ 0 → weightTarget D.y v (D.f i).1 * aeval D.y (D.f i).2 ≠
          aeval D.y (D.f i).1 * weightTarget D.y v (D.f i).2 ∨
        ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G' g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (localLogDerivativeSize w D.y v (b w) (fun j => D.p j (k w j)) D.e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
              importedCharts.logNorm2 w) + Real.log |(discr F : ℝ)| + logHeight D.y / (g + 1) + G' g := by
  obtain ⟨hGOne, hgAux16, hNumericBound4, hGAdd, hGMul2⟩ := bounds2 hL g
  set g' := (g + 1) ^ 5 * G g with hg'
  have hι : card ι ≤ g := by omega
  have hg1 : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨D.b₀⟩) hι
  have hgg' : g ≤ g' := (Nat.le_succ g).trans hgAux16
  have hom := D.numerator_denominator_homogeneous (fun j k => (hp j k).1) fun i => ⟨(hf i).1, (hf i).2.1⟩
  have hpb : ∀ i, Bounded2 g (D.f i).1 ∧ Bounded2 g (D.f i).2 := fun i => ⟨(hf i).2.2.1, (hf i).2.2.2⟩
  have hrel : ∀ l, Bounded2 g' (D.rel l) := fun l => bounded_mono152 hgAux16 (D.bounded_relation hg1 hp hpb l)
  have hCLogT : card D.T ≤ g' := (D.card_coordinates_le_cube hcard).trans hNumericBound4
  obtain ⟨V, hV1, hV2, hV3⟩ := hT g' D.T F D.x hCLogT (hIndexWeightEq.trans hgg') D.x_ne_zero
  have hGLe3 : (G g' : ℝ) ≤ G' g := by exact_mod_cast (Nat.le_succ _).trans hGAdd
  refine ⟨D.v V, fun r m hr hb h0 => D.lift_annihilates_homogeneous_relation V hV1 hr (bounded_mono152 hgg' hb) h0, ?_, ?_, ?_⟩
  · by_cases hNonzero : ∃ a, D.filtration V a ≠ 0
    · obtain ⟨a, ha⟩ := hNonzero
      left
      refine ⟨a, D.b₀, ?_⟩
      have hNz2 : D.v V D.b₀ = 0 := by
        show D.y D.b₀ * D.filtration V D.b₀ = 0
        rw [D.filtration_base_eq_zero hom V hV1 hrel, mul_zero]
      rw [hNz2, mul_zero]
      exact mul_ne_zero (mul_ne_zero D.hb₀ ha) D.hb₀
    · right
      push_neg at hNonzero
      have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hIndexWeightEq
      have hPowAux4 : ∀ a, logHeight₁ (D.t a) ≤ g * G g' := fun a => by
        by_cases hya : D.y a = 0
        · rw [D.t_apply, hya, zero_div, logHeight₁_zero]
          positivity
        · have h := hV2 (D.ratio_const_of_sq_eq a hya)
          rw [← D.filtration_of_ne_zero V a hya, hNonzero a] at h
          rcases h with h | h
          · exact absurd rfl h
          · rw [D.x_base_ratio_eq_t] at h
            have hHeight : 0 ≤ ht (D.t a) := by
              unfold ht
              exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
            rw [log_height_eq_finrank_mul_ht4]
            calc (finrank ℚ F : ℝ) * ht (D.t a) ≤ g * ht (D.t a) := mul_le_mul_of_nonneg_right hd' hHeight
              _ ≤ g * G g' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      have hsum : ∑ a, logHeight₁ (D.t a) ≤ card ι * (g * G g') := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hPowAux4 a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        exact h
      have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
      have hfin : ((g * g * G g' : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hGMul2
      push_cast at hfin
      rw [← D.base_smul_t_eq_y, logHeight_smul_eq_logHeight _ D.hb₀]
      refine (log_height_le_sum_log_heights _).trans (hsum.trans ?_)
      calc (card ι : ℝ) * (g * G g') ≤ g * (g * G g') := mul_le_mul_of_nonneg_right hι' (by positivity)
        _ = g * g * G g' := by ring
        _ ≤ G' g := hfin
  · intro i hDivUpper
    by_cases hi1 : aeval D.y (D.f i).1 = 0
    · right
      rw [hi1, zero_div]
      unfold ht
      rw [logHeight₁_zero, zero_div]
      positivity
    · rcases hV2 ⟨.inr (.inr i), hi1, hDivUpper⟩ with h | h
      · left
        have htan := D.tangent_coordinate_eq_quotient_derivative hom V hV1 hrel ⟨.inr (.inr i), hi1, hDivUpper⟩
        intro heq
        apply h
        rw [htan]
        change (weightTarget D.y (D.v V) (D.f i).1 * aeval D.y (D.f i).2 -
          aeval D.y (D.f i).1 * weightTarget D.y (D.v V) (D.f i).2) / aeval D.y (D.f i).2 ^ 2 = 0
        rw [heq, sub_self, zero_div]
      · right
        change ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G g' at h
        exact h.trans hGLe3
  · intro b k hb hk size
    by_cases hNonzero : ∃ a, D.filtration V a ≠ 0
    · obtain ⟨hS, a', b', hle⟩ := D.local_log_size_sum_bound hSetup26 hom (fun j k => (hp j k).1) V hV1 hrel hD hNonzero b k hb hk
      refine ⟨hS, ?_⟩
      change ∑ w : InfinitePlace F, (w.mult : ℝ) * D.localLogSize V b k w.1 +
        ∑ᶠ w : FinitePlace F, D.localLogSize V b k w.1 ≤ _
      have hTCube := hV3 a' b'
      have hGAddOneLe : (G g' : ℝ) + 1 ≤ G' g := by exact_mod_cast hGAdd
      have hH := D.sum_coordinate_log_heights_le hom hQ hg1 hp hpb hι hIndexWeightEq
      have hN : (card D.T : ℝ) ≤ ((g : ℝ) + 1) ^ 3 := by exact_mod_cast D.card_coordinates_le_cube hcard
      have hHNonneg : 0 ≤ logHeight D.y := logHeight_nonneg _
      have hgGrowth : (1 : ℝ) ≤ G g := by exact_mod_cast hGOne
      have hA : (1 : ℝ) ≤ (g : ℝ) + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      have hNonneg : ((g : ℝ) + 1) ≠ 0 := by positivity
      have hgA : (g : ℝ) ≤ (g : ℝ) + 1 := by linarith
      have hgPrimeSpec4 : ((g' : ℕ) : ℝ) = ((g : ℝ) + 1) ^ 5 * G g := by
        rw [hg', Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hSAux2 : ∑ l, logHeight₁ (D.x l) ≤ ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        refine hH.trans ?_
        have h1 : (card D.T : ℝ) * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        have h2 : ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) := by gcongr
        linarith [h1, h2, show ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) by ring]
      have he : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        rw [← add_div, div_mul_eq_mul_div, div_eq_iff hNonneg]
        ring
      have hLeOne2 : 1 / ((g : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hA
      have hAux : (∑ l, logHeight₁ (D.x l)) / ((g' : ℝ) + 1) ≤ logHeight D.y / ((g : ℝ) + 1) + 1 := by
        rw [div_le_iff₀ (by positivity), hgPrimeSpec4]
        have h3 : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) ≤
            (logHeight D.y / ((g : ℝ) + 1) + 1) * (((g : ℝ) + 1) ^ 5 * G g + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      linarith
    · push_neg at hNonzero
      have hWitness : D.v V = 0 := funext fun a => by
        show D.y D.b₀ * D.filtration V a = 0
        rw [hNonzero a, mul_zero]
      have hAtomCount2 : ∀ w : AbsoluteValue F ℝ, size w = 0 := fun w => by
        show Real.log (localLogDerivativeSize w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e) = 0
        rw [hWitness]
        simp [localLogDerivativeSize, weightTarget]
      refine ⟨Set.finite_empty.subset fun w hw => (hw (hAtomCount2 w.1)).elim, ?_⟩
      simp only [hAtomCount2, mul_zero, Finset.sum_const_zero, finsum_zero, zero_add]
      have h1 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
          importedCharts.logNorm2 w := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
      have h2 : 0 ≤ Real.log |(discr F : ℝ)| :=
        Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
      have h3 : 0 ≤ logHeight D.y / ((g : ℝ) + 1) := div_nonneg (logHeight_nonneg _) (by positivity)
      have h4 : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith

end ProjectiveTangentHeight

open ProjectiveTangentHeight in
theorem projective_tangent_height_reduction : HeightTransferFromQuotientBound := by
  intro hSetup26 G G' hL hQ hT g ι κ μ ν _ _ _ _ p e f n hcard hp hf F _ _ y hIndexWeightEq hy hD
  obtain ⟨b₀, hb₀⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy
  exact quotient_derivative_height_bound hSetup26 hL hQ hT ⟨p, e, f, n, y, b₀, hb₀⟩ hcard hp hf hIndexWeightEq hD

end ArithmeticCore.TangentBounds
