/- Reading edition
Derives a budget inequality from the iterated growth hypothesis and uses it to prove the
lifted Lang–Vojta type height bounds.
-/

module
public import P.Arithmetic.D.DualDerivationBasisForBoundedPairs
import P.Arithmetic.L.LangVojtaBoundsFromPairHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
  ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (withDerivationBasis alg_of_size_mono2 pair_bounded_mono val_eq_phi_of_mem23 log_abs_discr_nonneg36)

namespace LiftedLangVojtaBounds

theorem topBound {g s : ℕ} {G : ℕ → ℕ} (hG : ShiftChainCondition (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    2 * G (G g) * (4 * g + 2) ≤ s := by
  have h1 := hG.val_add_le g
  have h2 := hG.val_add_le (G g)
  have hx : G (G g) ≤ g + 1 + G^[2] g := Nat.le_add_left _ _
  have hy : 4 * g + 2 ≤ g + 1 + G^[2] g := by
    change 4 * g + 2 ≤ g + 1 + G (G g)
    omega
  have h3 := hG.arithmetic_bounds_le_next_iterate hx hy
  have h4 : G^[2 + 1] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.iterate_mono_in_count ((show 2 + 1 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  have h5 : 2 * G (G g) * (4 * g + 2) ≤ 4 * (G (G g) * (4 * g + 2) + G (G g) + (4 * g + 2) + 1) := by
    nlinarith [Nat.zero_le (G (G g) * g)]
  exact h5.trans (h3.trans (h4.trans hs))

end LiftedLangVojtaBounds

theorem lifted_independent_form_height_bound : EffectiveTranscendence.LiftedLangVojtaBounds := by
  intro hS s N e err hC hSumLe hG3 g P T m f hB hQ hind F _ _ y hy
  obtain ⟨G, hG, hPIn, hHG, hSl, hs⟩ := hC g
  have hK := LiftedLangVojtaBounds.topBound hG hs
  have hProductBound3 : m ≤ g := by have := hB.2.1; omega
  rcases Dual.exists_dual_basis_point_height_transfer hS hG3 hB hQ F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  have hA := (hPIn g (withDerivationBasis P b) T m 0 _ _ hT hB' hD).1
  have hGProperty : G (G g) ≤ s g := le_trans (by nlinarith) hK
  have hgLe : g ≤ G g := by have := hG.val_add_le g; omega
  have hIndep2 : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / δ ^ m / (f 0 / δ ^ m) := by
    simpa only [div_div_div_cancel_right₀ (pow_ne_zero m hδ)] using hind
  have hHeightBound15 : logHeight (z.val ∘ P.x) ≤
      G (G g) * (finrank ℚ F + logHeight (z.val ∘ fun i => f i / δ ^ m)) :=
    hSl (G g) (withDerivationBasis P b) T (fun i => f i / δ ^ m) hT (pair_bounded_mono hgLe hB.1) hA hIndep2 F z
      (fun x hx => hz.generic2 x (alg_of_size_mono2 hGProperty hx))
  have hLBound := log_abs_discr_nonneg36 F
  have hENonneg := hSumLe g (finrank ℚ F) _ hLBound
  have hNBound : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdNonneg : (0 : ℝ) < finrank ℚ F := by linarith
  have ht := LangVojtaReduction.truncCount_nonneg P (z.val ∘ P.x)
  have hhNonneg2 : 0 ≤ logHeight (z.val ∘ P.x) / finrank ℚ F := div_nonneg (logHeight_nonneg _) hdNonneg.le
  have hDiff2 : 0 ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F := div_nonneg hENonneg hdNonneg.le
  have k1_2 : (2 * G (G g) * m : ℝ) ≤ s g := by exact_mod_cast (show 2 * G (G g) * m ≤ s g by nlinarith)
  have k2 : (4 * G (G g) : ℝ) ≤ s g := by exact_mod_cast (show 4 * G (G g) ≤ s g by nlinarith)
  have hLower8 : (2 * G (G g) * (4 * m + 2) : ℝ) ≤ s g := by
    exact_mod_cast (show 2 * G (G g) * (4 * m + 2) ≤ s g by nlinarith)
  have hNonneg : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ s g := Nat.cast_nonneg _
  have key : logHeight (z.val ∘ P.x) / finrank ℚ F ≤ 2 * G (G g) * (1 + m * P.truncCount2 (z.val ∘ P.x) +
      (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) +
        1)) := by
    have e1 : logHeight (z.val ∘ P.x) / finrank ℚ F ≤
        G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F) := by
      rw [div_le_iff₀ hdNonneg]
      calc logHeight (z.val ∘ P.x) ≤ _ := hHeightBound15
        _ = (G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F)) * finrank ℚ F := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hdNonneg.ne']
          ring
    by_cases h0 : (fun i => f i / δ ^ m) = 0
    · have hNz2 : z.val 0 = 0 := by
        rw [val_eq_phi_of_mem23 z z.A.zero_mem]
        exact map_zero z.φ
      have hX : (z.val ∘ fun i => f i / δ ^ m) = 0 := by
        funext i
        change z.val (f i / δ ^ m) = 0
        rw [show f i / δ ^ m = 0 from congrFun h0 i, hNz2]
      rw [hX, logHeight_zero, zero_div, mul_zero, add_zero] at e1
      have c1 : 0 ≤ (m : ℝ) * P.truncCount2 (z.val ∘ P.x) := mul_nonneg (Nat.cast_nonneg _) ht
      have c2 : 0 ≤ (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hENonneg) hdNonneg.le
      have finiteness_branch_of_auxiliary_results : 0 ≤ (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) hNBound
      nlinarith
    have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.truncCount2 (z.val ∘ P.x) +
        (((0 : ℕ) : ℝ) + 1 / (((2 * G (G g) : ℕ) : ℝ) + 1)) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
          (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F +
            (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
      hHG g (2 * G (G g)) (s g) (N g) _ (withDerivationBasis P b) T m 0 _ _ hT hB' hD hF' h0 hs F z hz
    push_cast at hH
    have hCeilBound3 : (G (G g) : ℝ) * (0 + 1 / (2 * G (G g) + 1)) ≤ 1 / 2 := by
      rw [zero_add, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e2 := mul_le_mul_of_nonneg_left hH hNonneg
    have e3 := mul_le_mul_of_nonneg_right hCeilBound3 hhNonneg2
    nlinarith
  beta_reduce
  have f1 := mul_le_mul_of_nonneg_right k1_2 ht
  have f2 := mul_le_mul_of_nonneg_right hLower8 hNBound
  have hCombined3 : (2 * G (G g) * m : ℝ) * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) ≤
      s g * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_le_mul_of_nonneg_right k1_2 hDiff2
  have hConstraint : (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F =
      m * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_div_assoc _ _ _
  rw [hConstraint] at key
  nlinarith

end ArithmeticCore.EffectiveTranscendence
