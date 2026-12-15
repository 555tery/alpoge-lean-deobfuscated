/- Reading edition
Establishes a digit combination relation for coefficients divisible by powers of p and
identifies the stabilizer projection of each successor generator with its predecessor.
-/

module
public import P.CoordinateModels.S.SchemeGeneratorConesAndComplements
import P.CoordinateModels.C.CompositionOfDigitShears
import P.CoordinateModels.D.DigitPrefixProjectionBounds
import P.PrimeCoordinates.B.BarycenterLimitsAndIndependentLabels

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace Scheme2

private theorem generator_digit_relation_pow (hγ : isWindowWeight p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact DigitShearGeometry.shear_compatible_mul (S.up_symmetric hγ hj) (S.up_symmetric hγ mid)
          (S.up_symmetric hγ hj').eqv (ih mid (by omega)) step

theorem generator_digit_relation_pow_mul (hγ : isWindowWeight p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
        (S.generator_digit_relation_pow hγ hj hj' h).mul χ

theorem stabilizerProj_generator_succ (hγ : isWindowWeight p γ) (hj : j + 1 ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    stabilizerProj (reduce2 p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hJLeN : j ≤ n := j.le_succ.trans hj
  have hL : Uniform2 (reduce2 p (j + 1) ∘ E) := hE.comp (balanced_reduce hj)
  have low : reduce2 p j ∘ reduce2 p (j + 1) ∘ E = reduce2 p j ∘ E := funext fun ω => reduce_reduce j.le_succ hj _
  have upper := DigitShearGeometry.norm_prefix_stabilizerProj_le (D := D) (fun _ =>
      hγ.1) hL ((S.symmetric2 γ (j + 1) hγ).eqv.perm_apply_eq_of_fixes_torsion hL)
      (S.controlled_approx_of_same_point γ _ _ hγ hL)
  rw [low, ← (S.controlled_approx_of_same_point γ j _ hγ (hE.comp (balanced_reduce hJLeN))).extendedGroupLaw.2.1] at upper
  have lower := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2
      (S.G γ n (j + 1) E)).2.2.1 _ (S.generator_fixed_by_reduced_stabilizer hγ hJLeN hE)
  have sq := S.gram γ γ n _ _ E hγ hγ hJLeN hJLeN hE
  rw [min_self, inner_self] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj hJLeN hE, min_eq_right j.le_succ, ← sq] at lower
  exact WeightedDigitApproximation.eq_of_norm_le_and_sq_le_gram upper lower

end Scheme2
end AuxiliaryTheory.CoordinateModels
