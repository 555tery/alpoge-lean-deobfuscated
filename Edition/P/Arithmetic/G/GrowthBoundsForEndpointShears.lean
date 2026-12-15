/- Reading edition
Bounds logarithmic growth along each chain, separates terminal and true coordinates, and
compares their exponential budgets for admissible integer coefficients.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem Good.exponent_log_bounds (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) (hR : ChainLayout K dep τ) {R : boundedProductExpansion K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : Good R q m) (l : ι) :
    τ l * K.J ≤ (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) ∧ (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.hRowBounds l
  have hcast : ((m * slotExponent K τ l : ℕ) : ℝ) * Real.log (q : ℕ) = (slotExponent K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have hFirstBound16 := hN.xs2.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.hundred_mul_q_pow_le_of_lt_real (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.q_pow_thirteen_mul_l_eq_j
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 := hN.q_pow_mul_div_q_pow_of_eq_add K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L := hN.hundred_mul_div_pow_le_of_lt hN.j_pos.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_pos.le (hN.prime_pow_real_pos 60).le
  have hLNonneg : 0 ≤ K.L := hN.l_pos.le
  have hTauNonneg : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hTauLeOne : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have hRowCountNonneg : (0 : ℝ) ≤ slotExponent K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (slotExponent K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have hBNonneg : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have hLSubANonneg : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo hRowCountNonneg, mul_le_mul_of_nonneg_right h3 hLSubANonneg,
      mul_le_of_le_one_left hBNonneg hTauLeOne]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) hTauLeOne
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL hRowCountNonneg, mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hLNonneg,
      mul_le_mul_of_nonneg_right hp hLNonneg]

theorem base_separated_by_true_slots (hR : ChainLayout K dep τ) :
    SeparatedByPoints (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) fun β => (Sum.inr (β, true) : LayeredIndex K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injective8 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injective8 (show base_proof K dep τ (β, false) = base_proof K dep τ (β', true) from h))).2

theorem Good.abs_coord_mul_exp_le_budget (hN : K.Admissible6) (hR : ChainLayout K dep τ) {R : boundedProductExpansion K dep τ} {q : Nat.Primes} {m : ℕ}
    (hg : Good R q m) {z : ι → ℤ} (hz : HasScaledCoefficientBound K q (fun l => m * slotExponent K τ l) z) (β : SignedDigitExpansion dep) :
    |(z (G.SignedDigitExpansion.slot β) : ℝ)| * Real.exp (budget K dep (Sum.inr (β, true)) + K.hXAux) ≤
      Real.exp (budget K dep (base_proof K dep τ (β, false))) := by
  have hX : budget K dep (Sum.inr (β, true)) = K.hXAux := rfl
  have hW : budget K dep (base_proof K dep τ (β, false)) = K.kernelMap + (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L :=
    hR.hChainLevel β _ (hR.hRowBounds _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have hFirstBound16 := hN.xs2.1
  have hzs := hN.xs2.2.2.2.1
  have hhi := hg.hi
  have hr1 : (1 : ℝ) ≤ (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) := by exact_mod_cast (hR.hRowBounds _).1
  have hQPowLeExp : ((q : ℕ) : ℝ) ^ (m * slotExponent K τ (G.SignedDigitExpansion.slot β)) ≤ Real.exp ((slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤ (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  calc |(z (G.SignedDigitExpansion.slot β) : ℝ)| * Real.exp (K.hXAux + K.hXAux)
      ≤ Real.exp ((slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) * Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.hXAux + K.hXAux) :=
        mul_le_mul_of_nonneg_right ((hz _).trans (mul_le_mul_of_nonneg_right hQPowLeExp (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = Real.exp ((slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 + (K.hXAux + K.hXAux)) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (K.kernelMap + (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

theorem isAdapted_frontSlot_zero (hN : K.Admissible6) (Z : LayeredIndex K dep → IntegerObservable) : IsAdapted (renameFamily2 1 Z) (map_mem2 (embeddedDigitShear K dep τ 0) Z) K.π := by
  have e1 : renameFamily2 1 Z = Z := rfl
  have e2 : map_mem2 (embeddedDigitShear K dep τ 0) Z = Z := by
    funext x ω
    simp [map_mem2, embeddedDigitShear, coordinateShear2]
  rw [e1, e2]
  simp [IsAdapted, AuxiliaryTheory.PrimeCoordinates.prob, hN.piBound2.1.le]

theorem growthControl_holds : GrowthControlReduction := by
  intro scalingLaws hScalingAux hSAux hSM A d n ι _ _ K dep τ hN hS R q m hg
  have hR := hScalingAux K dep τ hN hS
  have hSSpec := hSAux K dep τ hN hS
  refine ⟨fun l => hg.exponent_log_bounds hN hS hR l, ?_⟩
  have hex : ∀ z : ι → ℤ, ∃ g : finiteRenamingGroup, HasScaledCoefficientBound K q (fun l => m * slotExponent K τ l) z →
      IsAdapted (renameFamily2 g R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : HasScaledCoefficientBound K q (fun l => m * slotExponent K τ l) z
    · obtain ⟨g, hg'⟩ := hSM K hN (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.SignedDigitExpansion.slot β)) R.Z (budget K dep) (base_separated_by_true_slots hR) hS.card R.hCoordFamily (hg.abs_coord_mul_exp_le_budget hN hR hz)
      refine ⟨g, fun _ => ?_⟩
      unfold IsAdapted at hg' ⊢
      exact hg'.trans (by linarith [hN.piBound2.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), if_pos rfl, fun z hz => ?_⟩
  have key : IsAdapted (renameFamily2 (if z = 0 then 1 else Classical.choose (hex z)) R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) K.π := by
    by_cases h0 : z = 0
    · subst h0
      rw [if_pos rfl]
      exact isAdapted_frontSlot_zero hN R.Z
    · rw [if_neg h0]
      exact Classical.choose_spec (hex z) hz
  refine ⟨key, ?_⟩
  have hVarSpec := scalingLaws.var.2.2.2.2.1 _ _ _ key (fun α v => v (base_proof K dep τ α))
  have e : (fun (α : IsPlaneNorm dep) (ω : SampleDomain) => map_mem2 (embeddedDigitShear K dep τ z) R.Z (base_proof K dep τ α) ω) = G.survives dep z R.F := by
    funext α ω
    have h := congrFun (hSSpec.hCompat36 z fun x => R.Z x ω) α
    simp only [Function.comp_apply] at h
    rw [show map_mem2 (embeddedDigitShear K dep τ z) R.Z (base_proof K dep τ α) ω = embeddedDigitShear K dep τ z (fun x => R.Z x ω) (base_proof K dep τ α) from rfl, h]
    rcases α with ⟨β, _ | _⟩ <;> rfl
  rw [← e]
  exact hVarSpec

end ArithmeticCore.E.InfiniteDepthScaling
