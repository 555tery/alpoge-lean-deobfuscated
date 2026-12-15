/- Reading edition
Establishes logarithmic bounds for tagged scales, coefficient-versus-budget exponential
bounds, and adaptedness transfer from renamed families to paired coordinate shears,
combining them into the exponent and renaming reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem tagged_scale_log_bounds (hN : K.Admissible6) (hS : RectangleRepresentation K dep τ) (hR : LayeredChainIndexLaws K dep τ)
    {R : boundedProductExpansion K dep τ} {q : Nat.Primes} {m : ℕ} (hg : Good R q m) (l : ι) :
    τ l * K.J ≤ (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.hRowBounds l
  have hcast : ((m * slotExponent K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (slotExponent K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have hFirstBound19 := hN.xs2.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.hundred_mul_pow_le_pow (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.Q_pow_thirteen_mul_L
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.Q_pow_mul_div_pow K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.hundred_mul_div_pow_le hN.j_pos.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_pos.le (hN.prime_pow_real_pos 60).le
  have hLNonneg : 0 ≤ K.L := hN.L_pos.le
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
    nlinarith [mul_le_mul_of_nonneg_left hxL hRowCountNonneg,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hLNonneg,
      mul_le_mul_of_nonneg_right hp hLNonneg]

omit [DecidableEq ι] in
private theorem base_slots_separated_by_points2 (hR : LayeredChainIndexLaws K dep τ) :
    SeparatedByPoints (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) fun β => (Sum.inr (β, true) : LayeredIndex K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injective9 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injective9
    (show base_proof K dep τ (β, false) = base_proof K dep τ (β', true) from h))).2

private theorem abs_coeff_mul_exp_le_exp_budget (hN : K.Admissible6) (hR : LayeredChainIndexLaws K dep τ) {R : boundedProductExpansion K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : Good R q m) {z : ι → K.C → ℤ}
    (hz : HasScaledCoefficientBound K q (fun l => m * slotExponent K τ l) 2 z) (β : SignedDigitExpansion dep) (I : K.C) :
    |(z (G.SignedDigitExpansion.slot β) I : ℝ)| * Real.exp (budget K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.hXAux) ≤
      Real.exp (budget K dep (base_proof K dep τ (β, false))) := by
  have hX : budget K dep (Sum.inr (β, true)) = K.hXAux := rfl
  have hW : budget K dep (base_proof K dep τ (β, false)) = K.kernelMap + (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L :=
    hR.valueAt β _ (hR.hRowBounds _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have hFirstBound19 := hN.xs2.1
  have hzs := hN.xs2.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) := Nat.cast_nonneg _
  have hQPowLe : ((q : ℕ) : ℝ) ^ (m * slotExponent K τ (G.SignedDigitExpansion.slot β)) ≤
      Real.exp ((slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.SignedDigitExpansion.slot β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * slotExponent K τ (G.SignedDigitExpansion.slot β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.SignedDigitExpansion.slot β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.hXAux := by linarith [Real.add_one_le_exp K.hXAux]
  calc |(z (G.SignedDigitExpansion.slot β) I : ℝ)| * Real.exp (K.hXAux + 2 * K.x * K.r + K.hXAux)
      ≤ Real.exp K.hXAux * (Real.exp ((slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.hXAux + 2 * K.x * K.r + K.hXAux) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right hQPowLe (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.hXAux + (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.hXAux + 2 * K.x * K.r + K.hXAux)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.kernelMap + (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

private theorem adapted_rename_one_front_slot_zero (hN : K.Admissible6) (Z : LayeredIndex K dep × K.C → IntegerObservable) :
    IsAdapted (renameFamily2 1 Z) (map_mem2 (embeddedDigitShear K dep τ 0) Z) K.π := by
  have e1 : renameFamily2 1 Z = Z := rfl
  have e2 : map_mem2 (embeddedDigitShear K dep τ 0) Z = Z := by
    funext x ω
    simp [map_mem2, embeddedDigitShear, emptyComponentShear]
  rw [e1, e2]
  simp [IsAdapted, AuxiliaryTheory.PrimeCoordinates.prob, hN.piBound2.1.le]

private theorem adapted_transfer_to_paired_shear (hCompat44 : LayeredShearIdentities K dep τ) {R : boundedProductExpansion K dep τ} {g : finiteRenamingGroup}
    {z : ι → K.C → ℤ} {p : ℝ} (h : IsAdapted (renameFamily2 g R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) p) :
    IsAdapted (renameFamily2 g R.F) (map_mem2 (pairedCoordinateShear K dep z) R.F) p := by
  have hProdMapEstimate := ArithmeticCore.E.witt_coordinate_laws.2.2.2.2.1 _ _ _ h
    (fun (α : IsPlaneNorm dep × K.C) v => v (Prod.map (base_proof K dep τ) id α))
  have e : map_mem2 (pairedCoordinateShear K dep z) R.F =
      fun α ω => map_mem2 (embeddedDigitShear K dep τ z) R.Z (Prod.map (base_proof K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (hCompat44.mapComm2 z fun x => R.Z x ω) α).symm
  rw [e]
  exact hProdMapEstimate

theorem exponent_and_renaming_reduction : exponentBoundsReduction := by
  intro hScalingInput hBoundInput hAuxInput A n ι _ _ K dep τ hN hS R q m hg
  have hR := hScalingInput K dep τ hN hS
  have hCompat44 := hBoundInput K dep τ hN hS
  refine ⟨fun l => tagged_scale_log_bounds hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : finiteRenamingGroup, HasScaledCoefficientBound K q (fun l => m * slotExponent K τ l) 2 z →
      IsAdapted (renameFamily2 g R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : HasScaledCoefficientBound K q (fun l => m * slotExponent K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((hAuxInput K hN).2 R.Z (budget K dep) R.hCoordFamily hR.card.1).2.2
        (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.SignedDigitExpansion.slot β)) (base_slots_separated_by_points2 hR) (abs_coeff_mul_exp_le_exp_budget hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold IsAdapted at hg' ⊢
      exact hg'.trans (by linarith [hN.piBound2.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : IsAdapted (renameFamily2 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (map_mem2 (embeddedDigitShear K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact adapted_rename_one_front_slot_zero hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, adapted_transfer_to_paired_shear hCompat44 key⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
