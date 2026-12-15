/- Reading edition
Proves that the row with entries 1 and y is a frame and combines cross-level approximation
hypotheses to establish residue basis frame compatibility.
-/

import P.NumberFields.C.CrossLevelResidueFrameReductionsPart2
import P.NumberFields.W.WittFramePairCombinationsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace AuxiliaryEstimateImplication
variable {p : ℕ} [Fact p.Prime]

theorem is_frame_pair_row [NeZero p] (y : ResidueClosureWittVectors p) : IsFrame2 (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [pairRow] at this

end AuxiliaryEstimateImplication

open AuxiliaryEstimateImplication in
theorem residue_basis_frames_of_approximation : AuxiliaryEstimateImplication := by
  intro lim hLim levels hExistsConstant p _ _ W _ D S U lam m hU hI ok o ho ξ combined ι hIotaSpec c t hξ hXi hReductionBound hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine hLim p W D S U lam m hU hI ok o ho ξ combined hξ hXi _ _ hunif (is_frame_pair_row _) fun k => ?_
    cases k
    · exact ⟨1, by simp [pairRow]⟩
    · refine ⟨0, ?_⟩
      simp only [pairRow, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have hcLe : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (PrimeFieldClosure p)ˣ := Units.mk0 t ht
  set X := coordForm ι (basisVector 1 : LevelVector p m)
  set V := shearedPair hIotaSpec X 0 with hV
  set V' : Bool → SampleDomain → ZMod (p ^ (o + 1)) := fun b ω => PrimeCoordinates.reduce2 p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with hOneLeE4
  set initialMatrix : Matrix Unit Bool (ResidueClosureWittVectors p) := pairRow ((p : ResidueClosureWittVectors p) ^ c) with hw0
  have hUniform : Uniform2 fun ω b => V' b ω := nondegenerate_coord_reduction hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNLeft, hNRight⟩, N', hN', hNPrimeLeft, hNPrimeRight⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ combined ι hIotaSpec hξ hXi hReductionBound hunif
  obtain ⟨C, hC⟩ := hExistsConstant p W D S U lam m hU hI ok o ho ι c u hIotaSpec N N' hcLe hReductionBound hunif hNLeft hNRight hNPrimeLeft hNPrimeRight
  have hint : combined V' initialMatrix e' = ξ V initialMatrix e :=
    hLim p W D S U lam m hU hI ok o ho ξ combined hξ hXi V initialMatrix hunif (is_frame_pair_row _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, pairRow]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, pairRow]⟩
  have hy : combined V' initialMatrix e' = S.G (indicatorWeight U) (o + 1) (o + 1)
      (fun ω => PrimeCoordinates.reduce2 p (o + 1) (hIotaSpec ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hLFalse : L false = 1 := rfl
    have hRowEq2 : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : ResidueClosureWittVectors p)) = initialMatrix := by
      ext _ b
      cases b <;> simp [hL, hw0, pairRow]
    have hY := WittSequence.nondegenerate_integer_combination hUniform L hLFalse
    rw [← hRowEq2, WittSequence.combination_law_unit_row hXi.2 hUniform L hLFalse, hOneLeE4, S.weightedGeneratorSum_single ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, shearedPair, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [PrimeCoordinates.reduce_add hle, PrimeCoordinates.reduce_mul hle, PrimeCoordinates.reduce_eq_castHom hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) = t := rfl
  have hx : HasGeometricApproximation p (fun D => unitAction2 (N.tor p D (inverseFrobeniusUnit D u)) • S.G (indicatorWeight U) (o + 1) (o + 1)
      (fun ω => PrimeCoordinates.reduce2 p (o + 1) (hIotaSpec ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : HasGeometricApproximation p (fun D => unitAction2 (N.tor p D (inverseFrobeniusUnit D u)) • ξ V initialMatrix e) (ξ V (scaleWittColumn true u initialMatrix) e) :=
      hN.2 initialMatrix e u (is_frame_pair_row _)
    have hTrueEq : scaleWittColumn true u initialMatrix = pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [scaleWittColumn, hw0, pairRow, htu, mul_comm]
    rw [hTrueEq, ← hint, hy] at h
    exact h
  have hx' : HasGeometricApproximation p (fun D => unitAction2 (N'.tor p D (inverseFrobeniusUnit D u⁻¹)) • S.G (indicatorWeight U) (o + 1) (o + 1)
      (fun ω => PrimeCoordinates.reduce2 p (o + 1) (hIotaSpec ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (combined V' (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : HasGeometricApproximation p (fun D => unitAction2 (N'.tor p D (inverseFrobeniusUnit D u⁻¹)) • combined V' initialMatrix e')
        (combined V' (scaleWittColumn false u⁻¹ initialMatrix) e') :=
      hN'.2 initialMatrix e' u⁻¹ (is_frame_pair_row _)
    have hfr : IsFrame2 (scaleWittColumn false u⁻¹ initialMatrix) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [scaleWittColumn, hw0, pairRow, htu, ht] at this
    have hunit : combined V' (Matrix.of fun α l => WittVector.teichmuller p t * scaleWittColumn false u⁻¹ initialMatrix α l) e' =
        combined V' (scaleWittColumn false u⁻¹ initialMatrix) e' := hXi.2.unit V' (scaleWittColumn false u⁻¹ initialMatrix) e' (fun _ => WittVector.teichmuller p t) hUniform hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have hRowEq2 : (Matrix.of fun α l => WittVector.teichmuller p t * scaleWittColumn false u⁻¹ initialMatrix α l) =
        pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [scaleWittColumn, hw0, pairRow, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [scaleWittColumn, hw0, pairRow, mul_comm]
    rw [← hunit, hRowEq2, hy] at h
    exact h
  exact WittSequence.limit_eq_of_controlled_approx lim hx' hx ⟨C, hC⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates
