/- Reading edition
Proves that filtration maps commute with continuous reparametrization and establishes near
fixedness results for scalar multiplication, nearby points and composition.
-/

import P.Arithmetic.I.IndependentRenamingReductionStatements
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.F.FiltrationSumAndProfileCalculus
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.E.EquivariantFiltrationModelErgodicity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.HasBoundedFibers.isWindowWeight.HasLabelSymmetry
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.HasBoundedFibers

theorem filtration_map_comp {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : Filtration2.FrobeniusData φ) (hc : Continuous φ) (x : Filtration2 L) :
    Filtration2.map2 f hWitness ht (Filtration2.comp φ h x) = Filtration2.comp φ h (Filtration2.map2 f hWitness ht x) := by
  ext a
  rw [Filtration2.step_map]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [Filtration2.FiltrationCalculus.step_comp_eq_top h _ h1, Filtration2.FiltrationCalculus.step_comp_eq_top h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [Filtration2.FiltrationCalculus.step_comp_eq_bot h _ h2, Filtration2.FiltrationCalculus.step_comp_eq_bot h _ h2,
      Filtration2.map_bot_of_val_eq f hWitness]
  push_neg at h1 h2
  obtain ⟨lowerBound, hLowerBound⟩ := h1
  obtain ⟨upperWitness, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨lowerBound, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 hLowerBound)⟩
  have hSuperlevelNonempty : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨upperWitness, hb1⟩
  have hSuperlevelClosed : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := hSuperlevelClosed.csInf_mem hSuperlevelNonempty hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [Filtration2.FiltrationCalculus.step_comp_of_iff h _ hiff, Filtration2.FiltrationCalculus.step_comp_of_iff h _ hiff]
  all_goals exact rfl

theorem near_fixed_transform_reduction : NearFixedTransformReduction := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP hNotMem31 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at hNotMem31
    obtain ⟨hs, hc⟩ := hM P hP hNotMem31.2
    have hPhiSpec := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP hNotMem31.1 _ hPhiSpec⟩
    rw [hw P hP _ g hPhiSpec.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem near_fixed_pair_reduction : NearFixedPairReduction := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP hNotMem31 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at hNotMem31
    obtain ⟨⟨hP1, hP2⟩, hRemainingSpec⟩ := hNotMem31
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · show (A.res P).modularAction g (u ⊞₂ u') = u ⊞₂ u'
      rw [EquivariantModel.actOn_add]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP hRemainingSpec).2.1
      have hConeMetricBound := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible (A.restrictValue P y) (A.restrictValue P y') u u'
      have degree_blockSum_ge := dist_triangle (A.restrictValue P (y ⊞₂ y')) (A.restrictValue P y ⊞₂ A.restrictValue P y') (u ⊞₂ u')
      linarith

theorem near_fixed_smul_reduction : NearFixedSmulReduction := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP hNotMem31 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).modularAction g (ξ • u) = ξ • u
    rw [EquivariantModel.actOn_smul]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [ArithmeticModel.reduce_smul, AuxiliaryTheory.MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem near_fixed_of_dist_reduction : NearFixedOfDistReduction := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP hNotMem31 E hE
  refine ⟨u, hu, ?_⟩
  have hReduceDistLe : dist (A.restrictValue P y') (A.restrictValue P y) ≤ dist y' y := by
    simpa using (AuxiliaryTheory.ArithmeticModel.lipschitz_reduce (A := A) P).dist_le_mul y' y
  have degree_blockSum_ge := dist_triangle (A.restrictValue P y') (A.restrictValue P y) u
  linarith

theorem near_fixed_comp_reduction : NearFixedCompReduction := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP hNotMem31 E hE
  refine ⟨Filtration2.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := filtration_map_comp (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).hActDim g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (Filtration2.comp φ hφ) (hu g hg))
  · have e1 : A.restrictValue P (Filtration2.comp φ hφ y) = Filtration2.comp φ hφ (A.restrictValue P y) :=
      filtration_map_comp (A.red P (ι := Unit)) (A.dim_red P) (A.reduction_top P) hφ hL.continuous y
    rw [e1]
    refine ((Filtration2.lipschitz_comp hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end ArithmeticCore.E.HasBoundedFibers.isWindowWeight.HasLabelSymmetry
