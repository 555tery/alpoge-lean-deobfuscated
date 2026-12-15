/- Reading edition
Defines triple filtrations over the rationals and residue fields and proves degree,
reduction error, disjoint support additivity, and Gram pairing bounds.
-/

module

public import P.Auxiliary.M.ModularSumTripleFiltrationEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

variable {A : ArithmeticModel}
abbrev rationalTripleFiltration (A : ArithmeticModel) (y : Fin 3 → A.M.F) : A.M.F := genericFiberOrZero A.mass (zeroOneInfinity ℚ) y (0, 1)
abbrev residueTripleFiltration (A : ArithmeticModel) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  perfectFieldFiltration (K := AlgebraicClosure (ZMod P)) P (zeroOneInfinity _) w (0 : AlgebraicClosure (ZMod P))
def tripleDegreeCost (d : DegreeTheory A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

theorem triple_degree_and_reduction_bounds {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.isFiniteBasic (y v))
    (hρ : ∀ v, LocalModels.IsIntegerStep (y v) ρ) :
    A.isFiniteBasic (rationalTripleFiltration A y) ∧ LocalModels.IsIntegerStep (rationalTripleFiltration A y) (3 * ρ) ∧ d.D (rationalTripleFiltration A y) ≤ tripleDegreeCost d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ tripleDegreeCost d C y ρ) ∧
      ∀ P, dist (A.restrictValue P (rationalTripleFiltration A y)) (residueTripleFiltration A P fun v => A.restrictValue P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := setup_exists (M := A.M) standardThreePoints_injective (ρ := fun _ => ρ) hρ
  let E : ArithmeticModel.IntegralSupportData A 3 := ⟨D, standardThreeMatrices, fun v => (hg v).trans (chartMatrix_standardThreePoints ℚ v), det_standardThreeMatrices, hf, 1, entryNorm_standardThreeMatrices_le⟩
  have degree2 : D.degree2 = 3 * ρ := by simp [LocalModels.Data2.degree2, hR]
  have e : rationalTripleFiltration A D.z = (D.h A.mass).eval2 (intPairToRat (0, 1)) := by
    rw [show intPairToRat (0, 1) = (0, 1) by simp [intPairToRat]]
    exact gluedFiber_eq_genericFiber_of_eq _ D hg (zero_one_ne_zero ℚ)
  have eβ : d.nodeErrorBound C E (0, 1) = tripleDegreeCost d C D.z ρ := by
    simp [DegreeTheory.nodeErrorBound, tripleDegreeCost, E, degree2, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [rationalTripleFiltration, gluedFiber_eq_genericFiber_of_eq _ D hg (zero_one_ne_zero ℚ), ← degree2]
    exact D.supportFiltration_eval_boundedBy (zero_one_ne_zero ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := setup_exists (M := (A.res P).M) standardThreePoints_injective (ρ := fun _ => ρ)
      fun v => ArithmeticModel.bounded_by_reduce P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (chartMatrix_standardThreePoints _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (residueTripleFiltration A P fun v => A.restrictValue P (D.z v)) =
        (D'.h (A.res P).mass).eval2 (((0 : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P)) := by
      rw [Int.cast_zero, Int.cast_one, ← gluedFiber_eq_genericFiber_of_eq _ D' hg' (zero_one_ne_zero _), hz']
      exact charPGlued_eq_gluedFiber (A.res P).mass P standardThreePoints_injective (fun v => ⟨ρ, ArithmeticModel.bounded_by_reduce P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.degree2 : ℝ) * _ = _
    rw [degree2]
    push_cast
    ring

theorem triple_box_of_disjoint_support {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, LocalModels.IsIntegerStep (y v) ρ) (hf : ∀ v, LocalModels.IsIntegerStep (f v) ρ)
    {I I' : Finset CoordSlot} (hI' : Disjoint I I')
    (copyTailWeight : ∀ v a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 A.F I') Unit ((f v).step a)) :
    rationalTripleFiltration A (fun v => y v ⊞₂ f v) = rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f := by
  obtain ⟨D'', hDSpec, hDAux, -⟩ := setup_exists (M := A.M) standardThreePoints_injective fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := setup_exists (M := A.M) standardThreePoints_injective (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := setup_exists (M := A.M) standardThreePoints_injective (ρ := fun _ => ρ) hf
  rw [← hDAux, rationalTripleFiltration, rationalTripleFiltration, rationalTripleFiltration, gluedFiber_eq_genericFiber_of_eq _ D hg (zero_one_ne_zero ℚ), gluedFiber_eq_genericFiber_of_eq _ D' hg' (zero_one_ne_zero ℚ),
    gluedFiber_eq_genericFiber_of_eq _ D'' hDSpec (zero_one_ne_zero ℚ)]
  exact A.genericFiber_add_of_disjoint D D' D'' I I' hI' copyTailWeight wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (hDSpec v).trans (hg v).symm⟩ (congrFun hDAux) _ (zero_one_ne_zero ℚ)

theorem sum_gram_le_triple_gram {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, LocalModels.IsIntegerStep (f v) ρ) (u : A.M.F) :
    ∑ v, MetricCone.pairing2 (f v) u ≤ MetricCone.pairing2 (rationalTripleFiltration A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := setup_exists (M := A.M) standardThreePoints_injective (ρ := fun _ => ρ) hf
  rw [rationalTripleFiltration, gluedFiber_eq_genericFiber_of_eq _ D hg (zero_one_ne_zero ℚ)]
  exact LocalModels.scaled_adjoint_product_nonneg D _ (zero_one_ne_zero ℚ) u

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
