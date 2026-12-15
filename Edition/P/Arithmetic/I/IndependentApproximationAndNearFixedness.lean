/- Reading edition
Constructs modular approximations independent of prescribed coordinates and uses limit
estimates to transfer near fixedness through inverse actions and relax its parameters.
-/

import P.Arithmetic.I.IndependentRenamingReductionStatements
import P.PrimeCoordinates.R.RenamingSupportsAndConjugation

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.HasBoundedFibers.isWindowWeight.PrimePowerApproximation
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.HasBoundedFibers

theorem exists_indep_modular_approximation (hV : wittCoordinateLaws) : IndependentApproximation := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVAux2, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p hVAux hSeparation hEZero
  obtain ⟨⟨J, hBound⟩, -⟩ := hEZero.1
  obtain ⟨g, K, hK, hex⟩ := PrimeCoordinates.exists_involutive_swap_disjoint (J \ I') (I ∪ I')
  have hRenaming := (PrimeCoordinates.isInvolutiveSwap.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : renameFamily2 g V = V := funext fun α => PrimeCoordinates.Renaming.rename_eq_of_disjoint hRenaming hdisj (hVAux α)
  have hRenamedEvent := hVAux2 q V E₀ p hEZero (fun α => ⟨I', hVAux α⟩) g
  rw [hfix] at hRenamedEvent
  refine ⟨fun α => rename2 g (E₀ α), hRenamedEvent, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset CoordSlot)) : Set CoordSlot) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hBound
  have hInterDisjoint : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hXMemI := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hXMemI
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hXMemI))
  have hDependsOnInterUnion : DependsOn (fun ω α => rename2 g (E₀ α) ω) (((J ∩ I' ∪ K : Finset CoordSlot)) : Set CoordSlot) :=
    PrimeCoordinates.isInvolutiveSwap.depends_on_rename hex hInterDisjoint hJ'
  refine PrimeCoordinates.indep_of_disjoint_supports hDependsOnInterUnion (PrimeCoordinates.RenamingInvariance.restrict_dependsOn I) ?_
  rw [Finset.disjoint_left] at hK hSeparation ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact hSeparation hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem hShift6 (hW : limitEstimateLaws) : InverseActionTransfer := by
  obtain ⟨-, -, -, -, -, -, -, hClosure14, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine hClosure14 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => rename2 g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : rename2 (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc rename2 (g * h * g⁻¹) (fun ω α => E α ω) = rename2 g (rename2 h (rename2 g⁻¹ (fun ω α => E α ω))) := rfl
        _ = rename2 g (rename2 g⁻¹ (fun ω α => E α ω)) := congrArg (rename2 g) hh
        _ = rename2 (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.restrictValue P (g⁻¹ • y) = g⁻¹ • A.restrictValue P y := ArithmeticModel.reduce_action P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem near_fixed_mono_of_limit_estimate_laws (hW : limitEstimateLaws) : NearFixedOfApproxMono := by
  obtain ⟨-, -, -, -, -, -, -, hClosure14, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine hClosure14 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem independent_approximation_reduction : IndependentApproximationReduction := fun hV _ => exists_indep_modular_approximation hV
theorem inverse_action_transfer_reduction : InverseActionTransferReduction := fun _ hW => hShift6 hW
theorem near_fixed_mono_reduction : NearFixedMonoReduction := fun _ hW => near_fixed_mono_of_limit_estimate_laws hW

end ArithmeticCore.E.HasBoundedFibers.isWindowWeight.PrimePowerApproximation
