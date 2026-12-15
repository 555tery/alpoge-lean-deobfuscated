/- Reading edition
Shows powers of constant coefficients of Witt relations lie in the relation space,
identifies auxiliary relation components, and proves a bounded Bézout-type power
decomposition for auxiliary relations.
-/

import P.NumberFields.W.WittHomogenizationTransferStatements
import P.Arithmetic.W.WeightedAuxiliaryBezoutIdentity
import P.Arithmetic.B.BaseChangeRelationLift

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex hQBound8 pairGradingTwist hSecondCoord relationWittFamily relationPolys pivotFrobeniusPow slot_bezout_identity indexWeight_single_eq_one)

private theorem coeff_zero_pow_mem_relation_space3 {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m k' : ℕ)
    (hk : 1 ≤ k') (r : CoordinateFamily p σ (CoordPolynomial K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ relationSpace p K (m + 1) k' r := by
  let v : CoordIndex (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoordPolynomial K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hMem := indexWeight_single_eq_one (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hMem.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hMem]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

private theorem auxiliary_relation_witt_eq {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ) (j : Fin s) :
    wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      relationWittFamily (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (selectedVariableFamily u) (Sum.inr ((j, ()), 1)) := by
  simp [wittRelationFamily4, extendedRelationPolys, relationWittFamily, relationPolys]

theorem auxiliary_relation_power_decomposition : BoundedSlotBezoutIdentity := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have hOneLe : 1 ≤ hSecondCoord k := by
      have hOneLePow := Nat.one_le_pow 8 k hk
      unfold hSecondCoord
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeff_zero_pow_mem_relation_space3 p (PrimeCoordinates.PrimeFieldClosure p) m (hSecondCoord k) hOneLe (wittRelationFamily4 p (m + 1) (extendedRelationPolys (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [auxiliary_relation_witt_eq]
    exact slot_bezout_identity ι Empty Unit n s k hn τ Empty.elim (selectedVariableFamily u) p j () a G

end ArithmeticCore.NumberFields.PositivelyHomogeneous
