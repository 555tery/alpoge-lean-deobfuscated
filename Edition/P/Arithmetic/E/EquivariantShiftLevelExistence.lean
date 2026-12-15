/- Reading edition
Proves that the projected shift construction respects renamings fixing the base variable
and constructs an equivariant level function agreeing with it on independent inputs.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace ShiftLevelExistence

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Q : ℕ} {Δ : Type}

theorem smul_projected_shift2 {Z : SampleDomain → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (hDataZ : Loc Z) (ha : Invariant2 Z a)
    {V : SampleDomain → ℤ} (hV : Loc V) {g : RenamingGroup} (hg : rename2 g Z = Z) :
    g • projectedShift2 Z x a l V = projectedShift2 Z x a l (rename2 g V) := by
  have loc : Loc (shift2 (x ∘ Z) V) := (hDataZ.pair2 hV).of_determined fun ω ω' h => by
    simp only [pair2, shift2, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [projectedShift2, projectedShift2, smul_stabilizer_proj, smul_box2, ha g hg, smul_comm, smul_partitionElement g loc]
  have move : rename2 g (shift2 (x ∘ Z) V) = shift2 (x ∘ rename2 g Z) (rename2 g V) := rfl
  rw [move, hg]

end ShiftLevelExistence

open ShiftLevelExistence in
theorem choose_model : ShiftLevelExistence := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hs.loc
  have hLiftSpec : Invariant2 E₀ (projectedShift2 Z x a l (lift2 E₀)) :=
    (fixed_proj (lift2 E₀) _).mono fun ω ω' h => by simp only [lift2, h]
  obtain ⟨eqv, -⟩ := orbit_extension_eqv_and_base h₀ hLiftSpec
  refine ⟨orbitExtension E₀ (projectedShift2 Z x a l (lift2 E₀)), eqv, fun E hE hEAux => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.pair2 i₀.2.1) (hEAux.1.pair2 hEAux.2.1)
    (Locality.same_law_pair_of_indep i₀ hEAux (Locality.same_law_of_nondegenerate h₀ hE) fun _ => rfl)
  have hRenameEZero : rename2 g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have hRenameZ : rename2 g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← hRenameEZero, orbit_extension_apply_smul hLiftSpec, smul_projected_shift2 l hs.loc hs.fix
      (i₀.1.of_determined fun ω ω' h => by simp only [lift2, h]) hRenameZ]
  rfl

end ArithmeticCore.E.PreliminaryApproximation
