/- Reading edition
Obtains a plane model bound using fifteen growth jumps and constructs a computable bound
in genus and field degree when the initial function is computable.
-/

module
public import P.Arithmetic.N.NineJumpChartTransferEstimate
public import P.Arithmetic.S.SixJumpPlaneModelBound
public import P.Arithmetic.C.ChartTreeAssemblyForPlaneModelBounds

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta

theorem plane_model_bound_of_fifteen_jumps {G : ℕ → ℕ} (h : IsWittGluingLogBound G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    PlaneHeightBoundForGenusDegree g d (jump2^[15] G (g + d) : ℕ) := by
  rw [show 15 = 6 + 9 from rfl, Function.iterate_add_apply]
  exact plane_model_bound_of_six_jumps (h.1.jump_iterate_step_bounded 9) (chart_transfer_of_nine_jumps h
      filtered_chart_tree_properties) hg d

theorem exists_computable_plane_model_bound {G : ℕ → ℕ} (hG : Computable G) (h : IsWittGluingLogBound G) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → PlaneHeightBoundForGenusDegree g d (A g d) :=
  ⟨fun g d => jump2^[15] G (g + d), (computable_iterate_jump4 hG 15).comp Primrec.nat_add.to_comp,
    fun _ d hg => plane_model_bound_of_fifteen_jumps h hg d⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
