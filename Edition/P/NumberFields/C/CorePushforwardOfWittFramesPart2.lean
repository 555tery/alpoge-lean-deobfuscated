/- Reading edition
Combines preservation of torus actions, controlled approximation and block witnesses to
transport Witt frame base laws and block torus approximation along a core map.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel Core)

namespace CorePushforwardPreservation
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} (c : Core W) {n : ℕ}

theorem core_preserves_dim : FiniteRankModel.PreservesDim c.φ := c.size2

theorem core_map_torus_action (N : GradingRep c.W'.M) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (x : c.W'.M.F) :
    c.shiftIncrement (unitAction2 (N.tor p D t) • x) = unitAction2 ((N.map (core_preserves_dim c)).tor p D t) • c.shiftIncrement x := by
  rw [← N.map_tor (core_preserves_dim c)]
  exact mapFilt_unitAction (core_preserves_dim c) _ x

theorem core_controlled_approx_iff {x y : c.W'.M.F} {δ : ℝ} : ControlledApprox (c.shiftIncrement x) (c.shiftIncrement y) δ ↔ ControlledApprox x y δ := approx_mapFilt_iff (core_preserves_dim c)

theorem core_map_cancels_on_steps (N : GradingRep c.W'.M) {x : c.W'.M.F} (h : N.CancelsOnSteps x) : (N.map (core_preserves_dim c)).CancelsOnSteps (c.shiftIncrement x) :=
  (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff c.φ ((core_preserves_dim c) Unit)).2 h

theorem pushforward_column_torus_compat {ζ : PrimePowerCombination c.W' n} {ξ : WittFrameCombination c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → SampleDomain → ZMod (p ^ n)} {l : A} {N : GradingRep c.W'.M} (h : ColumnTorusCompatibility ζ ξ Z l N) :
    ColumnTorusCompatibility (pushforwardFrame c ζ) (fun Z w a => c.shiftIncrement (ξ Z w a)) Z l (N.map (core_preserves_dim c)) := by
  refine ⟨fun a => core_map_cancels_on_steps c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← core_map_torus_action]
  exact (core_controlled_approx_iff c).2 hD

variable [NeZero p]

theorem pushforward_witt_frame_base_laws {ζ : PrimePowerCombination c.W' n} {ξ : WittFrameCombination c.W' n} (h : WittFrameBaseLaws ζ ξ) :
    WittFrameBaseLaws (pushforwardFrame c ζ) fun Z w a => c.shiftIncrement (ξ Z w a) where
  base E a hE := congrArg c.shiftIncrement (h.base E a hE)
  pull Z L w a hDataZ hL hw := congrArg c.shiftIncrement (h.pull Z L w a hDataZ hL hw)
  hEquivariant Z w a g hDataZ hw := (c.pushforward_action g _).symm.trans (congrArg c.shiftIncrement (h.hEquivariant Z w a g hDataZ hw))
  congr Z w w' a hDataZ hw hd := congrArg c.shiftIncrement (h.congr Z w w' a hDataZ hw hd)
  lim_mem Z l hDataZ := by
    obtain ⟨_, hN⟩ := h.lim_mem Z l hDataZ
    exact ⟨_, pushforward_column_torus_compat c hN⟩
  remove_basic_tensor := by
    intro _ B _ _ _ _ Z Z' hDataZ hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.remove_basic_tensor (B := B) Z Z' hDataZ hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, pushforward_column_torus_compat c k, pushforward_column_torus_compat c k'⟩
  shearMatrix E a α γ i χ ne hE hl := congrArg c.shiftIncrement (h.shearMatrix E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem mapFiltration_comp2 {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleModel.Hom c.W'.M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim φ) (x : Ω.F) :
    FiniteRankModel.mapFiltration (c.φ.comp φ) (h.comp (core_preserves_dim c) Unit) x = c.shiftIncrement (FiniteRankModel.mapFiltration φ (h Unit) x) := Filtration2.ext rfl

def pushforwardBlockData {ζ : PrimePowerCombination c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}
    (b : BlockData ζ κ j E) : BlockData (pushforwardFrame c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  size2 β := (b.size2 β).comp (core_preserves_dim c)
  trace_zero_on_real_span β β' N N' ne hN hN' := by
    rw [mapFiltration_comp2 c (b.size2 β), mapFiltration_comp2 c (b.size2 β'), (c.gram_norm_pushforward _ _).1, b.trace_zero_on_real_span β β' N N' ne hN hN']
  shiftValue β y i hi := by rw [mapFiltration_comp2 c (b.size2 β), b.shiftValue β y i hi]; rfl
  unitValue β i hi := by rw [mapFiltration_comp2 c (b.size2 β), b.unitValue β i hi]; rfl

theorem pushforward_block_torus_approx {ζ : PrimePowerCombination c.W' n} {ξ : WittFrameCombination c.W' n} {κ : ℝ} (h : blockTorusApproximation ζ ξ κ) :
    blockTorusApproximation (pushforwardFrame c ζ) (fun Z w a => c.shiftIncrement (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨pushforwardBlockData c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (approx_mapFilt_iff (core_preserves_dim c)).2 (hD x hx)
  rw [mapFilt_unitAction (core_preserves_dim c), map_wittTorusProduct _ _ (core_preserves_dim c)] at key
  exact key

end CorePushforwardPreservation

theorem core_pushforward_preservation : CorePushforwardPreservation := fun _ _ _ _ c _ _ _ _ =>
  ⟨CorePushforwardPreservation.pushforward_witt_frame_base_laws c, CorePushforwardPreservation.pushforward_block_torus_approx c⟩

end ArithmeticCore.NumberFields
