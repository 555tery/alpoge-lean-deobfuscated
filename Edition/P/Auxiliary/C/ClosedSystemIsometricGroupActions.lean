/- Reading edition
Constructs an isometric group action on integrable lattice chains from a compatible action
on submodules and gives conditions for extending an action on generators.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
import P.Auxiliary.S.ShiftCompatibleSubmoduleCorrespondence
import P.Auxiliary.B.BlockSpansAndShiftedUnitJoins

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Closed2

structure GroupAction2 (T : Closed2) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.comap2 t) = app g S ⊓ (app g B).comap2 t
  blockSum : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.blockSum B) = (app g S).blockSum (app g B)
  scale2 : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.scale2 t S) = T.scale2 t (app g S)

namespace GroupAction2
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem inv_app_app (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem app_inv_app (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem app_le_app_iff (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.rel_eq_zero_of_le h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.rel_eq_zero_of_le h))⟩
theorem inf2 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [SubmoduleModel.Sub.comap_one] using a.inf_comap g 1 S hS S' hS'
theorem map_const_bot (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [SubmoduleModel.Sub.map_zero2] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem rel_base_app (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ base_pow_mem_closed S hS, a.o]
theorem rel_app_base (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ base_pow_mem_closed, a.o]
theorem action_mem_lattice (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.closure3 ι hS
  rw [mem_lattice_iff_rel_ne_top (a.mem g S hC), a.rel_base_app g hC]
  exact (T.fin S hS).2
theorem volume3 (g : Γ) (hS : S ∈ T.L ι) : T.toMeasuredLattice.volume3 (a.app g S) = T.toMeasuredLattice.volume3 S := by
  rw [MeasuredLattice.volume3, MeasuredLattice.volume3, a.rel_base_app g (T.closure3 ι hS), a.rel_app_base g (T.closure3 ι hS)]
theorem app_tensorPow_base (g : Γ) (t : ℝ) : a.app g (T.scale2 t (T.o.pow ι)) = T.scale2 t (T.o.pow ι) := by rw [a.scale2 g t _ base_pow_mem_closed, a.o]
theorem preserves_normalization_and_value (g : Γ) (h : T.isIntegralSaturated S) : T.isIntegralSaturated (a.app g S) ∧ T.growthRate (a.app g S) = T.growthRate S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.app_le_app_iff g h.1 base_pow_mem_closed).2 h.2.1
  · rw [← a.app_tensorPow_base g t, ← a.inf2 g h.1 (T.tensorPow_mem t _ base_pow_mem_closed), h.2.2 t ht, a.scale2 g t S h.1]
  · rw [growthRate, growthRate, ← a.rel g S h.1 _ (T.tensorPow_mem 1 _ base_pow_mem_closed), a.app_tensorPow_base]
private theorem saturation_app_le_app_saturation (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.hom_isSaturated (a.app g S) ≤ a.app g (T.hom_isSaturated S) :=
  let ⟨p, le, _⟩ := saturation_and_growth_limit hS ho
  saturation_le_of_le_saturated (a.mem g S hS) (a.preserves_normalization_and_value g p).1 ((a.app_le_app_iff g hS p.1).2 le)
theorem hom_isSaturated (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.hom_isSaturated S) = T.hom_isSaturated (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.app_le_app_iff g hS base_pow_mem_closed).2 ho
  have mem := (saturation_and_growth_limit (a.mem g S hS) ho').1.1
  have back := a.saturation_app_le_app_saturation g⁻¹ (a.mem g S hS) ho'
  rw [a.inv_app_app g hS, ← a.app_le_app_iff g (saturation_and_growth_limit hS ho).1.1 (a.mem _ _ mem), a.app_inv_app g mem] at back
  exact le_antisymm back (a.saturation_app_le_app_saturation g hS ho)
theorem preserves_family_relation (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.isClosedGLB s S) :
    T.isClosedGLB (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.app_le_app_iff g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.app_inv_app g hB, a.app_le_app_iff g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.app_le_app_iff g hB' (hs A hA)).1 ?_
  rw [a.app_inv_app g hB]
  exact low _ ⟨A, hA, rfl⟩

def actOnLattice (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.action_mem_lattice g A.2⟩
theorem actOnLattice_inf (g : Γ) (A B : T.L Unit) : a.actOnLattice g (A ⊓ B) = a.actOnLattice g A ⊓ a.actOnLattice g B :=
  Subtype.ext (a.inf2 g (T.closure3 _ A.2) (T.closure3 _ B.2))
theorem val_actOnLattice (g : Γ) (A : T.L Unit) : val (a.actOnLattice g A) = val A := a.volume3 g A.2
theorem actOnLattice_shift (g : Γ) (s : ℝ) (A : T.L Unit) : a.actOnLattice g (ShiftValuedLattice.shift s A) = ShiftValuedLattice.shift s (a.actOnLattice g A) := by
  have e : ∀ B : T.L Unit, (ShiftValuedLattice.shift s B).1 = T.scale2 (-s) B.1 := fun B => by rw [T.tensorPowEqShift, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.scale2 g _ _ (T.closure3 _ A.2)).trans (e (a.actOnLattice g A)).symm))
theorem actOnLattice_base (g : Γ) : a.actOnLattice g ShiftValuedLattice.base = ShiftValuedLattice.base := Subtype.ext (a.o g Unit)
theorem actOnLattice_le_shift (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.actOnLattice g n.pt ≤ ShiftValuedLattice.shift s (a.actOnLattice g n.pt) :=
  (ImportedChain.mapChain _ (a.actOnLattice_inf g) (a.val_actOnLattice g) (a.actOnLattice_shift g) (a.actOnLattice_base g) n).chain s hs
theorem integrable_app_rel_shift_base (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ValuedLattice.rel (a.actOnLattice g n.pt) (ShiftValuedLattice.shift r ShiftValuedLattice.base)) (Set.Ioi 0) :=
  (ImportedChain.mapChain _ (a.actOnLattice_inf g) (a.val_actOnLattice g) (a.actOnLattice_shift g) (a.actOnLattice_base g) n).integrableShift
theorem integrable_base_rel_shift_app (g : Γ) (n : T.X) : IntegrableOn
    (fun r => ValuedLattice.rel ShiftValuedLattice.base (ShiftValuedLattice.shift r (a.actOnLattice g n.pt))) (Set.Ioi 0) :=
  (ImportedChain.mapChain _ (a.actOnLattice_inf g) (a.val_actOnLattice g) (a.actOnLattice_shift g) (a.actOnLattice_base g) n).integrablePt
def actOnChains (g : Γ) (n : T.X) : T.X := ⟨a.actOnLattice g n.pt, a.actOnLattice_le_shift g n, a.integrable_app_rel_shift_base g n, a.integrable_base_rel_shift_app g n⟩
theorem actOnChains_one (n : T.X) : a.actOnChains 1 n = n := ImportedChain.ext (Subtype.ext (a.one _ (T.closure3 _ n.pt.2)))
theorem actOnChains_mul (g h : Γ) (n : T.X) : a.actOnChains (g * h) n = a.actOnChains g (a.actOnChains h n) :=
  ImportedChain.ext (Subtype.ext (a.mul g h _ (T.closure3 _ n.pt.2)))
theorem isometry_actOnChains (g : Γ) : Isometry (a.actOnChains g) :=
  ImportedChain.isometry_mapChain _ (a.actOnLattice_inf g) (a.val_actOnLattice g) (a.actOnLattice_shift g) (a.actOnLattice_base g)
theorem actOnChains_origin (g : Γ) : a.actOnChains g ImportedChain.o = ImportedChain.o := ImportedChain.ext (a.actOnLattice_base g)
def toMulAction2 : MulAction Γ T.X where
  smul := a.actOnChains
  one_smul := a.actOnChains_one
  mul_smul := a.actOnChains_mul
theorem exists_isometry_action_hom : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.actOnChains g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.actOnChains g
      invFun := a.actOnChains g⁻¹
      left_inv := fun n => by rw [← actOnChains_mul, inv_mul_cancel, actOnChains_one]
      right_inv := fun n => by rw [← actOnChains_mul, mul_inv_cancel, actOnChains_one]
      isometry_toFun := a.isometry_actOnChains g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.actOnChains_mul g h), fun _ _ => rfl⟩
end GroupAction2

theorem exists_lifted_group_action (T : Closed2) {A : Type} (U : A → T.Sub Unit) (gen : T.toMeasuredLattice.GeneratesByApproximation U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (volume3 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), IsRightInvertible v →
      T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => U (ψ g (α i))) = T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.scale2 t (U α) ∧ ∀ g, U (ψ g α') = T.scale2 t (U (ψ g α))) :
    ∃ a : T.GroupAction2 Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, ShiftedCorrespondence.ShiftCompatibleCorrespondence U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (BlockExpr.volume_eval_scale T.toMeasuredLattice T.toMeasuredLattice U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α hMem => by rw [NNReal.coe_one, one_mul]; exact volume3 g v α hMem) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have hRefl : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → ShiftedCorrespondence.Corresponds2 U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .refl2 gen hS
  have hTrans2 : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, ShiftedCorrespondence.Corresponds2 U (U ∘ ψ h) S S' →
      ShiftedCorrespondence.Corresponds2 U (U ∘ ψ g) S' S'' → ShiftedCorrespondence.Corresponds2 U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).comp_reindex h₁ h₂
  have hExistsPreimage : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, ShiftedCorrespondence.Corresponds2 U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).corresponding_image hS'
    have h₂ := (c g).corresponding_image h₁.right
    have h := hTrans2 g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).unique2 h (hRefl hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).map_mem2
    mem := fun g _ _ _ hS => ((c g).corresponding_image hS).right
    one := fun _ hS => (c 1).image_eq2 (hRefl hS)
    mul := fun g h _ _ _ hS =>
      (c _).image_eq2 (hTrans2 g h ((c h).corresponding_image hS) ((c g).corresponding_image ((c h).corresponding_image hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).rel_eq_of_mem_graphClosure ((c g).corresponding_image hS) ((c g).corresponding_image hS')
    o := fun g _ _ => (c g).image_eq2 (c g).corresponding_base_pow
    sup := fun g _ _ _ hS _ hS' => (c g).image_eq2 (((c g).corresponding_image hS).sup2 ((c g).corresponding_image hS'))
    map := fun g _ _ _ _ t _ hS => (c g).image_eq2 ((c g).corresponding_map t ((c g).corresponding_image hS))
    inf_comap := fun g _ _ _ _ t _ hS _ hB =>
      (c g).image_eq2 ((c g).corresponding_inf_comap (hExistsPreimage g) t ((c g).corresponding_image hS) ((c g).corresponding_image hB))
    blockSum := fun g _ _ _ _ _ hS _ hB => (c g).image_eq2 (((c g).corresponding_image hS).blockSum ((c g).corresponding_image hB))
    scale2 := fun g t _ _ _ hS => (c g).image_eq2 ((c g).corresponding_shift t ((c g).corresponding_image hS)) },
    fun g α => (c g).image_eq2 ((c g).generators_correspond α)⟩
end Closed2

end AuxiliaryTheory
