/- Reading edition
Constructs scalar restrictions of dimension theories and Frobenius point reductions, and
establishes compatibility of base change with relative dimensions and equivariant models.
-/

import P.Auxiliary.F.FrobeniusPointReductionData
import P.Auxiliary.E.EquivariantModelTransport
import P.Auxiliary.A.AlgebraicBaseChangeOfDimensionTheories
import P.Auxiliary.M.MeasuredSystemsOverAlgebraicExtensions

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem arithmeticAction_map_algebraMap [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    act2 W (t.map (algebraMap K K')) x = act2 W t x := by
  funext k
  simp only [arithmeticAction_apply, Matrix.map_apply, algebraMap_smul]

theorem restrictScalars_map_arithmeticAction [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (act2 W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (act2 W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithmeticAction_map_algebraMap]

theorem restrictScalars_comap_arithmeticAction [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (act2 W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (act2 W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithmeticAction_map_algebraMap]

theorem restrictScalars_comap_funLeft (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem intMatrixCast_map_algebraMap {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (intMatrixCast K t).map (algebraMap K K') = intMatrixCast K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteRankModel.{0} K')

@[reducible] def restrictedModule : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] restrictedModule

theorem restricted_isScalarTower : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] restricted_isScalarTower

def restrictedSubmodules (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem restricted_isSubmoduleSystem : IsSubmoduleSystem K M.W (restrictedSubmodules K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, restrictScalars_map_arithmeticAction t B⟩
  closedUnderReindexing t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.closedUnderReindexing (t.map (algebraMap K K')) hC, restrictScalars_comap_arithmeticAction t C⟩

def restrictedSubmoduleSystem : SubmoduleModel.{0} K := SubmoduleModel.of_dist_le2 M.W (restrictedSubmodules K M) (restricted_isSubmoduleSystem K M)

theorem exists_restrictScalars_of_mem {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (restrictedSubmoduleSystem K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def restrictSubOrderIso (ι : Type) [Fintype ι] : M.Sub ι ≃o (restrictedSubmoduleSystem K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(exists_restrictScalars_of_mem K M A.2).choose, (exists_restrictScalars_of_mem K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (exists_restrictScalars_of_mem K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem restrictSubOrderIso_map (t : Matrix κ ι K) (B : M.Sub ι) :
    restrictSubOrderIso K M κ (B.map (t.map (algebraMap K K'))) = (restrictSubOrderIso K M ι B).map t :=
  Subtype.ext (restrictScalars_map_arithmeticAction t B.1)

theorem restrictSubOrderIso_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    restrictSubOrderIso K M ι (B.comap2 (t.map (algebraMap K K'))) = (restrictSubOrderIso K M κ B).comap2 t :=
  Subtype.ext (restrictScalars_comap_arithmeticAction t B.1)

theorem restrictSubOrderIso_symm_map (t : Matrix κ ι K) (A : (restrictedSubmoduleSystem K M).Sub ι) :
    (restrictSubOrderIso K M κ).symm (A.map t) =
        ((restrictSubOrderIso K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, restrictSubOrderIso_map, OrderIso.apply_symm_apply]

theorem restrictSubOrderIso_symm_comap (t : Matrix κ ι K) (A : (restrictedSubmoduleSystem K M).Sub κ) :
    (restrictSubOrderIso K M ι).symm (A.comap2 t) =
        ((restrictSubOrderIso K M κ).symm A).comap2 (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, restrictSubOrderIso_comap, OrderIso.apply_symm_apply]

theorem restrictSubOrderIso_blockSum (B : M.Sub ι) (C : M.Sub κ) :
    restrictSubOrderIso K M (ι ⊕ κ) (B.blockSum C) = (restrictSubOrderIso K M ι B).blockSum (restrictSubOrderIso K M κ C) :=
  Subtype.ext <| by
    show (AuxiliaryTheory.blockSum B.1 C.1).restrictScalars K =
        AuxiliaryTheory.blockSum (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [AuxiliaryTheory.blockSum, Submodule.restrictScalars_inf, restrictScalars_comap_funLeft]

theorem restrictSubOrderIso_stack {J : Type} [Fintype J] (B : J → M.Sub ι) :
    restrictSubOrderIso K M (ι × J) (SubmoduleModel.Sub.stack B) = SubmoduleModel.Sub.stack fun j => restrictSubOrderIso K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, restrictScalars_comap_funLeft]

variable (K M) in
abbrev restrictedRel {ι : Type} [Fintype ι] (A B : (restrictedSubmoduleSystem K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((restrictSubOrderIso K M ι).symm A) ((restrictSubOrderIso K M ι).symm B)

variable (K M) in
theorem restricted_isMeasuredSystem : IsMeasuredSystem (restrictedSubmoduleSystem K M) (restrictedRel K M) where
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le ((restrictSubOrderIso K M _).symm.monotone h)
  rel_refl A B := by simp only [restrictedRel, map_inf, M.rel_refl]
  rel_add h h' := M.rel_add ((restrictSubOrderIso K M _).symm.monotone h)
      ((restrictSubOrderIso K M _).symm.monotone h')
  rel_map t A B := by
    simp only [restrictedRel, map_sup, restrictSubOrderIso_symm_map, restrictSubOrderIso_symm_comap]
    exact M.rel_map _ _ _

variable (K M) in
theorem restricted_isStrictCompleteFinite : IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (restrictedSubmoduleSystem K M) (restrictedRel K M)
    (restricted_isMeasuredSystem K M)) where
  strict h := (restrictSubOrderIso K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (restrictSubOrderIso K M _).symm (A n))
        ((restrictSubOrderIso K M _).symm.monotone.comp hA) h
      exact ⟨restrictSubOrderIso K M _ B, fun n => by simpa [restrictedRel] using le n, by
          simpa [restrictedRel] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (restrictSubOrderIso K M _).symm (A n))
        ((restrictSubOrderIso K M _).symm.monotone.comp_antitone hA) h
      exact ⟨restrictSubOrderIso K M _ B, fun n => by simpa [restrictedRel] using le n, by
          simpa [restrictedRel] using lim⟩⟩
  fin := by simpa [restrictedRel] using M.fin

variable (K M) in
def restrictedDimensionTheory : FiniteRankModel.{0} K :=
  FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 (restrictedSubmoduleSystem K M) (restrictedRel K M) (restricted_isMeasuredSystem K M))
      (restricted_isStrictCompleteFinite K M)

variable (K M) in
def restrictSub (ι : Type) [Fintype ι] : M.Sub ι ≃o (restrictedDimensionTheory K M).Sub ι := restrictSubOrderIso K M ι

theorem restrictSub_map (t : Matrix κ ι K) (B : M.Sub ι) :
    restrictSub K M κ (B.map (t.map (algebraMap K K'))) = (restrictSub K M ι B).map t :=
  restrictSubOrderIso_map t B

theorem restrictSub_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    restrictSub K M ι (B.comap2 (t.map (algebraMap K K'))) = (restrictSub K M κ B).comap2 t :=
  restrictSubOrderIso_comap t B

theorem restrictSub_symm_map (t : Matrix κ ι K) (A : (restrictedDimensionTheory K M).Sub ι) :
    (restrictSub K M κ).symm (A.map t) =
        ((restrictSub K M ι).symm A).map (t.map (algebraMap K K')) :=
  restrictSubOrderIso_symm_map t A

theorem restrictSub_symm_comap (t : Matrix κ ι K) (A : (restrictedDimensionTheory K M).Sub κ) :
    (restrictSub K M ι).symm (A.comap2 t) =
        ((restrictSub K M κ).symm A).comap2 (t.map (algebraMap K K')) :=
  restrictSubOrderIso_symm_comap t A

theorem restrictSub_blockSum (B : M.Sub ι) (C : M.Sub κ) :
    restrictSub K M (ι ⊕ κ) (B.blockSum C) = (restrictSub K M ι B).blockSum (restrictSub K M κ C) :=
  restrictSubOrderIso_blockSum B C

theorem restrictSub_stack {J : Type} [Fintype J] (B : J → M.Sub ι) :
    restrictSub K M (ι × J) (SubmoduleModel.Sub.stack B) = SubmoduleModel.Sub.stack fun j => restrictSub K M ι (B j) :=
  restrictSubOrderIso_stack B

theorem restricted_dim_eq_dim_symm (A : (restrictedDimensionTheory K M).Sub ι) :
    FiniteRankModel.size2 (M := restrictedDimensionTheory K M) A = FiniteRankModel.size2 ((restrictSub K M ι).symm A) := by
  show (M.rel ((restrictSubOrderIso K M ι).symm A) ((restrictSubOrderIso K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem dim_restrictSub (B : M.Sub ι) : FiniteRankModel.size2 (M := restrictedDimensionTheory K M) (restrictSub K M ι B) =
    FiniteRankModel.size2 B := by
  rw [restricted_dim_eq_dim_symm, OrderIso.symm_apply_apply]

theorem iSup_mapVector_restrictSub {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) (restrictSub K M Unit (U i)) : (restrictedDimensionTheory K M).Sub ρ) =
      restrictSub K M ρ (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [FiniteRankModel.iSup_scaled_eq_map (M := restrictedDimensionTheory K M) v fun i => restrictSub K M Unit (U i),
    FiniteRankModel.iSup_scaled_eq_map (M := M) (v.map (algebraMap K K')) U, ← restrictSub_stack, ← restrictSub_map]
  rfl

def restrictGroupAction {G : Type} [Group G] (a : FiniteRankModel.GroupAction2 G M) : FiniteRankModel.GroupAction2 G (restrictedDimensionTheory K M) where
  hom g :=
    { app ι _ :=
        { toFun A := restrictSub K M ι ((a.hom g).app ι ((restrictSub K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      mapComm t A := by
        show restrictSub K M _ ((a.hom g).app _ ((restrictSub K M _).symm (A.map t))) =
          (restrictSub K M _ ((a.hom g).app _ ((restrictSub K M _).symm A))).map t
        rw [restrictSub_symm_map, (a.hom g).mapComm, restrictSub_map]
      comapComm t A := by
        show restrictSub K M _ ((a.hom g).app _ ((restrictSub K M _).symm (A.comap2 t))) =
          (restrictSub K M _ ((a.hom g).app _ ((restrictSub K M _).symm A))).comap2 t
        rw [restrictSub_symm_comap, (a.hom g).comapComm, restrictSub_comap] }
  one ι _ A := by
    show restrictSub K M ι ((a.hom 1).app ι ((restrictSub K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show restrictSub K M ι ((a.hom (g * h)).app ι ((restrictSub K M ι).symm A)) =
      restrictSub K M ι ((a.hom g).app ι ((restrictSub K M ι).symm
        (restrictSub K M ι ((a.hom h).app ι ((restrictSub K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  size2 g ι _ A := by
    show FiniteRankModel.size2 (M := restrictedDimensionTheory K M)
        (restrictSub K M ι ((a.hom g).app ι ((restrictSub K M ι).symm A))) = _
    rw [dim_restrictSub, a.size2, restricted_dim_eq_dim_symm]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : EquivariantModel ℚ} {T : Closed2}
  {b : PlaceEmbedding A.M T}

theorem restrict_model_transport_data (r : FrobeniusPointReduction A b K') :
    r.res.ModelTransportData (restrictedDimensionTheory K r.res.M)
        ⟨restrictSub K r.res.M Unit, (restrictSub K r.res.M Unit).monotone⟩
      (restrictGroupAction (⟨r.res.act, r.res.hActDim⟩ : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) r.res.M)) where
  size2 := dim_restrictSub
  top := (restrictSub K r.res.M Unit).map_top
  act g S := by
    show restrictSub K _ Unit ((r.res.act.hom g).app Unit
        ((restrictSub K _ Unit).symm (restrictSub K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show FiniteRankModel.size2 (restrictSub K _ Unit _ ⊓ restrictSub K _ Unit _) = FiniteRankModel.size2 _
    rw [← map_inf, dim_restrictSub]
  power c _ _ _ _ v x a hx := by
    show FiniteRankModel.size2 (M := restrictedDimensionTheory K r.res.M)
        (⨆ i, SubmoduleModel.Sub.mapVector (fun k => v k i) (restrictSub K _ Unit _)) =
      FiniteRankModel.size2 (M := restrictedDimensionTheory K r.res.M)
          (⨆ i, SubmoduleModel.Sub.mapVector (fun k => v k i) (restrictSub K _ Unit _))
    rw [iSup_mapVector_restrictSub, iSup_mapVector_restrictSub, dim_restrictSub, dim_restrictSub]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def restrictFrobeniusPointReduction (r : FrobeniusPointReduction A b K') : FrobeniusPointReduction A b K where
  res := (restrict_model_transport_data K r).transportModel
  red {ι} _ := ⟨fun S => restrictSub K r.res.M ι (r.red S), fun _ _ h =>
      (restrictSub K r.res.M ι).monotone (r.red.monotone h)⟩
  dim_red S := (dim_restrictSub _).trans (r.dim_red S)
  redStep x a hx := congrArg (restrictSub K r.res.M Unit) (r.redStep x a hx)
  map_renaming_eq_action g ι _ S := by
    show restrictSub K _ ι (r.red _) = restrictSub K _ ι ((r.res.act.hom g).app ι
      ((restrictSub K _ ι).symm (restrictSub K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.map_renaming_eq_action]
  red_add S S' := by
    show restrictSub K _ _ (r.red (S.blockSum S')) =
        (restrictSub K _ _ (r.red S)).blockSum (restrictSub K _ _ (r.red S'))
    rw [r.red_add, restrictSub_blockSum]
  red_shift_bounds t S := by
    obtain ⟨le, rel⟩ := r.red_shift_bounds t S
    have e : (restrictSub K r.res.M _ (r.red S)).map (intMatrixCast K t) =
        restrictSub K r.res.M _ ((r.red S).map (intMatrixCast K' t)) := by
      rw [← restrictSub_map, intMatrixCast_map_algebraMap]
    refine ⟨?_, ?_⟩
    · show (restrictSub K r.res.M _ (r.red S)).map (intMatrixCast K t) ≤
          restrictSub K r.res.M _ (r.red _)
      rw [e]
      exact (restrictSub K r.res.M _).monotone le
    · show (restrictedDimensionTheory K r.res.M).rel (restrictSub K r.res.M _ (r.red _))
        ((restrictSub K r.res.M _ (r.red S)).map (intMatrixCast K t)) ≤ _
      rw [e]
      show r.res.M.rel ((restrictSub K r.res.M _).symm (restrictSub K r.res.M _ _))
        ((restrictSub K r.res.M _).symm (restrictSub K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def frobeniusPointReductionAtPrime (A : ArithmeticModel) (P : Nat.Primes) : FrobeniusPointReduction A.toEquivariantModel (A.placeEmbedding P) (algClosureZMod P) where
  res := A.res P
  red := A.red P
  dim_red := A.dim_red P
  redStep := A.redStep P
  map_renaming_eq_action := A.map_renaming_eq_action P
  red_add := A.red_add P
  red_shift_bounds := A.red_shift_bounds P

end ArithmeticCore.NumberFields

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory

theorem left_mul_matrix_map_aut {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def baseChangeOrderHom {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem base_change_rel {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FiniteRankModel.rel_eq_ofReal, ValuedLattice.rel, FiniteRankModel.val_eq_dim, ← InfHomClass.map_inf, B.hDimPreserved]

variable [Algebra.IsAlgebraic K K']

theorem equivariant_baseChange (A : EquivariantModel K) {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange A.M N)
    {b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ModelTransportData N (baseChangeOrderHom B Unit) b where
  size2 := B.hDimPreserved Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hDimPreserved Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem base_change_map_dim_bound [Fintype K] {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'}
    (B : FiniteRankModel.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FiniteRankModel.size2 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteRankModel.size2 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := ScalarExtension.exists_finite_field_lift_matrix t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (ScalarExtension.card_slotIndex b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [left_mul_matrix_map_aut]

theorem exists_frobenius_base_change [Fintype K] {A : EquivariantModel ℚ} {T : Closed2} {b : PlaceEmbedding A.M T}
    (r : FrobeniusPointReduction A b K) :
    ∃ r' : FrobeniusPointReduction A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      FiniteRankModel.size2 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteRankModel.size2 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_algebraic_base_change (K' := K')
  obtain ⟨a, ha⟩ := B.exists_lifted_group_action ⟨r.res.act, r.res.hActDim⟩
  refine ⟨{ res := (equivariant_baseChange r.res B fun g => ha g Unit).transportModel
            red := (baseChangeOrderHom B _).comp r.red
            dim_red := fun S => (B.hDimPreserved _ _).trans (r.dim_red S)
            redStep := fun x c hx => congrArg (B.app Unit) (r.redStep x c hx)
            map_renaming_eq_action := fun g ι _ S => (congrArg (B.app ι) (r.map_renaming_eq_action g ι S)).trans (ha g ι _).symm
            red_add := fun S S' => (congrArg (B.app _) (r.red_add S S')).trans (B.app_prod _ _)
            red_shift_bounds := fun t S => ?_ }, fun t S => base_change_map_dim_bound B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.red_shift_bounds t S
  have e := B.mapComm (intMatrixCast K t) (r.red S)
  rw [intMatrixCast_map_algebraMap] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((base_change_rel B _ _).trans_le rel)⟩

end ArithmeticCore.NumberFields

end

end
