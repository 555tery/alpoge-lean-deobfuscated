/- Reading edition
Builds the 𝔽-model from a restriction-of-scalars datum by lifting subobjects through the
injective stacking embedding, transporting group actions and dimensions, and proves
equivariant scalar extensions always exist.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2
import P.Auxiliary.M.MatrixRestrictionOfScalars
import P.Auxiliary.E.EquivariantModelTransport

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FiniteRankModel.{0} ℚ} {N : FiniteRankModel.{0} 𝔽}

private theorem expand_scalar_matrix {ι : Type} [DecidableEq ι] (a : 𝔽) :
    restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [restrictScalarsMatrix]
  · simp [restrictScalarsMatrix, h]

private theorem expand_selection_matrix {ι κ : Type} (f : κ → ι) :
    restrictScalarsMatrix b (selectionMatrix 𝔽 f) = selectionMatrix ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [restrictScalarsMatrix, selectionMatrix]
    · simp [restrictScalarsMatrix, selectionMatrix, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [restrictScalarsMatrix, selectionMatrix, h]

private theorem stack_map_expanded_scalar_le {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (SubmoduleModel.Sub.stack fun _ : n => U).map (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽))) ≤ SubmoduleModel.Sub.stack fun _ : n => U := by
  rw [expand_scalar_matrix]
  exact ScalarExtension.map_stack_kronecker_identity_le _ U

omit [Algebra ℚ 𝔽] in
private theorem map_scalar_matrix_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem card_cast_ne_zero2 [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace RestrictionOfScalars
variable (st : RestrictionOfScalars b M N) [Nonempty n]

omit [Nonempty n] in
private theorem embed_map_expanded_scalar_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (map_scalar_matrix_le S a)

include st in
private theorem embed_le_embed_iff {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : FiniteRankModel.size2 (S ⊓ T) = FiniteRankModel.size2 S := by
    have e := congrArg FiniteRankModel.size2 (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.size2, st.size2] at e
    exact mul_left_cancel₀ (card_cast_ne_zero2 (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (FiniteRankModel.dim_strictMono lt).ne
  · exact inf_eq_left.1 eq

private theorem embed_injective2 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.embed_le_embed_iff.1 h.le) (st.embed_le_embed_iff.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem embed_lift {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem exists_embed_eq_const_pi {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = SubmoduleModel.Sub.stack fun _ : n => U := by
  classical exact st.jet_block_map_eq_top _ (stack_map_expanded_scalar_le U)

omit [Nonempty n] in
private theorem exists_embed_eq_hom_app (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.jet_block_map_eq_top _ fun a => ?_
  rw [← φ.mapComm]
  exact φ.mono (st.embed_map_expanded_scalar_le S a)

private def diagonalLift (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (SubmoduleModel.Sub.stack fun _ : n => U)
  monotone' U V h := st.embed_le_embed_iff.1 (by
    rw [st.embed_lift (st.exists_embed_eq_const_pi U), st.embed_lift (st.exists_embed_eq_const_pi V)]
    exact SubmoduleModel.Sub.pi_mono2 fun _ => h)

private theorem embed_extend {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.diagonalLift ι U) = SubmoduleModel.Sub.stack fun _ : n => U :=
  st.embed_lift (st.exists_embed_eq_const_pi U)

private def liftHomApp (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem embed_liftHomApp (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.liftHomApp φ ι S) = φ.app _ (st.e ι S) :=
  st.embed_lift (st.exists_embed_eq_hom_app φ S)

private def liftHom7 (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) : N.toSubmoduleModel.Hom N.toSubmoduleModel where
  app ι _ :=
    { toFun := st.liftHomApp φ ι
      map_sup' := fun S T => st.embed_injective2 (by simp only [map_sup, embed_liftHomApp])
      map_inf' := fun S T => st.embed_injective2 (by simp only [map_inf, embed_liftHomApp])
      map_top' := st.embed_injective2 (by simp only [map_top, embed_liftHomApp])
      map_bot' := st.embed_injective2 (by simp only [map_bot, embed_liftHomApp]) }
  mapComm t S := st.embed_injective2 (by
    show st.e _ (st.liftHomApp φ _ (S.map t)) = st.e _ ((st.liftHomApp φ _ S).map t)
    simp only [st.map, embed_liftHomApp, φ.mapComm])
  comapComm t S := st.embed_injective2 (by
    show st.e _ (st.liftHomApp φ _ (S.comap2 t)) = st.e _ ((st.liftHomApp φ _ S).comap2 t)
    simp only [st.comap, embed_liftHomApp, φ.comapComm])

private theorem embed_liftHom_apply (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.liftHom7 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.embed_liftHomApp φ S

private def liftGroupAction {G : Type} [Group G] (a : SubmoduleModel.GroupAction2 G M.toSubmoduleModel)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 ((a.hom g).app ι S) = FiniteRankModel.size2 S) : FiniteRankModel.GroupAction2 G N where
  hom g := st.liftHom7 (a.hom g)
  one ι _ S := st.embed_injective2 (by rw [embed_liftHom_apply, a.one])
  mul g h ι _ S := st.embed_injective2 (by simp only [embed_liftHom_apply, a.mul])
  size2 g ι _ S := mul_left_cancel₀ (card_cast_ne_zero2 (n := n)) (by rw [← st.size2, ← st.size2, embed_liftHom_apply, hlg])

private theorem dim_extend {ι : Type} [Fintype ι] (U : M.Sub ι) : FiniteRankModel.size2 (st.diagonalLift ι U) = FiniteRankModel.size2 U := by
  refine mul_left_cancel₀ (card_cast_ne_zero2 (n := n)) ?_
  rw [← st.size2, embed_extend, FiniteRankModel.dim_prod]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem extend_top {ι : Type} [Fintype ι] : st.diagonalLift ι ⊤ = ⊤ :=
  st.embed_injective2 (by rw [embed_extend, SubmoduleModel.Sub.pi_top, map_top])

private theorem extend_inf {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.diagonalLift ι (U ⊓ V) = st.diagonalLift ι U ⊓ st.diagonalLift ι V :=
  st.embed_injective2 (by rw [map_inf (st.e ι), embed_extend, embed_extend, embed_extend]; exact SubmoduleModel.Sub.pi_inf (fun _ => U) fun _ => V)

private theorem embed_stack_extend {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (SubmoduleModel.Sub.stack fun i => st.diagonalLift Unit (U i)) = SubmoduleModel.Sub.stack fun _ : n => SubmoduleModel.Sub.stack U := by
  rw [SubmoduleModel.Sub.pi_eq_finset_inf_comap, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.embed_extend, expand_selection_matrix]
  refine SubmoduleModel.Sub.ext fun x => ?_
  simp only [SubmoduleModel.Sub.val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2, Function.comp_apply]
  exact forall_comm

private theorem card_mul_dim_iSup_mapVector {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * FiniteRankModel.size2 (⨆ i, SubmoduleModel.Sub.mapVector (fun r => v r i) (st.diagonalLift Unit (U i))) =
      FiniteRankModel.size2 (⨆ p : κ × n, SubmoduleModel.Sub.mapVector (fun r => restrictScalarsMatrix b v r p) (U p.1)) := by
  rw [FiniteRankModel.iSup_scaled_eq_map, ← st.size2, st.map, st.embed_stack_extend]
  exact congrArg FiniteRankModel.size2 (ScalarExtension.map_stack_restrict_matrix_eq_iSup b v U)

private theorem model_transport_data (A : EquivariantModel ℚ) (st : RestrictionOfScalars b A.M N) :
    A.ModelTransportData N (st.diagonalLift Unit) (st.liftGroupAction A.act A.hActDim) where
  size2 := st.dim_extend
  top := st.extend_top
  act g S := st.embed_injective2 (by
    show st.e _ ((st.liftHom7 (A.act.hom g)).app Unit (st.diagonalLift Unit S)) = _
    rw [embed_liftHom_apply, embed_extend, embed_extend, SubmoduleModel.Hom.app_pi])
  pair _ _ _ _ a a' := by
    rw [← extend_inf, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, dim_extend]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (card_cast_ne_zero2 (n := n)) (by
    rw [st.card_mul_dim_iSup_mapVector, st.card_mul_dim_iSup_mapVector]
    exact A.power c (restrictScalarsMatrix b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end RestrictionOfScalars
end Stable

theorem exists_equivariant_scalar_extension : EquivariantScalarExtensionExistence := by
  intro baseParam A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := baseParam 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (RestrictionOfScalars.model_transport_data A st).transportModel
           st := st
           act := fun g _ _ S => st.embed_liftHom_apply (A.act.hom g) S
           ext := st.diagonalLift
           st_ext := fun _ _ U => st.embed_extend U
           step := fun _ _ => rfl }⟩

end ArithmeticCore.NumberFields
