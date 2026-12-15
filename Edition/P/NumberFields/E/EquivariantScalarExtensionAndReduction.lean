/- Reading edition
Transports dimension-preserving group actions through scalar extension and uses distinct
ring homomorphisms to bound sums of relative dimensions after reduction.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData
import P.Auxiliary.M.MatrixRestrictionOfScalars
import P.Auxiliary.E.EquivariantModelTransport

section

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
    (SubmoduleModel.Sub.stack fun _ : n => U).map (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽))) ≤ SubmoduleModel.Sub.stack fun _ :
        n => U := by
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
private theorem exists_embed_eq_const_pi {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = SubmoduleModel.Sub.stack fun _ :
    n => U := by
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
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 ((a.hom g).app ι S) = FiniteRankModel.size2 S) :
        FiniteRankModel.GroupAction2 G N where
  hom g := st.liftHom7 (a.hom g)
  one ι _ S := st.embed_injective2 (by rw [embed_liftHom_apply, a.one])
  mul g h ι _ S := st.embed_injective2 (by simp only [embed_liftHom_apply, a.mul])
  size2 g ι _ S := mul_left_cancel₀ (card_cast_ne_zero2 (n := n))
      (by rw [← st.size2, ← st.size2, embed_liftHom_apply, hlg])

private theorem dim_extend {ι : Type} [Fintype ι] (U : M.Sub ι) : FiniteRankModel.size2 (st.diagonalLift ι U) =
    FiniteRankModel.size2 U := by
  refine mul_left_cancel₀ (card_cast_ne_zero2 (n := n)) ?_
  rw [← st.size2, embed_extend, FiniteRankModel.dim_prod]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem extend_top {ι : Type} [Fintype ι] : st.diagonalLift ι ⊤ = ⊤ :=
  st.embed_injective2 (by rw [embed_extend, SubmoduleModel.Sub.pi_top, map_top])

private theorem extend_inf {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.diagonalLift ι (U ⊓ V) = st.diagonalLift ι U ⊓ st.diagonalLift ι V :=
  st.embed_injective2 (by rw [map_inf (st.e ι), embed_extend, embed_extend, embed_extend]; exact SubmoduleModel.Sub.pi_inf
                                (fun _ => U) fun _ => V)

private theorem embed_stack_extend {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (SubmoduleModel.Sub.stack fun i => st.diagonalLift Unit (U i)) = SubmoduleModel.Sub.stack fun _ : n =>
        SubmoduleModel.Sub.stack U := by
  rw [SubmoduleModel.Sub.pi_eq_finset_inf_comap, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.embed_extend, expand_selection_matrix]
  refine SubmoduleModel.Sub.ext fun x => ?_
  simp only [SubmoduleModel.Sub.val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2, Function.comp_apply]
  exact forall_comm

private theorem card_mul_dim_iSup_mapVector {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽)
    (U : κ → M.Sub Unit) :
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

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

universe u

section FieldRingLemmas
variable {K G T : Type} [Field K] [CommRing G]

private theorem span_character_evaluations_eq_top (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra hNonzero
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNonzero)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0))
        (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def stackMatrices {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : FiniteRankModel.{u} K}

private theorem map_stackMatrices_eq_stack (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ}
    (hDataZ : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (stackMatrices s R) = SubmoduleModel.Sub.stack fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), act2 M.W (R τ) x = fun k => act2 M.W (stackMatrices s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact SubmoduleModel.Sub.mem_pi2.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => SubmoduleModel.Sub.mem_map2.1 (SubmoduleModel.Sub.mem_pi2.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        act2 M.W (R τ) w = (if τ = σ then (1 : K) else 0) • act2 M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, act2 M.W (R τ) w = v τ • act2 M.W (R τ) (z σ) := by
        intro v hvSpan
        induction hvSpan using Submodule.span_induction with
        | mem v hvSpan =>
          obtain ⟨a, rfl⟩ := hvSpan
          exact ⟨act2 M.W (ρ a) (z σ), hDataZ a ⟨z σ, hz σ, rfl⟩,
              fun τ => by rw [← arithmeticAction_mul_apply, hR, arithmeticAction_smul_apply]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ hvSpan hv' =>
          obtain ⟨w, hw, e⟩ := hvSpan
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw',
              fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ hvSpan =>
          obtain ⟨w, hw, e⟩ := hvSpan
          exact ⟨c • w, Z.1.smul_mem c hw,
              fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [span_character_evaluations_eq_top s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem sum_rel_character_images_le (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ}
    (hDataZ : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (SubmoduleModel.Sub.stack fun τ : s => Z'.map (R τ)) (SubmoduleModel.Sub.stack fun τ : s => Z.map (R τ)) :=
        (MeasuredSystem.rel_stack _ _ _).symm
    _ = M.rel (Z'.map (stackMatrices s R)) (Z.map (stackMatrices s R)) := by
        rw [map_stackMatrices_eq_stack s χ hχ R ρ hR hZ', map_stackMatrices_eq_stack s χ hχ R ρ hR hDataZ]
    _ ≤ M.rel Z' Z := MeasuredSystem.rel_map_le _ _ _ _

end FieldRingLemmas

section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem expand_scalar_matrix_apply {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    restrictScalarsMatrix b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k =
        i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [restrictScalarsMatrix]
  · simp [restrictScalarsMatrix, h]

private theorem intMatrixCast_mul2 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intMatrixCast L (s * t) = intMatrixCast L s * intMatrixCast L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem expand_intMatrixCast {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (t : Matrix κ ι ℤ) :
    restrictScalarsMatrix b (intMatrixCast 𝔽 t) = intMatrixCast ℚ (matrixTensorIdentity n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [restrictScalarsMatrix, matrixTensorIdentity, intMatrixCast, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem repr_integral_basis_cast {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem expand_integral_scalar_cast {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    restrictScalarsMatrix b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) =
        intMatrixCast ℚ (restrictScalarsMatrix ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [expand_scalar_matrix_apply, intMatrixCast, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← repr_integral_basis_cast hb]
    push_cast
    rfl
  · simp

private theorem expanded_scalar_mul_replicated {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t =
      matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t * restrictScalarsMatrix ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, expand_scalar_matrix_apply, matrixTensorIdentity, mul_comm]

private theorem reduction_matrix_mul_expanded_scalar (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    residueBasisMatrix ω π κ * intMatrixCast (algClosureZMod π.1) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) =
        π.upper_companion a • residueBasisMatrix ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.upper_companion (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : algClosureZMod π.1) =
      π.upper_companion a * π.upper_companion (ω j) := by
    have h1 : ∀ j', π.upper_companion (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : algClosureZMod π.1) =
        π.upper_companion ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, residueBasisMatrix, expand_scalar_matrix_apply, intMatrixCast, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, residueBasisMatrix, expand_scalar_matrix_apply, intMatrixCast, h]

private theorem intMatrixCast_mul_reduction_matrix (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) :
    intMatrixCast (algClosureZMod π.1) t * residueBasisMatrix ω π ι =
        residueBasisMatrix ω π κ * intMatrixCast (algClosureZMod π.1) (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, residueBasisMatrix, matrixTensorIdentity, intMatrixCast, mul_comm]

end Extension

section Stable
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω)

private theorem embed_map_integral_scalar_le {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (intMatrixCast ℚ (restrictScalarsMatrix ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← expand_integral_scalar_cast E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact U.1.smul_mem _ hx

private theorem red_embed_map_integral_scalar_le (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ)
    (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (intMatrixCast (algClosureZMod P) (restrictScalarsMatrix ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.red_shift_bounds P _ _).1.trans ((A.red P).monotone (embed_map_integral_scalar_le E U a))

end Stable

theorem reduction_bound_of_prime_bound : ReductionDefectBoundFromWittResidues := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (intMatrixCast 𝔽 t)) =
      (E.st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, expand_intMatrixCast]
  refine le_trans ?_ (A.red_shift_bounds P (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P, E.reduce2 ⟨P, τ⟩ (S.map (intMatrixCast 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t)))).map
          (residueBasisMatrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [EquivariantScalarExtension.reduce2, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P, (E.reduce2 ⟨P, τ⟩ S).map (intMatrixCast _ t) =
      ((A.red P (E.st.e ι S)).map (intMatrixCast (algClosureZMod P) (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t))).map
          (residueBasisMatrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [EquivariantScalarExtension.reduce2, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, intMatrixCast_mul_reduction_matrix]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t)))).map
      (intMatrixCast (algClosureZMod P) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact red_embed_map_integral_scalar_le E P _ a
  have hDataZ : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map
      (intMatrixCast (algClosureZMod P) (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t))).map
      (intMatrixCast (algClosureZMod P) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (intMatrixCast (algClosureZMod P) (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [SubmoduleModel.Sub.map_map2, ← intMatrixCast_mul2, expanded_scalar_mul_replicated, intMatrixCast_mul2, ← SubmoduleModel.Sub.map_map2]
    exact SubmoduleModel.Sub.map_mono2 _ (red_embed_map_integral_scalar_le E P S a)
  refine sum_rel_character_images_le s (fun τ => Pair.upper_companion ⟨P, τ⟩) ?_ (fun τ => residueBasisMatrix ω ⟨P, τ⟩ κ)
    (fun a => intMatrixCast (algClosureZMod P) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ (𝓞 𝔽)))))
        (fun τ a => reduction_matrix_mul_expanded_scalar ⟨P, τ⟩ a)
    hDataZ hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end ArithmeticCore.NumberFields

end

end
