/- Reading edition
Combines integral matrix expansion, residue basis identities and compatibility with
reindexing and block sums to establish reduction laws for equivariant scalar extensions.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

namespace ScalarExtensionReduction

private theorem int_matrix_cast_mul4 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem int_matrix_cast_one3 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem int_matrix_cast_selection_matrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : intMatrixCast R (selectionMatrix ℤ f) =
    selectionMatrix R f :=
  selection_map (Int.castRingHom R) f

private theorem castMatrix_selectionMatrix_transpose (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    intMatrixCast R (Matrix.transpose (selectionMatrix ℤ f)) = Matrix.transpose (selectionMatrix R f) := by
  show (Matrix.transpose (selectionMatrix ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (int_matrix_cast_selection_matrix R f)

private theorem selection_matrix_symm_mul_eq_one (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    selectionMatrix R e.symm * selectionMatrix R e = 1 := by
  rw [selection_mul_selection, e.self_comp_symm, selection_id]

private theorem reindex_mul_reindex_symm (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    selectionMatrix R e * selectionMatrix R e.symm = 1 := by
  rw [selection_mul_selection, e.symm_comp_self, selection_id]

private theorem red_map_of_integral_inverse (A : ArithmeticModel) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (htSpec : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (intMatrixCast ℚ t)) = (A.red P X).map (intMatrixCast _ t) := by
  refine le_antisymm ?_ (A.red_shift_bounds P t X).1
  have h := (A.red_shift_bounds P s (X.map (intMatrixCast ℚ t))).1
  rw [SubmoduleModel.Sub.map_map2, ← int_matrix_cast_mul4, hst, int_matrix_cast_one3, SubmoduleModel.Sub.map_one2] at h
  calc A.red P (X.map (intMatrixCast ℚ t))
      = ((A.red P (X.map (intMatrixCast ℚ t))).map (intMatrixCast _ s)).map (intMatrixCast _ t) := by
        rw [SubmoduleModel.Sub.map_map2, ← int_matrix_cast_mul4, htSpec, int_matrix_cast_one3, SubmoduleModel.Sub.map_one2]
    _ ≤ (A.red P X).map (intMatrixCast _ t) := SubmoduleModel.Sub.map_mono2 _ h

private theorem red_comap_reindex (A : ArithmeticModel) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.comap2 (selectionMatrix ℚ e)) = (A.red P Z).comap2 (selectionMatrix _ e) := by
  classical
  rw [← SubmoduleModel.Sub.map_eq_comap_of_inverse (selection_matrix_symm_mul_eq_one ℚ e) (reindex_mul_reindex_symm ℚ e),
    ← SubmoduleModel.Sub.map_eq_comap_of_inverse (selection_matrix_symm_mul_eq_one _ e) (reindex_mul_reindex_symm _ e), ← int_matrix_cast_selection_matrix,
    red_map_of_integral_inverse A P (reindex_mul_reindex_symm ℤ e) (selection_matrix_symm_mul_eq_one ℤ e), int_matrix_cast_selection_matrix]

private theorem restrict_scalars_selection_matrix {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : restrictScalarsMatrix b (selectionMatrix S f) =
        selectionMatrix R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [restrictScalarsMatrix, selectionMatrix]
    · simp [restrictScalarsMatrix, selectionMatrix, h', Ne.symm h']
  · simp [restrictScalarsMatrix, selectionMatrix, h]

private theorem residueBasisMatrix_action_apply {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (algClosureZMod π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : act2 W (residueBasisMatrix ω π ι) x i = ∑ j,
        π.upper_companion (ω j) • x (i, j) := by
  classical
  rw [arithmeticAction_apply, Fintype.sum_prod_type]
  simp [residueBasisMatrix, ite_smul]

private theorem sum_repr_mul_residue_basis {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : algClosureZMod π.1) * π.upper_companion (ω a) = π.upper_companion y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem basis_matrix_mul_restrict_scalars {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    residueBasisMatrix ω π κ * intMatrixCast (algClosureZMod π.1) (restrictScalarsMatrix ω t) = t.map π.upper_companion * residueBasisMatrix ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [residueBasisMatrix, restrictScalarsMatrix, intMatrixCast, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← sum_repr_mul_residue_basis ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem expand_integral_matrix_eq_cast {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : restrictScalarsMatrix E.b (toFieldMatrix t) = intMatrixCast ℚ (restrictScalarsMatrix ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [restrictScalarsMatrix, toFieldMatrix, intMatrixCast, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem transpose_selection_action_apply {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    act2 W (Matrix.transpose (selectionMatrix R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [arithmeticAction_apply]
  by_cases h : j' = j
  · subst h; simp [selectionMatrix, Matrix.transpose_apply]
  · simp [selectionMatrix, Matrix.transpose_apply, h]

private theorem red_const_pi (A : ArithmeticModel) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (SubmoduleModel.Sub.stack fun _ : J => U) = SubmoduleModel.Sub.stack fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine SubmoduleModel.Sub.mem_pi2.2 fun j => ?_
    have hU : (SubmoduleModel.Sub.stack fun _ : J => U).map (selectionMatrix ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [arithmeticAction_selection_apply]
      exact SubmoduleModel.Sub.mem_pi2.1 hy j
    have hle : (A.red P (SubmoduleModel.Sub.stack fun _ : J => U)).map (selectionMatrix _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← int_matrix_cast_selection_matrix]
      refine le_trans (A.red_shift_bounds P _ _).1 ((A.red P).monotone ?_)
      rwa [int_matrix_cast_selection_matrix]
    have := hle ⟨x, hx, rfl⟩
    rwa [arithmeticAction_selection_apply] at this
  · intro x hx
    have hx' : x = ∑ j, act2 (A.res P).M.W (Matrix.transpose (selectionMatrix (algClosureZMod P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, transpose_selection_action_apply]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (selectionMatrix ℚ fun i : ι => (i, j))) ≤ SubmoduleModel.Sub.stack fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine SubmoduleModel.Sub.mem_pi2.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [transpose_selection_action_apply] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [transpose_selection_action_apply, h]
    have hle : (A.red P U).map (Matrix.transpose (selectionMatrix _ fun i : ι => (i, j))) ≤
        A.red P (SubmoduleModel.Sub.stack fun _ : J => U) := by
      rw [← castMatrix_selectionMatrix_transpose]
      refine le_trans (A.red_shift_bounds P _ _).1 ((A.red P).monotone ?_)
      rwa [castMatrix_selectionMatrix_transpose]
    exact hle ⟨_, SubmoduleModel.Sub.mem_pi2.1 hx j, rfl⟩

private theorem map_stack_residueBasisMatrix_eq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : SubmoduleModel.{0} (algClosureZMod π.1)} (V : M.Sub Unit) :
    (SubmoduleModel.Sub.stack fun _ : Fin (finrank ℚ 𝔽) => V).map (residueBasisMatrix ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : act2 M.W (residueBasisMatrix ω π Unit) x = ∑ j, π.upper_companion (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [residueBasisMatrix_action_apply]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (SubmoduleModel.Sub.mem_pi2.1 hx j)
  · intro v hWitness
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : algClosureZMod π.1) • v p.1, SubmoduleModel.Sub.mem_pi2.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : algClosureZMod π.1) hWitness
    · funext i
      rw [residueBasisMatrix_action_apply]
      calc ∑ j, π.upper_companion (ω j) • ((ω.repr 1 j : ℤ) : algClosureZMod π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : algClosureZMod π.1) * π.upper_companion (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [sum_repr_mul_residue_basis, map_one, one_smul]

private theorem pair_reduction_block_sum {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.reduce2 π (S.blockSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.reduce2 π S).blockSum (E.reduce2 π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.blockSum S') = ((E.st.e ι S).blockSum (E.st.e κ S')).comap2 (selectionMatrix ℚ e) := by
    rw [SubmoduleModel.Sub.prod_eq_inf_comap, map_inf, E.st.comap, E.st.comap, restrict_scalars_selection_matrix, restrict_scalars_selection_matrix]
    ext x
    simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_prod2]
    rfl
  simp only [EquivariantScalarExtension.reduce2]
  rw [hY, red_comap_reindex, A.pair_reduction_block_sum]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := SubmoduleModel.Sub.mem_prod2.1 (SubmoduleModel.Sub.mem_comap_reindex.1 hx)
    refine SubmoduleModel.Sub.mem_prod2.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [residueBasisMatrix_action_apply, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', hWitness, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact SubmoduleModel.Sub.mem_comap_reindex.2 (SubmoduleModel.Sub.mem_prod2.2 ⟨hu, hWitness⟩)
    · funext s
      rcases s with i | k
      · calc _ = act2 _ (residueBasisMatrix ω π ι) u i := by rw [residueBasisMatrix_action_apply, residueBasisMatrix_action_apply]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = act2 _ (residueBasisMatrix ω π κ) u' k := by rw [residueBasisMatrix_action_apply, residueBasisMatrix_action_apply]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end ScalarExtensionReduction

open ScalarExtensionReduction in
theorem scalar_extension_reduction_compatible : ScalarExtensionReductionCompatibility := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => pair_reduction_block_sum E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [EquivariantScalarExtension.reduce2]
    rw [E.act, A.map_renaming_eq_action, ← ((A.res π.1).act.hom g).mapComm]
  · simp only [EquivariantScalarExtension.reduce2]
    rw [E.st.map, expand_integral_matrix_eq_cast]
    calc ((A.red π.1 (E.st.e ι S)).map (residueBasisMatrix ω π ι)).map (t.map π.upper_companion)
        = ((A.red π.1 (E.st.e ι S)).map (intMatrixCast _ (restrictScalarsMatrix ω t))).map (residueBasisMatrix ω π κ) := by
          rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, basis_matrix_mul_restrict_scalars]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (intMatrixCast ℚ (restrictScalarsMatrix ω t)))).map (residueBasisMatrix ω π κ) :=
          SubmoduleModel.Sub.map_mono2 _ (A.red_shift_bounds π.1 _ _).1
  · simp only [EquivariantScalarExtension.reduce2]
    rw [E.st_ext, red_const_pi, map_stack_residueBasisMatrix_eq]

end ArithmeticCore.NumberFields
