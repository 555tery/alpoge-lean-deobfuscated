/- Reading edition
Shows the scalar extension embedding is injective and preserves lattice operations,
dimension and distance, and that generated subobjects transfer both ways with generated
ones dense after extension.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2
import P.Auxiliary.M.MatrixRestrictionOfScalars

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

private def basisBlockMatrix {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem expand_rational_matrix_eq_blockDiag {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    restrictScalarsMatrix b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  ScalarExtension.restrict_matrix_algebra_map b t

private theorem comap_blockDiagonal_stack {M : FiniteRankModel.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SubmoduleModel.Sub.stack fun _ : J => B).comap2 (Matrix.blockDiagonal fun _ : J => t) = SubmoduleModel.Sub.stack fun _ : J => B.comap2 t :=
  SubmoduleModel.Sub.ext fun x => by simp only [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_pi2, ScalarExtension.arithmeticAction_blockDiagonal]

namespace EquivariantScalarExtension
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω)

private theorem card_fin_finrank_pos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem embed_le_embed_iff {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FiniteRankModel.size2 (S ⊓ T) = FiniteRankModel.size2 S := by
    have h3 := congrArg FiniteRankModel.size2 h1
    rw [E.st.size2, E.st.size2] at h3
    exact mul_left_cancel₀ card_fin_finrank_pos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FiniteRankModel.dim_strictMono hlt).ne h2)

private theorem embed_injective2 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.embed_le_embed_iff.1 h.le) (E.embed_le_embed_iff.1 h.ge)

private theorem ext_bot {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.embed_injective2 (by rw [map_bot (E.st.e ι), E.st_ext]; exact SubmoduleModel.Sub.pi_bot)

private theorem ext_inf {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.embed_injective2 (by rw [map_inf (E.st.e ι), E.st_ext, E.st_ext, E.st_ext]; exact SubmoduleModel.Sub.pi_inf (fun _ => U) fun _ => V)

private theorem ext_sup {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.embed_injective2 (by rw [map_sup (E.st.e ι), E.st_ext, E.st_ext, E.st_ext]; exact SubmoduleModel.Sub.pi_sup (fun _ => U) fun _ => V)

private theorem ext_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.embed_injective2 (by rw [E.st.map, E.st_ext, E.st_ext, expand_rational_matrix_eq_blockDiag, ScalarExtension.map_stack_block_diagonal])

private theorem ext_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap2 t) = (E.ext κ U).comap2 (t.map (algebraMap ℚ 𝔽)) :=
  E.embed_injective2 (by rw [E.st.comap, E.st_ext, E.st_ext, expand_rational_matrix_eq_blockDiag, comap_blockDiagonal_stack])

private theorem dim_ext {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FiniteRankModel.size2 (E.ext ι U) = FiniteRankModel.size2 U := by
  have h := E.st.size2 (E.ext ι U)
  rw [E.st_ext, FiniteRankModel.dim_prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ card_fin_finrank_pos.ne' h).symm

private theorem dist_ext {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : ValuedLattice.dist2 (E.ext ι U) (E.ext ι V) = ValuedLattice.dist2 U V := by
  rw [ValuedLattice.dist2, ValuedLattice.dist2, ← E.ext_sup, ← E.ext_inf, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim,
    FiniteRankModel.val_eq_dim, E.dim_ext, E.dim_ext]

private theorem map_smul_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact S.1.smul_mem c hx

private theorem sum_repr_one_mul_repr_mul_basis {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem map_injMatrix_ext_embed {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (basisBlockMatrix E.b ι) = S := by
  refine E.embed_injective2 ?_
  rw [E.st.map, E.st_ext]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    have key : AuxiliaryTheory.act2 A.M.W (restrictScalarsMatrix E.b (basisBlockMatrix E.b ι)) v =
        ∑ m, AuxiliaryTheory.act2 A.M.W (restrictScalarsMatrix E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [arithmeticAction_apply, Finset.sum_apply, restrictScalarsMatrix, basisBlockMatrix, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (restrictScalarsMatrix E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.map_smul_one_le _ S)
    exact hle ⟨_, SubmoduleModel.Sub.mem_pi2.1 hv m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, SubmoduleModel.Sub.mem_pi2.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [arithmeticAction_apply, restrictScalarsMatrix, basisBlockMatrix, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), sum_repr_one_mul_repr_mul_basis, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem generated_embed {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : SubmoduleModel.Generated E.B.basicSubs ι S) :
    SubmoduleModel.Generated A.basicSubs (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.st_ext]
    exact SubmoduleModel.Generated.stack fun _ => SubmoduleModel.Generated.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact SubmoduleModel.Generated.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem generated_ext {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : SubmoduleModel.Generated A.basicSubs ι U) :
    SubmoduleModel.Generated E.B.basicSubs ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact SubmoduleModel.Generated.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.ext_bot]; exact SubmoduleModel.Generated.bot _
  | inf _ _ a b => rw [E.ext_inf]; exact a.inf b
  | sup _ _ a b => rw [E.ext_sup]; exact a.sup b
  | map t _ a => rw [E.ext_map]; exact a.map _
  | comap t _ a => rw [E.ext_comap]; exact a.comap _

private theorem exists_generated_dist_lt {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', SubmoduleModel.Generated E.B.basicSubs ι S' ∧ ValuedLattice.dist2 S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (basisBlockMatrix E.b ι), (E.generated_ext hY).map _, ?_⟩
  calc ValuedLattice.dist2 S ((E.ext _ Y).map (basisBlockMatrix E.b ι))
      = ValuedLattice.dist2 ((E.ext _ (E.st.e ι S)).map (basisBlockMatrix E.b ι)) ((E.ext _ Y).map (basisBlockMatrix E.b ι)) := by
        rw [E.map_injMatrix_ext_embed]
    _ ≤ ValuedLattice.dist2 (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FiniteRankModel.dist_map_le2 _ _ _
    _ = ValuedLattice.dist2 (E.st.e ι S) Y := E.dist_ext _ _
    _ < ε := hd

end EquivariantScalarExtension

theorem generated_extension_and_density : GeneratedExtensionAndDensity := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.generated_embed h, fun _ _ _ h => E.generated_ext h, fun _ _ S ε hε => E.exists_generated_dist_lt S ε hε⟩

end ArithmeticCore.NumberFields
