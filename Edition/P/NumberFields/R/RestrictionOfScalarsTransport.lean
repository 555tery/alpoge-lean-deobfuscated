/- Reading edition
Relates block left-multiplication matrices over a basis to submodule systems after
restriction of scalars, transporting saturation, growth, block sums, comaps, actions and
local defects across the identification.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem restrict_scalars_int_matrix_cast {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    restrictScalarsMatrix b (intMatrixCast S t) = intMatrixCast R (matrixTensorIdentity n t) := by
  ext k i
  simp only [restrictScalarsMatrix, matrixTensorIdentity, intMatrixCast, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem blockLeftMul_mul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : restrictScalarsMatrix b (t * s) = restrictScalarsMatrix b t * restrictScalarsMatrix b s := by
  ext k i
  simp only [restrictScalarsMatrix, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem blockLeftMul_add {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    restrictScalarsMatrix b (t + t') = restrictScalarsMatrix b t + restrictScalarsMatrix b t' := by
  ext k i
  simp [restrictScalarsMatrix]

omit [Fintype n] in
theorem matrix_tensor_identity_selection (f : κ → ι) : matrixTensorIdentity n (selectionMatrix ℤ f) = selectionMatrix ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixTensorIdentity, selectionMatrix, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem blockDiag_scalar_one [DecidableEq ι] (q : ℤ) : matrixTensorIdentity n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixTensorIdentity, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem basis_repr_eq_integral_repr {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem restrict_scalars_matrix_to_field {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    restrictScalarsMatrix b (toFieldMatrix t) = intMatrixCast ℚ (restrictScalarsMatrix ω t) := by
  ext k i
  simp only [restrictScalarsMatrix, toFieldMatrix, intMatrixCast, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← basis_repr_eq_integral_repr b_eq]
  rfl

end ArithmeticCore.NumberFields

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

section MatrixAux3
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem blockLeftMul_selectionMatrix {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    restrictScalarsMatrix b (selectionMatrix 𝔽 f) = selectionMatrix ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [restrictScalarsMatrix, selectionMatrix, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end MatrixAux3

namespace TensorIdentityEquivalence
variable {T T' : Closed2} {n : Type} [Fintype n] [DecidableEq n] (h : TensorIdentityEquivalence T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]

theorem isIntegralSaturated_transport_iff (S : T'.Sub ι) : T'.isIntegralSaturated S ↔ T.isIntegralSaturated (h.e ι S) := by
  unfold Closed2.isIntegralSaturated
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.scale2, ← h.scale2, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem growthRate_transport (S : T'.Sub ι) : T.growthRate (h.e ι S) = Fintype.card n * T'.growthRate S := by
  unfold Closed2.growthRate
  rw [← h.o ι, ← h.scale2, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem place_tree_compatible {ℓ : ℕ} (hT : T.isPadicScaling ℓ) : T'.isPadicScaling ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, blockDiag_scalar_one, h.scale2]
  exact hT _ ((h.mem S).1 hS) q hq

theorem embed_block_sum (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.blockSum S') = (h.e ι S).comap2 (selectionMatrix ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').comap2 (selectionMatrix ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, (h.e _).map_inf, h.comap, h.comap, matrix_tensor_identity_selection, matrix_tensor_identity_selection]

theorem transport_unit_object : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [SubmoduleModel.Sub.pow_unit] using h.o Unit

end TensorIdentityEquivalence

namespace RestrictionOfScalars
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FiniteRankModel.{0} ℚ}
  {N : FiniteRankModel.{0} 𝔽} (st : RestrictionOfScalars b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem embed_block_sum (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.blockSum S') = (st.e ι S).comap2 (selectionMatrix ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').comap2 (selectionMatrix ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, map_inf, st.comap, st.comap, blockLeftMul_selectionMatrix, blockLeftMul_selectionMatrix]

theorem transport_map_intMatrix (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (intMatrixCast 𝔽 t)) = (st.e ι S).map (intMatrixCast ℚ (matrixTensorIdentity n t)) := by
  rw [st.map, restrict_scalars_int_matrix_cast]

theorem transport_comap_intMatrix (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap2 (intMatrixCast 𝔽 t)) = (st.e κ S).comap2 (intMatrixCast ℚ (matrixTensorIdentity n t)) := by
  rw [st.comap, restrict_scalars_int_matrix_cast]

end RestrictionOfScalars

theorem map_nonzero_scalar_eq {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [SubmoduleModel.Sub.val_map, arithmeticAction_smul, arithmeticAction_one, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end ArithmeticCore.NumberFields

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : TensorIdentityEquivalence (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def EquivariantScalarExtension.restrictScalarsSub (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.placeImage ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.placeImage ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace EquivariantScalarExtension

@[simp] theorem transport_restrictScalarsSub (S : E.B.M.Sub ι) : h.e ι (E.restrictScalarsSub ℓ h ι S) = A.placeImage ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem restrictScalarsSub_saturated_growth (S : E.B.M.Sub ι) : T'.isIntegralSaturated (E.restrictScalarsSub ℓ h ι S) ∧ T'.growthRate (E.restrictScalarsSub ℓ h ι S) =
    FiniteRankModel.size2 S := by
  refine ⟨(h.isIntegralSaturated_transport_iff _).2 (by rw [transport_restrictScalarsSub]; exact (A.pure2 ℓ _).1), ?_⟩
  have key := h.growthRate_transport (E.restrictScalarsSub ℓ h ι S)
  rw [transport_restrictScalarsSub, (A.pure2 ℓ _).2, E.st.size2] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem restrictScalarsSub_blockSum (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.restrictScalarsSub ℓ h (ι ⊕ κ) (S.blockSum S') = (E.restrictScalarsSub ℓ h ι S).blockSum (E.restrictScalarsSub ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.embed_block_sum, transport_restrictScalarsSub, transport_restrictScalarsSub, transport_restrictScalarsSub, E.st.embed_block_sum, ← top_inf_eq ((E.st.e ι S).comap2 _),
    ← SubmodulePresentations.castMatrix_selectionMatrix (R := ℚ), ← SubmodulePresentations.castMatrix_selectionMatrix (R := ℚ), A.frobeniusLift_comap, A.frobeniusLift_comap,
    show A.placeImage ℓ ⊤ = _ from (A.placeEmbedding ℓ).lift_top2 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  have h1 := (SubmoduleModel.Sub.mem_comap_reindex.1 hx.1)
  have h2 := (SubmoduleModel.Sub.mem_comap_reindex.1 hx.2)
  rw [SubmoduleModel.Sub.mem_step_iff_fixed]
  rintro ⟨j | j, m⟩
  · exact SubmoduleModel.Sub.mem_step_iff_fixed.1 ((A.pure2 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact SubmoduleModel.Sub.mem_step_iff_fixed.1 ((A.pure2 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem restrictScalarsSub_inf_comap (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.restrictScalarsSub ℓ h ι (S ⊓ S'.comap2 (intMatrixCast 𝔽 t)) =
        E.restrictScalarsSub ℓ h ι S ⊓ (E.restrictScalarsSub ℓ h κ S').comap2 t := by
  apply (h.e ι).injective
  rw [transport_restrictScalarsSub, map_inf, E.st.transport_comap_intMatrix, A.frobeniusLift_comap, map_inf, h.comap, transport_restrictScalarsSub, transport_restrictScalarsSub]

theorem restrictScalarsSub_action_compat (a : T'.GroupAction2 (finiteRenamingGroup CoordSlot))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.localAction ℓ).app g (h.e ι S))
    (g : finiteRenamingGroup CoordSlot) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.restrictScalarsSub ℓ h ι S) =
        E.restrictScalarsSub ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, transport_restrictScalarsSub, transport_restrictScalarsSub, A.actionCompat, E.act]

theorem rel_restrictScalarsSub_eq_defect (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.restrictScalarsSub ℓ h κ (S.map (intMatrixCast 𝔽 t)))
        ((E.restrictScalarsSub ℓ h ι S).map t) =
      A.localMapDefect ℓ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.restrictScalarsSub ℓ h κ (S.map (intMatrixCast 𝔽 t))) ((E.restrictScalarsSub ℓ h ι S).map t)
  rw [Fintype.card_fin, transport_restrictScalarsSub, h.map, transport_restrictScalarsSub, E.st.transport_map_intMatrix] at key
  exact key

end EquivariantScalarExtension
end ArithmeticCore.NumberFields

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace TensorIdentityEquivalence
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : Closed2} (h : TensorIdentityEquivalence T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def integralMatrixOp (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (restrictScalarsMatrix ω t))

theorem integralMatrixOp_intCast (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.integralMatrixOp ω (intMatrixCast (𝓞 𝔽) t) X =
    X.map t := by
  have hc : intMatrixCast ℤ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) = matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [integralMatrixOp, restrict_scalars_int_matrix_cast, hc, ← h.map, OrderIso.symm_apply_apply]

theorem integralMatrixOp_mul (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.integralMatrixOp ω (t * s) X = h.integralMatrixOp ω t (h.integralMatrixOp ω s X) := by
  rw [integralMatrixOp, integralMatrixOp, integralMatrixOp, OrderIso.apply_symm_apply, SubmoduleModel.Sub.map_map2, blockLeftMul_mul]

theorem integralMatrixOp_sup (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.integralMatrixOp ω t (X ⊔ X') = h.integralMatrixOp ω t X ⊔ h.integralMatrixOp ω t X' := by
  rw [integralMatrixOp, integralMatrixOp, integralMatrixOp, (h.e ι).map_sup, SubmoduleModel.Sub.map_sup2, (h.e κ).symm.map_sup]

theorem integralMatrixOp_add_le (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.integralMatrixOp ω (t + t') X ≤ h.integralMatrixOp ω t X ⊔ h.integralMatrixOp ω t' X := by
  rw [integralMatrixOp, integralMatrixOp, integralMatrixOp, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, blockLeftMul_add]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [arithmeticAction_add_apply]
  exact add_mem (SubmoduleModel.Sub.le_iff_pointwise.1 le_sup_left (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩))
    (SubmoduleModel.Sub.le_iff_pointwise.1 le_sup_right (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩))

end TensorIdentityEquivalence

namespace EquivariantScalarExtension
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : TensorIdentityEquivalence (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integralMatrixOp_restrict_le (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.integralMatrixOp ω t (E.restrictScalarsSub ℓ h ι S) ≤ E.restrictScalarsSub ℓ h κ (S.map (toFieldMatrix t)) := by
  change (h.e κ).symm ((h.e ι (E.restrictScalarsSub ℓ h ι S)).map (restrictScalarsMatrix ω t)) ≤
    (h.e κ).symm (A.placeImage ℓ (E.st.e κ (S.map (toFieldMatrix t))))
  rw [transport_restrictScalarsSub, (h.e κ).symm.le_iff_le, E.st.map, restrict_scalars_matrix_to_field E.b_eq]
  exact A.map_frobenius_lift2 ℓ _ _

end EquivariantScalarExtension
end ArithmeticCore.NumberFields

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace EquivariantScalarExtension
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed2}
  (h : TensorIdentityEquivalence (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem map_nonzero_scalar_unit (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (intMatrixCast ℚ (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : toFieldMatrix (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [toFieldMatrix]
  rw [← restrict_scalars_matrix_to_field E.b_eq, ← E.st.map, ht, map_nonzero_scalar_eq hc']

private theorem frobenius_map_scalar_le (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.placeImage ℓ (E.st.e Unit S)).map (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.placeImage ℓ (E.st.e Unit S) := by
  have key := A.map_frobenius_lift2 ℓ (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [map_nonzero_scalar_unit E c hc S] at key

private theorem frobenius_inf_scalar_image (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.placeImage ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => a)) =
      (A.placeImage ℓ (E.st.e Unit S)).map (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set evalObject := A.placeImage ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.pure2 ℓ (E.st.e Unit S)).1
  have hC : evalObject ∈ T.C _ := hpure.1
  have hOMem : O ∈ T.C _ := Closed2.base_pow_mem_closed
  refine le_antisymm ?_ (le_inf (frobenius_map_scalar_le E ℓ a ha S) (SubmoduleModel.Sub.map_mono2 _ hpure.2.1))
  set Y := evalObject ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.mapMem R O hOMem)
  set Z := O ⊓ Y.comap2 R
  have hZMem : Z ∈ T.C _ := T.inf_comap R O hOMem Y hY
  have hMapZEqY : Z.map R = Y := by
    rw [SubmoduleModel.Sub.map_inf_comap]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have hAPrimeNeZero : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => a')
  have hRPrimeMulR : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        intMatrixCast (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, intMatrixCast,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show restrictScalarsMatrix ω _ * restrictScalarsMatrix ω _ = _
    rw [← blockLeftMul_mul, e1, restrict_scalars_int_matrix_cast, blockDiag_scalar_one]
    exact Matrix.ext fun i j => by simp only [intMatrixCast, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.scale2 (padicValInt ℓ q) Z := A.place_tree_compatible ℓ Z hZMem q hq
  have h2 : evalObject ⊓ O.map (q • 1) = T.scale2 (padicValInt ℓ q) evalObject := by
    rw [A.place_tree_compatible ℓ O hOMem q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ evalObject ⊓ O.map (q • 1) := by
    rw [← hRPrimeMulR, ← SubmoduleModel.Sub.map_map2, ← SubmoduleModel.Sub.map_map2, hMapZEqY]
    exact le_inf ((SubmoduleModel.Sub.map_mono2 _ inf_le_left).trans (frobenius_map_scalar_le E ℓ a' hAPrimeNeZero S))
      (SubmoduleModel.Sub.map_mono2 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← hMapZEqY]
  exact SubmoduleModel.Sub.map_mono2 _ ((Closed2.shift_le_shift_iff _ hZMem hC).1 h3)

theorem rel_scalar_eq_norm_valuation (hs : E.ScalarLocalDefectFormula fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.restrictScalarsSub ℓ h Unit S) (h.integralMatrixOp ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FiniteRankModel.size2 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [ArithmeticModel.localMapDefect] at hidx
  rw [map_nonzero_scalar_unit E a ha S] at hidx
  have hrel := h.rel (E.restrictScalarsSub ℓ h Unit S) (h.integralMatrixOp ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have hEvalUnitEq : h.e Unit (h.integralMatrixOp ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [TensorIdentityEquivalence.integralMatrixOp, OrderIso.apply_symm_apply, h.transport_unit_object]
  rw [E.transport_restrictScalarsSub, hEvalUnitEq, ← (A.pl ℓ).T.rel_refl,
    frobenius_inf_scalar_image E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FiniteRankModel.size2 S =
      padicValInt ℓ (Algebra.norm ℤ a) * FiniteRankModel.size2 S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel

end EquivariantScalarExtension
end ArithmeticCore.NumberFields

end

end
