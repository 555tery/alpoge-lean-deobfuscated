/- Reading edition
Establishes dimension preservation for scalar extension on singleton-indexed subobjects
and constructs an arithmetic model with scalar restriction data under the stated
compatibility hypotheses.
-/

import P.NumberFields.A.ArithmeticModelStatementsPart2
import P.NumberFields.L.LocalScalarRelativeDimensionFormulaPart2

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

private theorem dim_ext_unit_eq {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) (U : A.M.Sub Unit) :
    FiniteRankModel.size2 (E.ext Unit U) = FiniteRankModel.size2 U := by
  have key := E.st.size2 (E.ext Unit U)
  rw [E.st_ext, FiniteRankModel.dim_prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem arithmetic_model_of_scalar_extension : ScalarExtensionExistenceReduction := by
  intro power act A 𝔽 _ _ ω E hFieldProperties scalar pairAction pairMap hPairMapLe
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, TensorIdentityEquivalence (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.localAction ℓ)
  have hExtInvariant : ∀ U, FiniteRankModel.size2 (E.ext Unit U) = FiniteRankModel.size2 U := dim_ext_unit_eq E
  refine ⟨{ toEquivariantModel := E.B
            pl := fun ℓ => IndexSet.mkUniv (T' ℓ) E.B.mass (E.restrictScalarsSub ℓ (h ℓ) Unit)
              (fun S => (E.restrictScalarsSub_saturated_growth ℓ (h ℓ) S).1) (fun S => (E.restrictScalarsSub_saturated_growth ℓ (h ℓ) S).2.trans (FiniteRankModel.val_eq_dim S).symm)
            shiftEq := fun _ => rfl
            shiftOverlap := fun ℓ => (h ℓ).place_tree_compatible (A.place_tree_compatible ℓ)
            placeImage := fun ℓ ι _ => E.restrictScalarsSub ℓ (h ℓ) ι
            embeddingEq := fun _ _ => rfl
            pure2 := fun ℓ _ _ S => E.restrictScalarsSub_saturated_growth ℓ (h ℓ) S
            blockSum3 := fun ℓ _ _ _ _ S S' => E.restrictScalarsSub_blockSum ℓ (h ℓ) S S'
            frobeniusLift_comap := fun ℓ _ _ _ _ t S S' => E.restrictScalarsSub_inf_comap ℓ (h ℓ) t S S'
            localAction := a
            actionCompat := fun ℓ g ι _ S => E.restrictScalarsSub_action_compat ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).integralMatrixOp ω t X
            op_intMatrix := fun ℓ _ _ _ _ t X => (h ℓ).integralMatrixOp_intCast ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).integralMatrixOp_mul ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).integralMatrixOp_sup ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).integralMatrixOp_add_le ω t t' X
            op_sub := fun ℓ _ _ _ _ t S => E.integralMatrixOp_restrict_le ℓ (h ℓ) t S
            rel_scalar := fun ℓ b S hb => E.rel_scalar_eq_norm_valuation ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.reduce2 π S, fun _ _ hS =>
              SubmoduleModel.Sub.map_mono2 _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            dim_red := fun π ι _ S => pairAction π ι S
            map_renaming_eq_action := fun π g ι _ S => (pairMap π).1 g ι S
            red_add := fun π ι κ _ _ S S' => (pairMap π).2.1 ι κ S S'
            red_sub2 := fun π ι κ _ _ t S => (pairMap π).2.2.1 ι κ t S
            red_shift_bounds := fun P s ι κ _ _ t S =>
              (hPairMapLe P s ι κ t S).trans_eq (E.rel_restrictScalarsSub_eq_defect P (h P) t S).symm
            ext := E.ext Unit
            hExtInvariant := hExtInvariant
            ext_top := CompleteValuedLattice.eq_top_of_total_le (((hExtInvariant ⊤).trans A.mass).trans E.B.mass.symm).ge
            ext_pred := fun U hU => hFieldProperties.2.1 Unit U hU
            red_ext := fun π U => (pairMap π).2.2.2 U },
    ⟨{ toArithmeticRestrictionOfScalars := ⟨E.b, E.b_eq, E.st, E.act, hFieldProperties.1, E.st_ext Unit,
          fun ℓ _ _ _ _ t S => E.rel_restrictScalarsSub_eq_defect ℓ (h ℓ) t S⟩
       pow := h
       pow_e_sub := fun ℓ _ _ S => E.transport_restrictScalarsSub ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end ArithmeticCore.NumberFields
