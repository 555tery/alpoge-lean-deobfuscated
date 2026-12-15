/- Reading edition
Uses stability of lifted submodules under integral multiplication and the scalar defect
formula to compute a local relative dimension from the norm valuation.
-/

import P.NumberFields.I.IntegralMatrixTransportOnPowersPart2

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
  have ht : toFieldMatrix (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [toFieldMatrix]
  rw [← restrict_scalars_matrix_to_field E.b_eq, ← E.st.map, ht, map_nonzero_scalar_eq hc']

private theorem frobenius_map_scalar_le (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.placeImage ℓ (E.st.e Unit S)).map (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => c)) ≤ A.placeImage ℓ (E.st.e Unit S) := by
  have key := A.map_frobenius_lift2 ℓ (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [map_nonzero_scalar_unit E c hc S] at key

private theorem frobenius_inf_scalar_image (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.placeImage ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => a)) =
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
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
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

theorem rel_scalar_eq_norm_valuation (hs : E.ScalarLocalDefectFormula fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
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
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (restrictScalarsMatrix ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [TensorIdentityEquivalence.integralMatrixOp, OrderIso.apply_symm_apply, h.transport_unit_object]
  rw [E.transport_restrictScalarsSub, hEvalUnitEq, ← (A.pl ℓ).T.rel_refl,
    frobenius_inf_scalar_image E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FiniteRankModel.size2 S =
      padicValInt ℓ (Algebra.norm ℤ a) * FiniteRankModel.size2 S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel

end EquivariantScalarExtension
end ArithmeticCore.NumberFields
