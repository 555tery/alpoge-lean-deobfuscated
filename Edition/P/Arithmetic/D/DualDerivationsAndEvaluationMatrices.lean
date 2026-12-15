/- Reading edition
Shows that derivations vanish on algebraic elements and constructs dual derivations by
inverting the evaluation matrix of a derivation basis on a transcendence basis.
-/

import P.Arithmetic.V.ValuativePluricanonicalBirationality

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open IntermediateField Module

section ZeroCoordinateReplacement

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def derivationOverIntermediateField3 (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0) :
    Derivation L K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    change δ ((c : K) * x) = (c : K) * δ x
    rw [δ.leibniz, h _ c.2]
    simp
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem derivation_over_intermediate_field_apply (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0)
    (a : K) : derivationOverIntermediateField3 L δ h a = δ a := rfl

theorem derivation_eq_zero_of_is_algebraic5 [CharZero F] (δ : Derivation F K K) {a : K}
    (ha : IsAlgebraic F a) : δ a = 0 := by
  have hs : (minpoly F a).Separable := (minpoly.irreducible ha.isIntegral).separable
  have h0 := δ.map_aeval (minpoly F a) a
  rw [minpoly.aeval, δ.map_zero] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval F a))

def derivationConstants2 (δ : Derivation F K K) : IntermediateField F K where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz, ha, hb]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := δ.map_zero
  algebraMap_mem' c := δ.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz_inv, ha]

theorem derivation_eq_zero_of_transcendence_basis2 [CharZero F] {ι : Type} {z : ι → K}
    (hz : IsTranscendenceBasis F z) (δ : Derivation F K K) (h : ∀ i, δ (z i) = 0) : δ = 0 := by
  have hL : ∀ a ∈ adjoin F (Set.range z), δ a = 0 := fun a ha =>
    (adjoin_le_iff (T := derivationConstants2 δ)).2 (by rintro _ ⟨i, rfl⟩; exact h i) ha
  have := hz.isAlgebraic_field
  ext a
  simpa using derivation_eq_zero_of_is_algebraic5 (derivationOverIntermediateField3 _ δ hL) (Algebra.IsAlgebraic.isAlgebraic a)

end ZeroCoordinateReplacement

section Dual

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def derivationMatrix (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun l j => b l (z j)

theorem derivation_matrix_det_ne_zero (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : (derivationMatrix b z).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hWitness⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hc
  have hδ : (∑ l, c l • b l) = 0 := by
    apply derivation_eq_zero_of_transcendence_basis2 hz
    intro j
    have := congrFun hWitness j
    simpa [derivationMatrix, Matrix.vecMul, dotProduct] using this
  exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent c hδ l

def normalizedDerivations (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Fin n → Derivation ℚ K K :=
  fun i => ∑ l, (derivationMatrix b z)⁻¹ i l • b l

theorem derivation_matrix_dual (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    derivationMatrix (normalizedDerivations b z) u = (derivationMatrix b z)⁻¹ * derivationMatrix b u := by
  ext i j
  simp [derivationMatrix, normalizedDerivations, Matrix.mul_apply]

theorem derivation_matrix_dual_eq_one (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : derivationMatrix (normalizedDerivations b z) z = 1 := by
  rw [derivation_matrix_dual]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (derivation_matrix_det_ne_zero b hz))

theorem det_derivation_matrix_dual (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    (derivationMatrix (normalizedDerivations b z) u).det = ((derivationMatrix b z).det)⁻¹ * (derivationMatrix b u).det := by
  rw [derivation_matrix_dual, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end Dual

end ArithmeticCore.ProjectiveHeights2
