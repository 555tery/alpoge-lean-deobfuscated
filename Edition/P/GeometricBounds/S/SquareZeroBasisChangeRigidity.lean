/- Reading edition
Combines coefficient extraction, square-zero ideal containment in the Jacobson radical and
matrix invertibility to establish rigidity for normalized basis changes.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

variable {R : Type} [CommRing R] {g : ℕ}

private theorem square_zero_le_jacobson {I : Ideal R} (hI : I ^ 2 = ⊥) :
    I ≤ Ideal.jacobson ⊥ := by
  intro x hx
  apply Ideal.radical_le_jacobson
  refine ⟨2, ?_⟩
  rw [← hI, pow_two, pow_two]
  exact Ideal.mul_mem_mul hx hx

private theorem coeff_nongap_linear_combination {C : SaturatedFiltration R g} (hC : C.IsStandard) (v : Fin (2 * g) → R)
    (hWitness : ∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → v h = 0) (k : Fin (2 * g)) (hk : k.1 ∉ C.order_nonpos_and_gap_encard_eq) :
    (∑ h, v h • C.f h).coeff (-(k.1 : ℤ)) = v k := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [hC.coeffSingle k hk k hk]
  · intro h _ hNonzero
    by_cases hh : h.1 ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hWitness h hh, zero_mul]
    · have hKH : (k : ℕ) ≠ h := fun e => hNonzero (Fin.ext e.symm)
      simp [hC.coeffSingle h hh k hk, hKH]
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem nongap_coeffs_eq_zero_of_sum_zero {C : SaturatedFiltration R g} (hC : C.IsStandard) (v : Fin (2 * g) → R)
    (hWitness : ∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → v h = 0) (hsum : ∑ h, v h • C.f h = 0) : v = 0 := by
  funext k
  by_cases hk : k.1 ∈ C.order_nonpos_and_gap_encard_eq
  · exact hWitness k hk
  · rw [← coeff_nongap_linear_combination hC v hWitness k hk, hsum]
    rfl

private theorem adjusted_generator_change_eq_sum (C : SaturatedFiltration R g) (b b' : Fin (2 * g) → R) :
    C.subst_computed_inputs b' = C.subst_computed_inputs b + ∑ h, (b' h - b h) • C.f h := by
  simp only [SaturatedFiltration.subst_computed_inputs, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem eq_zero_of_mul_vec_zero_of_unit_det {T : Type} [Fintype T] [DecidableEq T]
    {M : Matrix T T R} (hM : IsUnit M.det) {v : T → R} (hWitness : M.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w => M⁻¹.mulVec w) hWitness
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem square_zero_basis_change_rigidity : MainImplication2 := by
  intro hS hSL hN R _ g C C' C'' S I b b' hg hUpper hC hI hbb' hMatched3 hOtherMove
  obtain ⟨⟨hNonneg6, hMoveAux, hMoveSpec, Φ, hΦ, hImageSpec4⟩, hMovedData, hMovedAux⟩ := hMatched3
  obtain ⟨⟨hbNe, hOtherStandard, hOtherSpec, Ψ, hΨ, hPsiAux14⟩, hOtherData, -⟩ := hOtherMove
  have hRefl2 : IsLeadingScaledAuto 1 (Φ.symm.trans Ψ) := by
    have h1 := (((hS.base2 R).2 1).2 Φ hΦ.1).1
    have h2 := (((hS.base2 R).2 1⁻¹).2 Φ.symm h1).2.1 1 Ψ hΨ.1
    simpa using h2
  have hiso : C'.EquivariantBasisChanges C'' 1 (Φ.symm.trans Ψ) := by
    refine ⟨hRefl2, ?_⟩
    have hcomp : ((Φ.symm.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩).comp
        (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) :=
      AlgHom.ext fun y => by simp
    rw [← hΦ.2, ← hΨ.2, Subalgebra.map_map, hcomp]
  have hRootAux6 := hSL R g C' hg hUpper hMoveAux
  obtain ⟨b'', hMove5, hbPrimeSpec⟩ := hRootAux6.2 C'' (Φ.symm.trans Ψ) hOtherStandard hiso hOtherData.1
  rw [hOtherSpec] at hMove5
  have hermitian_pairing_neg_left : C'.subst_computed_inputs b'' = Φ (C.subst_computed_inputs b') := by
    have h1 : Ψ (Φ.symm (C'.subst_computed_inputs b'')) = Ψ (C.subst_computed_inputs b') := by
      rw [hPsiAux14]
      simpa using hbPrimeSpec
    rw [← Ψ.injective h1, AlgEquiv.apply_symm_apply]
  have hdiff : ∑ h, b'' h • C'.f h = Φ (∑ h, (b' h - b h) • C.f h) := by
    have e1 : C'.subst_computed_inputs b'' = single (-(2 * g : ℕ) : ℤ) 1 + ∑ h, b'' h • C'.f h := by
      rw [SaturatedFiltration.subst_computed_inputs, hMovedData.1]
    rw [e1, adjusted_generator_change_eq_sum C b b', map_add, hImageSpec4] at hermitian_pairing_neg_left
    exact add_left_cancel hermitian_pairing_neg_left
  have hbPrimeZero : ∀ h : Fin (2 * g), h.1 ∈ C'.order_nonpos_and_gap_encard_eq → b'' h = 0 := hMove5.1
  have hbPrimeMem2 : ∀ h, b'' h ∈ I := by
    intro k
    by_cases hk : k.1 ∈ C'.order_nonpos_and_gap_encard_eq
    · rw [hbPrimeZero k hk]
      exact I.zero_mem
    · rw [← coeff_nongap_linear_combination hMoveAux b'' hbPrimeZero k hk, hdiff, map_sum, HahnSeries.coeff_sum]
      refine I.sum_mem fun h _ => ?_
      rw [algEquiv_smul, HahnSeries.coeff_smul, smul_eq_mul]
      refine I.mul_mem_right _ ?_
      rw [← neg_sub]
      exact I.neg_mem (hbb' h)
  obtain ⟨C''', hThirdStandard, -, hLin2⟩ :=
    hN R g C' I b'' hg hUpper hMoveAux hMovedData.1 (square_zero_le_jacobson hI) hbPrimeMem2 hbPrimeZero
  rw [hMoveSpec] at hThirdStandard
  have hThirdEq2 : C''' = C'' := (hRootAux6.1 S b'' C'' hMove5).2.1 C''' hThirdStandard
  subst hThirdEq2
  have hVanish2 : ∀ k : Fin (2 * g), k.1 ∉ C'.order_nonpos_and_gap_encard_eq → ∑ h', b'' h' * C'.partner_orientation_spec C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - k.1))) = 0 := by
    intro k hk
    have hk'' : k.1 ∉ C'''.order_nonpos_and_gap_encard_eq := by rwa [hOtherSpec, ← hMoveSpec]
    have hmem := hLin2 k.1 k.2
    rw [hI] at hmem
    have e1 : C'''.residualTerm k.1 = 0 := hOtherData.2 k.1 k.2 hk''
    have e2 : C'.residualTerm k.1 = 0 := hMovedData.2 k.1 k.2 hk
    rw [e1, e2, sub_self, mul_zero, zero_sub, Ideal.mem_bot, neg_eq_zero] at hmem
    exact hmem
  have hWitness : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C'.order_nonpos_and_gap_encard_eq} => C'.partner_orientation_spec C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - h.1)))).mulVec (fun h => b'' h.1) = 0 := by
    funext k
    rw [Pi.zero_apply, ← hVanish2 k.1 k.2, Matrix.mulVec, dotProduct,
      ← Fintype.sum_subtype_add_sum_subtype (fun h : Fin (2 * g) => h.1 ∉ C'.order_nonpos_and_gap_encard_eq)]
    have hz : ∀ h : {h : Fin (2 * g) // ¬ h.1 ∉ C'.order_nonpos_and_gap_encard_eq}, b'' h.1 = 0 :=
      fun h => hbPrimeZero h.1 (not_not.mp h.2)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.of_apply, mul_comm]
  have hZeroTerm := eq_zero_of_mul_vec_zero_of_unit_det hMovedAux hWitness
  have hZeroEq : b'' = 0 := by
    funext k
    by_cases hk : k.1 ∈ C'.order_nonpos_and_gap_encard_eq
    · exact hbPrimeZero k hk
    · exact congrFun hZeroTerm ⟨k, hk⟩
  have hsum : ∑ h, (b' h - b h) • C.f h = 0 := by
    apply Φ.injective
    rw [← hdiff, map_zero, hZeroEq]
    simp
  have hvb := nongap_coeffs_eq_zero_of_sum_zero hC (fun h => b' h - b h)
    (fun h hh => by simp [hNonneg6 h hh, hbNe h hh]) hsum
  funext k
  exact (sub_eq_zero.mp (congrFun hvb k)).symm

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
