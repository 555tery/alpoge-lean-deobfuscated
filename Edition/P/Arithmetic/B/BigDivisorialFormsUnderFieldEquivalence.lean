/- Reading edition
Transfers three regular forms with algebraically independent ratios across a field
equivalence to establish the big divisorial condition in the corresponding coordinates.
-/

module
public import P.Arithmetic.C.ConeFunctionFieldTransport

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2.ConeFunctionField
open MvPolynomial ArithmeticCore.V.SchemeSetting2

theorem big_divisorial_of_regular_forms {L K : Type} [Field L] {_ : Algebra ℚ L} [Field K] [CharZero K] (P : TwoVariableDifferentialCoordinates K)
    (e : L ≃+* K) (t : Fin 2 → L) (het : ∀ l, e (t l) = ![P.x, P.y] l) (m : ℕ) (φ : Fin 3 → K)
    (hind : AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0])
    (hreg : ∀ i (O : ValuationSubring K), IsNontrivialWithTranscendentalResidue O → P.RegularAt2 O m (φ i)) :
    BigDivisorial2 ℚ m t fun i => e.symm (φ i) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have ht : t = ![t 0, t 1] := funext fun l => by fin_cases l <;> rfl
  have hTransBasis8 : IsTranscendenceBasis ℚ t := by
    have := map_transcendence_basis_ring_equiv e.symm (plane_coords_transcendence_basis P)
    convert this using 1
    funext l
    simp [← het l]
  have hAlgAdjoin2 : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![t 0, t 1])) z := fun z => by
    rw [← ht]
    exact hTransBasis8.isAlgebraic_field.isAlgebraic z
  let D₁ := pullbackDerivation e P.D₁
  let D₂ := pullbackDerivation e P.D₂
  have hd : D₁ (t 0) = 1 ∧ D₁ (t 1) = 0 ∧ D₂ (t 0) = 0 ∧ D₂ (t 1) = 1 := by
    simp only [D₁, D₂, pullback_derivation_apply, het, Matrix.cons_val_zero, Matrix.cons_val_one, P.dual.1, P.dual.2.1,
      P.dual.2.2.1, P.dual.2.2.2, map_one, map_zero, and_self]
  set f : Fin 3 → L := fun i => e.symm (φ i) with hf
  have hPhiNonneg : φ 0 ≠ 0 := fun h => by
    have := hind.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp [h] at this
  have hfNeZero2 : f 0 ≠ 0 := by simpa [f] using hPhiNonneg
  have hW : wedgeD2 ℚ 2 t = wedgeD2 ℚ 2 ![t 0, t 1] := congrArg _ ht
  refine ⟨⟨?_, fun i => f i.succ / f 0, ?_, fun i => ?_⟩, fun i O hO => ?_⟩
  · beta_reduce
    rw [hW]
    exact smul_tensor_power_wedge_ne_zero (t 0) (t 1) D₁ D₂ hd m (f 0) hfNeZero2
  · refine algebraic_independent_of_equiv_comp e ?_
    convert hind using 1
    funext i
    fin_cases i <;> simp [f, map_div₀]
  · beta_reduce
    rw [smul_smul, div_mul_cancel₀ _ hfNeZero2]
  · obtain ⟨-, hNonzero, z, -, hz⟩ := hO
    have hDivEq2 : IsNontrivialWithTranscendentalResidue (O.comap (e.symm : K →+* L)) := by
      refine ⟨fun hWeightSpan => hNonzero (ValuationSubring.ext O ⊤ fun l => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩),
        e (z 0), fun p hp => ?_⟩
      · have : e l ∈ O.comap (e.symm : K →+* L) := hWeightSpan ▸ ValuationSubring.mem_top _
        simpa using ValuationSubring.mem_comap.1 this
      · rw [comap_valuation_eq_one_iff]
        have hP : p.toMvPolynomial (0 : Fin (2 - 1)) ≠ 0 := fun h =>
          hp (Polynomial.toMvPolynomial_injective _ (h.trans (map_zero _).symm))
        convert hz _ hP using 2
        rw [ring_hom_map_aeval_rat, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Polynomial.toMvPolynomial,
          ← Polynomial.aeval_algHom_apply, aeval_X]
    obtain ⟨u, hu, v, hWitness, c, hc, hφc⟩ := hreg i _ hDivEq2
    rw [ValuationSubring.mem_comap] at hu hWitness hc
    refine ⟨1, fun _ => e.symm c, fun _ _ => ![e.symm u, e.symm v], fun _ => hc, fun _ _ j => ?_, ?_⟩
    · fin_cases j
      exacts [hu, hWitness]
    · rw [Fin.sum_univ_one]
      beta_reduce
      rw [wedge_pair_eq_jacobian_smul (t 0) (t 1) D₁ D₂ hd hAlgAdjoin2 (e.symm u) (e.symm v), tprod_const_smul, hW, smul_smul]
      congr 1
      simp only [f, hφc, map_mul, map_pow, TwoVariableDifferentialCoordinates.jacobian4, map_sub, D₁, D₂, pullback_derivation_apply, RingEquiv.apply_symm_apply]

end ArithmeticCore.Deduction2.RationalValues2.ConeFunctionField
