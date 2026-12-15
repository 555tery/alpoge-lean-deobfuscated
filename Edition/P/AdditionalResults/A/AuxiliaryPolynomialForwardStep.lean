/- Reading edition
Uses dual derivations to extract a vanishing coefficient from an auxiliary polynomial and
bounds its degree by δ¹⁴ to establish the forward step.
-/

import Mathlib
import P.AdditionalResults.D.DerivationAndTransportStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.ZeroCoefficientElimination

open MvPolynomial

noncomputable section

section Computations

variable {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
theorem derivation_eval2_chain_rule (φ : R →+* ValuedField) (η : Fin 10 → ValuedField) (δ : Derivation ℚ ValuedField ValuedField)
    (hφ : ∀ r, δ (φ r) = 0) (G : MvPolynomial (Fin 10) R) :
    δ (eval₂ φ η G) = ∑ m, eval₂ φ η (pderiv m G) * δ (η m) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    rw [Finset.sum_congr rfl (fun m _ => by rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, add_mul])]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ m, eval₂ φ η p * eval₂ φ η (pderiv m (X k)) * δ (η m) = eval₂ φ η p * δ (η k) := by
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [pderiv_X_of_ne hb.symm]; simp) (by simp)]
      simp
    rw [h2]
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => by ring)

omit [IsDomain R] [CharZero R] in
theorem pderiv_eq_zero_outside_support (S : Finset (Fin 10)) (G : MvPolynomial (Fin 10) R)
    (hS : ∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) (m : Fin 10) (hm : m ∉ S) : pderiv m G = 0 := by
  ext α
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : G.coeff (α + Finsupp.single m 1) = 0
  · rw [h, zero_mul]
  · have := hS _ h m hm
    simp at this

theorem exists_nonzero_coeff_eval_eq_zero (φ : R →+* ValuedField) (η : Fin 10 → ValuedField) (S : Finset (Fin 10)) (δ : Fin 10 → Derivation ℚ ValuedField ValuedField)
    (hφ : ∀ j ∈ S, ∀ r, δ j (φ r) = 0)
    (hη : ∀ j ∈ S, ∀ m ∈ S, δ j (η m) = if m = j then 1 else 0) :
    ∀ (n : ℕ) (G : MvPolynomial (Fin 10) R), G.totalDegree < n → G ≠ 0 →
      (∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) → eval₂ φ η G = 0 →
        ∃ α, G.coeff α ≠ 0 ∧ φ (G.coeff α) = 0 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ n ih =>
    intro G hdeg hG hS hEventually25
    by_cases hj : ∃ j ∈ S, pderiv j G ≠ 0
    · obtain ⟨j, hJMem, hj0⟩ := hj
      have hsupp : ∀ α, (pderiv j G).coeff α ≠ 0 → G.coeff (α + Finsupp.single j 1) ≠ 0 := by
        intro α h h'
        rw [coeff_pderiv, h', zero_mul] at h
        exact h rfl
      have hPderivDegreeLt : (pderiv j G).totalDegree < n := by
        obtain ⟨α0, hα0⟩ : ∃ α, (pderiv j G).coeff α ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hj0 (MvPolynomial.ext _ _ (fun α => by rw [hc α, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]))
        have key : ∀ α, (pderiv j G).coeff α ≠ 0 → (α.sum fun _ e => e) < n := by
          intro α hα
          have h1 := le_totalDegree (mem_support_iff.mpr (hsupp α hα))
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
          omega
        have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (key α0 hα0)
        unfold totalDegree
        rw [Finset.sup_lt_iff (by simpa using hn)]
        intro α hα
        exact key α (mem_support_iff.mp hα)
      have hS' : ∀ α, (pderiv j G).coeff α ≠ 0 → ∀ m ∉ S, α m = 0 := by
        intro α hα m hm
        have := hS _ (hsupp α hα) m hm
        simp only [Finsupp.add_apply] at this
        omega
      have hEvalPderivZero : eval₂ φ η (pderiv j G) = 0 := by
        have h1 := derivation_eval2_chain_rule φ η (δ j) (hφ j hJMem) G
        rw [hEventually25, Derivation.map_zero, Finset.sum_eq_single j] at h1
        · rw [hη j hJMem j hJMem, if_pos rfl, mul_one] at h1
          exact h1.symm
        · intro b _ hb
          by_cases hBMem9 : b ∈ S
          · rw [hη j hJMem b hBMem9, if_neg hb, mul_zero]
          · rw [pderiv_eq_zero_outside_support S G hS b hBMem9, eval₂_zero, zero_mul]
        · simp
      obtain ⟨α, hα, hAlphaBound8⟩ := ih _ hPderivDegreeLt hj0 hS' hEvalPderivZero
      refine ⟨α + Finsupp.single j 1, hsupp α hα, ?_⟩
      rw [coeff_pderiv, map_mul] at hAlphaBound8
      rcases mul_eq_zero.mp hAlphaBound8 with h | h
      · exact h
      · exfalso
        rw [map_add, map_natCast, map_one] at h
        exact (Nat.cast_add_one_ne_zero (α j)) h
    · push Not at hj
      have hConstOnly : ∀ α, G.coeff α ≠ 0 → α = 0 := by
        intro α hα
        ext m
        by_cases hm : m ∈ S
        · by_contra hNonzero
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hNonzero
          have h1 : (pderiv m G).coeff (α - Finsupp.single m 1) ≠ 0 := by
            rw [coeff_pderiv]
            have hle : Finsupp.single m 1 ≤ α :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hNonzero)
            rw [tsub_add_cancel_of_le hle]
            refine mul_ne_zero hα ?_
            have hm1 : (α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 = α m := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            rw [show (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m : ℕ) : R) + 1 =
                (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 : ℕ) : R) by push_cast; ring, hm1]
            exact_mod_cast hNonzero
          rw [hj m hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
          exact h1 rfl
        · simpa using hS α hα m hm
      have h0 : G.coeff 0 ≠ 0 := by
        by_contra hc
        apply hG
        ext α
        by_cases hα : G.coeff α = 0
        · rw [hα, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [hConstOnly α hα] at hα; exact absurd hc hα
      refine ⟨0, h0, ?_⟩
      rw [eval₂_eq, Finset.sum_eq_single 0] at hEventually25
      · simpa using hEventually25
      · intro b hb hContradiction
        exact absurd (hConstOnly b (mem_support_iff.mp hb)) hContradiction
      · intro h; exact absurd (mem_support_iff.mpr h0) h

end Computations

end

end CyclicIsogenyBounds.M.ZeroCoefficientElimination

namespace CyclicIsogenyBounds.M.ZeroCoefficientElimination

open MvPolynomial

noncomputable section

section Chain

variable {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField]

theorem derivation_aeval_eq4 (d : Derivation ℚ ValuedField ValuedField) (basePoint15 : Fin 5 → ValuedField)
    (hd : ∀ k, d (basePoint15 k) = d (basePoint15 0) * aeval basePoint15 (D ℚ (X k))) (B : FiveVarPoly ℚ) :
    d (aeval basePoint15 B) = d (basePoint15 0) * aeval basePoint15 (D ℚ B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hd k, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    ring

theorem aeval_D_lambda_eq_one (basePoint15 : Fin 5 → ValuedField) : aeval basePoint15 (D ℚ (X 0)) = 1 := by
  simp [D, e, pCoordinateDerivation, aLambdaTimesLambdaSubOne, lambdaVar, aVar, pVar, qVar, rVar, pderiv_X]

theorem aeval_D_a (basePoint15 : Fin 5 → ValuedField) : aeval basePoint15 (D ℚ (X 1)) = -(2 * basePoint15 1 ^ 2 * (2 * basePoint15 0 - 1)) := by
  simp [D, e, pCoordinateDerivation, aLambdaTimesLambdaSubOne, lambdaVar, aVar, pVar, qVar, rVar, pderiv_X]

theorem aeval_D_X_rat_eq_int (basePoint15 : Fin 5 → ValuedField) (k : Fin 5) : aeval basePoint15 (D ℚ (X k)) = aeval basePoint15 (D ℤ (X k)) := by
  fin_cases k <;> simp [D, e, pCoordinateDerivation, aLambdaTimesLambdaSubOne, lambdaVar, aVar, pVar, qVar, rVar, pderiv_X]

theorem deriv_a_of_parameter_relation (d : Derivation ℚ ValuedField ValuedField) (basePoint15 : Fin 5 → ValuedField) (h : aeval basePoint15 (inverseScaleRelation ℤ) = 0) :
    d (basePoint15 1) = d (basePoint15 0) * (-(2 * basePoint15 1 ^ 2 * (2 * basePoint15 0 - 1))) := by
  have h1 : 2 * basePoint15 0 * (basePoint15 0 - 1) * basePoint15 1 - 1 = 0 := by simpa [inverseScaleRelation, lambdaVar, aVar] using h
  have d2 : d (2 : ValuedField) = 0 := by
    have := d.map_natCast 2
    simpa using this
  have h2 := congrArg d h1
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_zero, d2] at h2
  linear_combination basePoint15 1 * h2 - d (basePoint15 1) * h1

theorem derivation_coords_of_relation (d : Derivation ℚ ValuedField ValuedField) (basePoint15 : Fin 5 → ValuedField) (hr : aeval basePoint15 (inverseScaleRelation ℤ) = 0)
    (hn : DerivationCoordinateFormula d basePoint15 0) : ∀ k, d (basePoint15 k) = d (basePoint15 0) * aeval basePoint15 (D ℚ (X k)) := by
  intro k
  fin_cases k
  · simp [aeval_D_lambda_eq_one]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [deriv_a_of_parameter_relation d basePoint15 hr, aeval_D_a]
  · have := hn 0
    rw [aeval_D_X_rat_eq_int]
    simpa [parameterIndex3] using this
  · have := hn 1
    rw [aeval_D_X_rat_eq_int]
    simpa [parameterIndex3] using this
  · have := hn 2
    rw [aeval_D_X_rat_eq_int]
    simpa [parameterIndex3] using this

theorem aeval_iterate_D_eq_zero (d : Derivation ℚ ValuedField ValuedField) (basePoint15 : Fin 5 → ValuedField)
    (hd : ∀ k, d (basePoint15 k) = d (basePoint15 0) * aeval basePoint15 (D ℚ (X k))) (hPowDvdPow : d (basePoint15 0) ≠ 0) (B : FiveVarPoly ℚ)
    (hB : aeval basePoint15 B = 0) : ∀ j, aeval basePoint15 ((D ℚ)^[j] B) = 0 := by
  intro j
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := derivation_aeval_eq4 d basePoint15 hd ((D ℚ)^[j] B)
    rw [ih, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hPowDvdPow

theorem deriv_aeval_of_coords_constant (d : Derivation ℚ ValuedField ValuedField) (u : Fin 2 → ValuedField) (hu : ∀ b, d (u b) = 0)
    (r : MvPolynomial (Fin 2) ℚ) : d (aeval u r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hu k, mul_zero, mul_zero,
      add_zero]

theorem transfer {F : Type*} [Field F] [CharZero F] (y q : Fin 5 → F) (ξ : Fin 10 → F)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField)
    (hx : ∀ i, aeval ξ (lam i) = CyclicIsogenyBounds.E.jInvariantFromQR y q i)
    (hG : ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0) (B : FiveVarPoly ℚ)
    (hB : aeval (CyclicIsogenyBounds.E.firstHalfEval lam η) B = 0) : aeval y B = 0 := by
  set L : Fin 5 → MvPolynomial (Fin 10) ℚ := fun k => map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 k))
  have e1 : aeval (CyclicIsogenyBounds.E.firstHalfEval lam η) B = aeval η (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval η (L k)) = CyclicIsogenyBounds.E.firstHalfEval lam η := by
      funext k
      simp only [L, CyclicIsogenyBounds.E.firstHalfEval, aeval_map_algebraMap]
    rw [this]
  have e2 : aeval y B = aeval ξ (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval ξ (L k)) = y := by
      funext k
      simp only [L, aeval_map_algebraMap, hx, CyclicIsogenyBounds.E.jInvariantFromQR, Fin.append_left]
    rw [this]
  rw [e2]
  exact hG _ (e1 ▸ hB)

end Chain

end

end CyclicIsogenyBounds.M.ZeroCoefficientElimination

namespace CyclicIsogenyBounds.M.ZeroCoefficientElimination

open MvPolynomial CyclicIsogenyBounds.E CyclicIsogenyBounds.G

noncomputable section

section Rel

theorem lead_map {j : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (h : IsLeadingNonconstant j p) :
    IsLeadingNonconstant j (map (algebraMap ℤ ℚ) p) := by
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hsupp : (map (algebraMap ℤ ℚ) p).support = p.support := support_map_of_injective p hinj
  have hdeg : (map (algebraMap ℤ ℚ) p).totalDegree = p.totalDegree := by
    unfold totalDegree; rw [hsupp]
  obtain ⟨⟨hWitness, hc⟩, hpos⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_of_injective _ hinj]; exact hWitness
  · rw [hdeg, coeff_map]
    intro h0
    apply hc
    exact hinj (by rw [h0, map_zero])
  · rw [hdeg]; exact hpos

theorem totalDegree_map_intCast_le2 (p : MvPolynomial (Fin 10) ℤ) :
    (map (algebraMap ℤ ℚ) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

def predecessorExponents (z' levelStepCount : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (levelStepCount + 1)) : Fin 10 →₀ ℕ :=
  ∑ k : Fin z', Finsupp.single (⟨k.val, by omega⟩ : Fin 10) (ι (Sum.inr k)).val

def pairExponents {z' levelStepCount : ℕ} (ι : Fin 2 ⊕ Fin z' → Fin (levelStepCount + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (ι (Sum.inl 0)).val + Finsupp.single 1 (ι (Sum.inl 1)).val

theorem predecessor_exponents_apply (z' levelStepCount : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (levelStepCount + 1)) (k : Fin z') :
    predecessorExponents z' levelStepCount hz ι ⟨k.val, by omega⟩ = (ι (Sum.inr k)).val := by
  unfold predecessorExponents
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h
    apply hb
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · simp

theorem predecessor_exponents_eq_zero (z' levelStepCount : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (levelStepCount + 1)) (m : Fin 10)
    (hm : z' ≤ m.val) : predecessorExponents z' levelStepCount hz ι m = 0 := by
  unfold predecessorExponents
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [Finsupp.single_apply, if_neg]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem predecessor_exponents_sum_le (z' levelStepCount : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (levelStepCount + 1)) :
    ((predecessorExponents z' levelStepCount hz ι).sum fun _ e => e) ≤ z' * levelStepCount := by
  unfold predecessorExponents
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index]
  calc ∑ k : Fin z', (ι (Sum.inr k)).val ≤ ∑ _k : Fin z', levelStepCount :=
        Finset.sum_le_sum (fun k _ => Nat.lt_succ_iff.mp (ι (Sum.inr k)).isLt)
    _ = z' * levelStepCount := by simp

theorem exponent_pair_injective {z' levelStepCount : ℕ} (hz : z' ≤ 9) (ι ι' : Fin 2 ⊕ Fin z' → Fin (levelStepCount + 1))
    (h1 : predecessorExponents z' levelStepCount hz ι = predecessorExponents z' levelStepCount hz ι') (h2 : pairExponents ι = pairExponents ι') : ι = ι' := by
  funext c
  rcases c with b | k
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f b) h2
    fin_cases b <;> simp [pairExponents] at this <;> exact Fin.ext this
  · have := congrArg (fun f : Fin 10 →₀ ℕ => f ⟨k.val, by omega⟩) h1
    simp only [predecessor_exponents_apply] at this
    exact Fin.ext this

theorem auxiliary_monomial_count_lt (z' δ P : ℕ) (hz : z' ≤ 9) (hδ : 1 ≤ δ) (hP : P ≤ δ ^ 10) :
    1 * P * ((z' + 2) * eliminationOrder δ + 0 * 1 + 1) ^ (z' + 1) < (eliminationOrder δ + 1) ^ (2 + z') := by
  set levelStepCount := eliminationOrder δ with hBoundStep
  have hk : levelStepCount = 11 ^ 10 * δ ^ 10 := by rw [hBoundStep]; unfold eliminationOrder rho2; rfl
  have h1 : (z' + 2) * levelStepCount + 0 * 1 + 1 ≤ (z' + 2) * (levelStepCount + 1) := by nlinarith
  have h2 : (z' + 2) ^ (z' + 1) ≤ 11 ^ 10 :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc 1 * P * ((z' + 2) * levelStepCount + 0 * 1 + 1) ^ (z' + 1)
      ≤ δ ^ 10 * ((z' + 2) * (levelStepCount + 1)) ^ (z' + 1) := by
        rw [one_mul]; exact Nat.mul_le_mul hP (Nat.pow_le_pow_left h1 _)
    _ = δ ^ 10 * (z' + 2) ^ (z' + 1) * (levelStepCount + 1) ^ (z' + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ δ ^ 10 * 11 ^ 10 * (levelStepCount + 1) ^ (z' + 1) := by gcongr
    _ = levelStepCount * (levelStepCount + 1) ^ (z' + 1) := by rw [hk]; ring
    _ < (levelStepCount + 1) * (levelStepCount + 1) ^ (z' + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (levelStepCount + 1) ^ (2 + z') := by ring

variable {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField]

theorem exists_bounded_auxiliary_relation (auxPolyExists : RationalAuxiliaryPolynomialExists) (z' δ : ℕ) (hz : z' ≤ 9) (hDeltaLarge : 1024 ≤ δ)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hMSpec8 : IsSplitGadget (z' + 1) δ m)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (hInverse7 : ∀ i, (lam i).IsHomogeneous 1)
    (η : Fin 10 → ValuedField) (hm0 : ∀ j : Fin 10, z' + 1 ≤ j.val → aeval η (m j) = 0) (i : Fin 5) :
    ∃ G : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ), G ≠ 0 ∧
      (∀ α, G.coeff α ≠ 0 → ∀ m' : Fin 10, z' ≤ m'.val → α m' = 0) ∧
      (∀ α, (G.coeff α).totalDegree ≤ 2 * eliminationOrder δ) ∧
      eval₂ (aeval (![firstHalfEval lam η 0, firstHalfEval lam η i] : Fin 2 → ValuedField)).toRingHom η G = 0 := by
  set levelStepCount := eliminationOrder δ
  set I := Fin 2 ⊕ Fin z' → Fin (levelStepCount + 1)
  set lamZeroRat : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 0))
  set lamRat : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 i))
  let Ψ : I → MvPolynomial (Fin 10) ℚ := fun ι =>
    lamZeroRat ^ (ι (Sum.inl 0)).val * lamRat ^ (ι (Sum.inl 1)).val * monomial (predecessorExponents z' levelStepCount hz ι) 1
  let Rel : Fin 10 → Polynomial (MvPolynomial (Fin 10) ℚ) := fun j =>
    Polynomial.C (map (algebraMap ℤ ℚ) (m j))
  have hL : ∀ i', (map (algebraMap ℤ ℚ) (lam i')).totalDegree ≤ 1 := fun i' =>
    le_trans (totalDegree_map_intCast_le2 _) (hInverse7 i').totalDegree_le
  have hTotalDegreeLe : ∀ ι, (Ψ ι).totalDegree ≤ (z' + 2) * levelStepCount := by
    intro ι
    have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
    have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
    have a3 := predecessor_exponents_sum_le z' levelStepCount hz ι
    calc (Ψ ι).totalDegree
        ≤ (lamZeroRat ^ (ι (Sum.inl 0)).val).totalDegree + (lamRat ^ (ι (Sum.inl 1)).val).totalDegree +
            (monomial (predecessorExponents z' levelStepCount hz ι) (1 : ℚ)).totalDegree :=
          le_trans (totalDegree_mul _ _) (Nat.add_le_add_right (totalDegree_mul _ _) _)
      _ ≤ (ι (Sum.inl 0)).val * 1 + (ι (Sum.inl 1)).val * 1 + ((predecessorExponents z' levelStepCount hz ι).sum fun _ e => e) := by
          gcongr
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact totalDegree_monomial_le _ _
      _ ≤ (z' + 2) * levelStepCount := by nlinarith
  have hP : (∏ j ∈ upperIndices (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree) ≤ δ ^ 10 := by
    calc (∏ j ∈ upperIndices (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree)
        ≤ δ ^ (upperIndices (n := 10) (z' + 1)).card := by
          apply Finset.prod_le_pow_card
          intro j hj
          have hj' : z' + 1 ≤ j.val := by simpa [upperIndices] using hj
          simp only [Rel, Polynomial.coeff_C_zero]
          exact le_trans (totalDegree_map_intCast_le2 _) (hMSpec8 j hj').2.1
      _ ≤ δ ^ 10 := by
          apply Nat.pow_le_pow_right (by omega)
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hcard : Fintype.card I = (levelStepCount + 1) ^ (2 + z') := by
    simp [I, Fintype.card_sum]
  obtain ⟨v, hWitness, A, -, hA⟩ := auxPolyExists 10 (z' + 1) 1 0 ((z' + 2) * levelStepCount) Rel I Ψ
    (fun j hj => by simpa [Rel] using lead_map (hMSpec8 j hj).1)
    (fun j _ i' hi' => by
      simp only [Rel, Polynomial.coeff_C, if_neg (show i' ≠ 0 by omega), totalDegree_zero]
      exact Nat.zero_le _)
    hTotalDegreeLe
    (by rw [hcard]; exact auxiliary_monomial_count_lt z' δ _ hz (by omega) hP)
  have hAAtZero := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C, sub_eq_zero] at hAAtZero
  have hConstOnly : aeval η (∑ ι, v ι • Ψ ι) = 0 := by
    rw [hAAtZero, map_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : z' + 1 ≤ j.val := by simpa [upperIndices] using hj
    rw [map_mul, aeval_map_algebraMap, hm0 j hj', mul_zero]
  let liftPoly : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ) :=
    ∑ ι, monomial (predecessorExponents z' levelStepCount hz ι) (monomial (pairExponents ι) (v ι))
  have hcoeff : ∀ α, liftPoly.coeff α =
      ∑ ι, if predecessorExponents z' levelStepCount hz ι = α then monomial (pairExponents ι) (v ι) else 0 := by
    intro α
    simp only [liftPoly, coeff_sum, coeff_monomial]
  refine ⟨liftPoly, ?_, ?_, ?_, ?_⟩
  · obtain ⟨diffIndex, hValuesNe⟩ := Function.ne_iff.mp hWitness
    intro hG
    have h := congrArg (fun G => (G.coeff (predecessorExponents z' levelStepCount hz diffIndex)).coeff (pairExponents diffIndex)) hG
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [hcoeff, coeff_sum, Finset.sum_eq_single diffIndex] at h
    · simp at h; exact hValuesNe h
    · intro b _ hb
      by_cases h1 : predecessorExponents z' levelStepCount hz b = predecessorExponents z' levelStepCount hz diffIndex
      · rw [if_pos h1, coeff_monomial, if_neg]
        exact fun h2 => hb (exponent_pair_injective hz b diffIndex h1 h2)
      · rw [if_neg h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  · intro α hα m' hm'
    rw [hcoeff] at hα
    obtain ⟨ι, -, hι⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    by_cases h1 : predecessorExponents z' levelStepCount hz ι = α
    · rw [← h1]; exact predecessor_exponents_eq_zero z' levelStepCount hz ι m' hm'
    · rw [if_neg h1] at hι; exact absurd rfl hι
  · intro α
    rw [hcoeff]
    unfold totalDegree
    apply Finset.sup_le
    intro s hs
    obtain ⟨ι, -, hι⟩ := Finset.mem_biUnion.mp (support_sum hs)
    by_cases h1 : predecessorExponents z' levelStepCount hz ι = α
    · rw [if_pos h1] at hι
      have := support_monomial_subset hι
      rw [Finset.mem_singleton] at this
      subst this
      have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
      have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
      simp only [pairExponents]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega
    · rw [if_neg h1] at hι; simp at hι
  · rw [← coe_eval₂Hom, map_sum]
    rw [map_sum] at hConstOnly
    rw [← hConstOnly]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [coe_eval₂Hom, eval₂_monomial]
    change aeval (![firstHalfEval lam η 0, firstHalfEval lam η i] : Fin 2 → ValuedField) (monomial (pairExponents ι) (v ι)) * _ = _
    rw [aeval_monomial]
    simp only [pairExponents]
    rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [Ψ, lamZeroRat, lamRat, map_mul, map_pow, aeval_map_algebraMap, aeval_monomial, map_one,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, firstHalfEval, Algebra.smul_def, AlgHom.commutes]
    ring

end Rel

end

end CyclicIsogenyBounds.M.ZeroCoefficientElimination

namespace CyclicIsogenyBounds.M.ZeroCoefficientElimination

theorem twice_elimination_order_le_pow (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * CyclicIsogenyBounds.E.eliminationOrder δ ≤ δ ^ 14 := by
  unfold CyclicIsogenyBounds.E.eliminationOrder CyclicIsogenyBounds.E.rho2
  have h4 : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
  calc 2 * (11 ^ 10 * δ ^ 10) = (2 * 11 ^ 10) * δ ^ 10 := by ring
    _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ (by norm_num at h4 ⊢; omega)
    _ = δ ^ 14 := by ring

end CyclicIsogenyBounds.M.ZeroCoefficientElimination

namespace CyclicIsogenyBounds.M

open MvPolynomial CyclicIsogenyBounds.E CyclicIsogenyBounds.G

theorem forward_step_of_auxiliary_polynomial (auxPolyExists : CyclicIsogenyBounds.E.RationalAuxiliaryPolynomialExists) : CyclicIsogenyBounds.M.hwLe := by
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hz hst ValuedField _ _ η d hgen hr0 hRadiusBound w hw hWBound hN
  obtain ⟨hZPos, hStageBound, hx, hMSpec8, -⟩ := hst
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  set basePoint15 := firstHalfEval lam η with hYY
  have hd : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, d j (basePoint15 k) = d j (basePoint15 0) * aeval basePoint15 (D ℚ (X k)) :=
    fun j hj => ZeroCoefficientElimination.derivation_coords_of_relation (d j) basePoint15 hr0 (hN j hj)
  have hwz : w.val < z' + 1 := by omega
  intro i hi
  obtain ⟨liftPoly, hSetSpec, hS, hSetBound, hEventually25⟩ := ZeroCoefficientElimination.exists_bounded_auxiliary_relation auxPolyExists z' δ (by omega) hδ m hMSpec8 lam
    (fun i => (hStageBound.1 i).1) η hgen.2.2.2.1 i
  let S : Finset (Fin 10) := Finset.univ.filter (fun k => k.val < z')
  let δ' : Fin 10 → Derivation ℚ ValuedField ValuedField := fun j => d j - (d j (basePoint15 0) / d w (basePoint15 0)) • d w
  have hDeltaVanish : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, δ' j (basePoint15 k) = 0 := by
    intro j hj k
    simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rw [hd j hj k, hd w hwz k, ← mul_assoc, div_mul_cancel₀ _ hWBound, sub_self]
  obtain ⟨α, hα, hAlphaBound8⟩ := ZeroCoefficientElimination.exists_nonzero_coeff_eval_eq_zero (aeval (![basePoint15 0, basePoint15 i] : Fin 2 → ValuedField)).toRingHom η S δ'
    (fun j hj r => by
      have hj' : j.val < z' := by simpa [S] using hj
      exact ZeroCoefficientElimination.deriv_aeval_of_coords_constant (δ' j) ![basePoint15 0, basePoint15 i]
        (fun b => by fin_cases b <;> simp [hDeltaVanish j (by omega)]) r)
    (fun j hj m' hm' => by
      have hj' : j.val < z' := by simpa [S] using hj
      have hValLtPred : m'.val < z' := by simpa [S] using hm'
      have hNonzero : m' ≠ w := fun h => by rw [h] at hValLtPred; omega
      simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [hRadiusBound j (by omega) m' (by omega), hRadiusBound w hwz m' (by omega), if_neg hNonzero, mul_zero, sub_zero])
    (liftPoly.totalDegree + 1) liftPoly (Nat.lt_succ_self _) hSetSpec
    (fun α h m' hm' => hS α h m' (by simpa [S] using hm')) hEventually25
  refine ⟨liftPoly.coeff α, hα, le_trans (hSetBound α) (ZeroCoefficientElimination.twice_elimination_order_le_pow δ hδ), fun j => ?_⟩
  apply ZeroCoefficientElimination.transfer y q ξ lam η hx hgen.2.2.2.2.2.2
  apply ZeroCoefficientElimination.aeval_iterate_D_eq_zero (d w) basePoint15 (hd w hwz) hWBound
  have hc : aeval basePoint15 (aeval (![X 0, X i] : Fin 2 → FiveVarPoly ℚ) (liftPoly.coeff α)) =
      aeval (![basePoint15 0, basePoint15 i] : Fin 2 → ValuedField) (liftPoly.coeff α) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun b => aeval basePoint15 ((![X 0, X i] : Fin 2 → FiveVarPoly ℚ) b)) = ![basePoint15 0, basePoint15 i] := by
      funext b
      fin_cases b <;> simp
    rw [this]
  rw [hc]
  exact hAlphaBound8

end CyclicIsogenyBounds.M
