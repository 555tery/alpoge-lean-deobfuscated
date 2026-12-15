/- Reading edition
Constructs a linear family of auxiliary functions and shows that outside a proper
coefficient subspace their derivatives have valuation exp(e − 1) at a ramified place.
-/

import P.Arithmetic.R.RamifiedPlacesAndDerivativeValuations

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : ImportedModel K δ Λ) (i : K →+* AlgNumbers) {Ω : Type} [Field Ω]
  [Algebra AlgNumbers Ω] (C : SaturatedFiltration Ω) (y : Ω)

def ImportedModel.poleClearedCombination (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgNumbers) : Ω :=
  C.iteratedTwistedDerivative (value2 ((algebraMap AlgNumbers Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) / value2 ((algebraMap AlgNumbers Ω).comp i) C.t y (.C M.Δ))

private theorem valuation_smul_le (v : FunctionFieldPlace Ω) (a : AlgNumbers) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private theorem valuation_aeval_le_one2 (v : FunctionFieldPlace Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : AlgNumbers[X]) :
    v.1 (aeval x P) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => (valuation_smul_le v _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hx k

private theorem valuation_t_le_one_of_over {v : FunctionFieldPlace Ω} {b : AlgNumbers} {e : ℕ} (hWitness :
    C.Over v b e) : v.1 C.t ≤ 1 := by
  have h : C.t = (C.t - algebraMap AlgNumbers Ω b) + algebraMap AlgNumbers Ω b := by ring
  rw [h]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [hWitness.2, exp_le_one_iff]
    omega
  · have := valuation_smul_le v b (1 : Ω)
    rwa [← Algebra.algebraMap_eq_smul_one, map_one] at this

private theorem exists_valuation_aeval_eq_exp_neg_mul {v : FunctionFieldPlace Ω} {b : AlgNumbers} {e :
    ℕ} (hWitness : C.Over v b e) {P : AlgNumbers[X]}
    (hP : P ≠ 0) : ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap AlgNumbers Ω (Q.eval b) + (C.t - algebraMap AlgNumbers Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap AlgNumbers Ω b) * aeval C.t S) < v.1 (algebraMap AlgNumbers Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, hWitness.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (valuation_aeval_le_one2 v (valuation_t_le_one_of_over C hWitness) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := hWitness.1
          omega
  have hValEvalQEqOne : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hWitness.2, hValEvalQEqOne, mul_one, ← exp_nsmul]
    congr 1
    push_cast
    ring

omit [NumberField K] in
private theorem value_C_eq_aeval_map (P : (𝓞 K)[X]) (t z : Ω) :
    value2 ((algebraMap AlgNumbers Ω).comp i) t z (Polynomial.C P) = aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [value2, aeval_def, eval₂_map, RingHom.comp_assoc]

private theorem eval_R_eq_zero_of_delta_zero {b : AlgNumbers} (hb : value2 i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by simpa [value2, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | hnNonneg
  · simp at this
  · exact (pow_eq_zero_iff hnNonneg.ne').mp this

private theorem eval_derivative_R_ne_zero_of_delta_zero {b : AlgNumbers} (hb : value2 i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (eval_R_eq_zero_of_delta_zero M i hb)

private theorem pole_cleared_combination_add (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgNumbers) :
    M.poleClearedCombination i C y (c + c') = M.poleClearedCombination i C y c + M.poleClearedCombination i C y c' := by
  simp only [ImportedModel.poleClearedCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.iteratedTwistedDerivative_add _ _ _ _ _

private theorem pole_cleared_combination_smul (a : AlgNumbers) (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgNumbers) :
    M.poleClearedCombination i C y (a • c) = a • M.poleClearedCombination i C y c := by
  simp only [ImportedModel.poleClearedCombination, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_div_assoc]
  exact C.iteratedTwistedDerivative_smul _ _ _ _ _

private theorem valuation_pole_cleared_combination_le_one (hPAux2 : FinitePlaceBoundsAndIntegrality) (hPK :
    LocalFilterValuationBounds) (hU : RamifiedPlaceUniformizerRepresentation)
    (hg : M.ForGenericSequence i C y) {v : FunctionFieldPlace Ω} {b : AlgNumbers} {e : ℕ} (hWitness : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgNumbers) : v.1 (M.poleClearedCombination i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hU K δ Λ M i Ω C y v b e hg hWitness he
  have ht := valuation_t_le_one_of_over C hWitness
  have hy := C.valuation_le_one_of_isIntegral7 ht (M.is_integral_y_over_adjoin_t i C y hg)
  have heLeDelta : e ≤ δ := ((hPAux2 Ω C).2.1 v b e hWitness).trans (M.degree_bounds_of_generic_sequence i C y hg).2
  unfold ImportedModel.poleClearedCombination
  rw [value_C_eq_aeval_map i M.R, value_C_eq_aeval_map i M.Δ]
  refine (hPK Ω C v b e δ (2 * δ ^ 4) _ _ hWitness heLeDelta (eval_R_eq_zero_of_delta_zero M i hb)
      (eval_derivative_R_ne_zero_of_delta_zero M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have hDiscNeZero : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, hMSpec⟩ := exists_valuation_aeval_eq_exp_neg_mul C hWitness hDiscNeZero
  have hDeltaDegreeBound : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul heLeDelta (hm.trans (natDegree_map_le.trans hDeltaDegreeBound))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (valuation_smul_le v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, hMSpec, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

theorem ImportedModel.exists_proper_submodule_deriv_valuation_eq (hPAux2 : FinitePlaceBoundsAndIntegrality)
    (hLocalAux2 : LocalDerivativeLeadingTermEstimate) (hPK : LocalFilterValuationBounds)
    (hU : RamifiedPlaceUniformizerRepresentation) (hg : M.ForGenericSequence i C y) {v : FunctionFieldPlace Ω}
        {b : AlgNumbers} {e : ℕ} (hWitness : C.Over v b e) (he : 2 ≤ e) :
    ∃ W : Submodule AlgNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgNumbers), W ≠ ⊤ ∧
      ∀ c ∉ W, v.1 (C.d (M.poleClearedCombination i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hU K δ Λ M i Ω C y v b e hg hWitness he
  have heLeDelta : e ≤ δ := ((hPAux2 Ω C).2.1 v b e hWitness).trans (M.degree_bounds_of_generic_sequence i C y hg).2
  let W : Submodule AlgNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgNumbers) :=
    { carrier := {c | v.1 (C.d (M.poleClearedCombination i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.poleClearedCombination i C y (c + c'))) < _
        rw [pole_cleared_combination_add, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := pole_cleared_combination_smul M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.poleClearedCombination i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.poleClearedCombination i C y (a • c))) < _
        rw [pole_cleared_combination_smul, Derivation.map_smul]
        exact (valuation_smul_le v a _).trans_lt hc }
  have hk₀ : v.1 (M.poleClearedCombination i C y c₀) = exp (-1 : ℤ) := by
    unfold ImportedModel.poleClearedCombination
    rw [value_C_eq_aeval_map i M.R]
    refine ((hPK Ω C v b e δ (2 * δ ^ 4) _ _ hWitness heLeDelta (eval_R_eq_zero_of_delta_zero M i hb)
      (eval_derivative_R_ne_zero_of_delta_zero M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have hCZeroNotMem : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.poleClearedCombination i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.valuation_derivation_of_uniformizer hLocalAux2 hWitness hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => hCZeroNotMem (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.valuation_derivation_le_of_integral hLocalAux2 hWitness
      (valuation_pole_cleared_combination_le_one M i C y hPAux2 hPK hU hg hWitness he c))
    (not_lt.mp fun h => hc h)

end ArithmeticCore.PlaneModel2
