/- Reading edition
Combines weight bounds for Frobenius lifts, estimates for level exponents, and lifted
relation membership hypotheses to establish the final null membership assertion.
-/

module
public import P.Roth.W.WittRelationIdealDefinitions
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem frobenius_lift_X_mem_weight_at_most4 (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (X l) ∈ weightAtMost p (fun _ : σ => m + 1) K ω b := by
  have e : wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [wittFrobeniusSubstitution, aeval_X, ← X_pow_eq_monomial]
    simp only [wittVariables, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine mem_weightAtMost_iff.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (SevenSlotEmbedding.multiIndexWeight_single (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem one_mem_weight_at_most_zero12 : (1 : CoordPolynomial K fun _ : σ => m + 1) ∈ weightAtMost p (fun _ : σ =>
    m + 1) K ω 0 := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [indexWeight]

private theorem pow_mem_weight_at_most5 {Q : CoordPolynomial K fun _ : σ => m + 1} {a : ℝ} (hQ :
    Q ∈ weightAtMost p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ weightAtMost p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weight_at_most_zero12
  | succ n ih =>
    rw [pow_succ]
    have h := mul_mem_weightAtMost ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem prod_mem_weight_at_most7 {ι : Type} (s : Finset ι) (f : ι → CoordPolynomial K fun _ : σ => m + 1) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ weightAtMost p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ weightAtMost p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_at_most_zero12
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

private theorem frobenius_lift_prod_powers_weight_at_most {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      weightAtMost p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := prod_mem_weight_at_most7 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_mem_weightAtMost (pow_mem_weight_at_most5 (frobenius_lift_X_mem_weight_at_most4 _ le_rfl) T)
          (pow_mem_weight_at_most5 (frobenius_lift_X_mem_weight_at_most4 _ le_rfl) κ)
  exact mem_weightAtMost_iff.2 fun x hx => (mem_weightAtMost_iff.1 h x hx).trans hb

section ParameterSection
variable (N q d t u : ℕ)

theorem level_exponent_eq_imported_kappa18 : ∀ j, accumulatedLevelDegree d (importedOrder N q d t)
    (slotDegreeBound N q d t u) j = degreeSeq N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [accumulatedLevelDegree, degreeSeq, level_exponent_eq_imported_kappa18 (j + 1)]
    rfl

theorem one_le_imported_kappa22_2 : 1 ≤ totalSize N q d t u := by
  unfold totalSize
  exact Nat.one_le_pow _ _ (by omega)

private theorem imported_kappa11_lower_bounds (hd : 1 ≤ d) :
    N * (exponentScale N q t + logOffset2 N q) ≤ heightParam2 N q d t ∧ d * N ≤ heightParam2 N q d t ∧
        1 ≤ exponentScale N q t + logOffset2 N q := by
  have hs : 1 ≤ logOffset2 N q := by unfold logOffset2; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (exponentScale N q t + logOffset2 N q)) := Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (exponentScale N q t + logOffset2 N q)) = 2 * d * N ^ 2 * (exponentScale N q t + logOffset2 N q) := by ring
    unfold heightParam2
    omega
  unfold heightParam2
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (exponentScale N q t + logOffset2 N q) h1
  omega

theorem multi_index_variable_weight_nonneg (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : VariableIndex2 N q d (rankBound2 N t)) :
    0 ≤ variableWeightBound N q d t c h' x := by
  obtain ⟨hA, hKappaBound, hls⟩ := imported_kappa11_lower_bounds N q d t hd
  have hA' : (N : ℝ) * (exponentScale N q t + logOffset2 N q) ≤ heightParam2 N q d t := by exact_mod_cast hA
  have hDNLeKappaReal : (d : ℝ) * N ≤ heightParam2 N q d t := by exact_mod_cast hKappaBound
  have hOneLeKappaSum : (1 : ℝ) ≤ exponentScale N q t + logOffset2 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNNonneg : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * approxDenominator N q d t) := by positivity
  have hl : (0 : ℝ) ≤ exponentScale N q t := by positivity
  have hs : (0 : ℝ) ≤ logOffset2 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [variableWeightBound]; norm_num
  · simp only [variableWeightBound]; positivity
  · simp only [variableWeightBound]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * heightParam2 N q d t := by nlinarith
    linarith
  · simp only [variableWeightBound]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (exponentScale N q t : ℝ) * ∑ i, c ρ i ≤ exponentScale N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [variableWeightBound]; positivity
  · simp only [variableWeightBound]; positivity
  · simp only [variableWeightBound]; positivity
  · fin_cases k <;> simp [variableWeightBound] <;> positivity

end ParameterSection

theorem frobenius_lift_mem_relation_space (hR : SpecializedRelationSpaceMembership) (p : ℕ) [Fact p.Prime]
    (N q d t u : ℕ) (R : Type) [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
        Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (VariableIndex2.oneSix, i) * X (VariableIndex2.a, i) + X (VariableIndex2.oneSeven,
                i) * X (VariableIndex2.oneFour, i) - C (M₀ : PrimeCoordinates.PrimeFieldClosure p)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
        (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) := by
  have h := hR N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i (one_le_imported_kappa22_2 N q d t u)
  have hx : presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X VariableIndex2.oneSix * X VariableIndex2.a + X VariableIndex2.oneSeven * X VariableIndex2.oneFour - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp, Function.comp_apply,
    map_intCast] using h

theorem final_null_membership_assembly : FinalNullMembershipAssembly := by
  intro hS hC hSumMul hR N q d t u hN hd p _ hp R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hJ hj hM hMExtra hMAux c h' hc hh
  obtain ⟨h, δ, hDeltaSpec3, hF⟩ := hS N q d t u hN hd p hp R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hJ hj hM hMExtra hMAux c h' hc hh
  obtain ⟨hWeightAux, hk⟩ := hSumMul N q d t u hN hd
  have hwa : variableWeightBound N q d t c h' VariableIndex2.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : variableWeightBound N q d t c h' VariableIndex2.oneFour = (1 + 1 / (4 * d)) * h' := rfl
  have hWeightFormula : variableWeightBound N q d t c h' VariableIndex2.energy =
      (2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) * approxDenominator N q d t + 2 * heightParam2 N q d t := rfl
  have hGauge : variableWeightBound N q d t c h' VariableIndex2.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (VariableIndex2 N q d (rankBound2 N t)) (RelationIndex2 N q d (rankBound2 N t)) d
      (wittLength N q t) (totalSize N q d t u)
    (halfRelationWeightBound N q d t u) (importedOrder N q d t) (d * (relationDegree N q d t + importedOrder N q d t))
    (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t +
        1)) alternatingVariable2 (variableWeightBound N q d t c h') (slotHeightSeq N q d t u h')
    (shiftedSlotDegree N q d t u) (slotDegreeBound N q d t u) VariableIndex2.a VariableIndex2.oneFour
        VariableIndex2.oneSix VariableIndex2.oneSeven M₀ (energyGProductLift p N q d t)
    (d * (relationDegree N q d t * ((2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) *
        approxDenominator N q d t + 2 * heightParam2 N q d t) +
      importedOrder N q d t * N)) h δ hd (by simp [VariableIndex2.a, VariableIndex2.oneFour, VariableIndex2.one2]) hMExtra
    (multi_index_variable_weight_nonneg N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, level_exponent_eq_imported_kappa18]
      exact le_rfl)
    (by rw [level_exponent_eq_imported_kappa18]; exact hWeightAux) hk
    (fun i => frobenius_lift_mem_relation_space hR p N q d t u R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) hDeltaSpec3
    (frobenius_lift_prod_powers_weight_at_most _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (frobenius_lift_prod_powers_weight_at_most _ _ _ _ _ (by
      simp only [hWeightFormula, hGauge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end ArithmeticCore.Roth2.Subspace2
