/- Reading edition
Combines product weight estimates, nonnegative variable weights, and the lifted Bézout
relation with a binary certificate and closure assumptions to establish final null-space
membership.
-/

import P.ExplicitBounds.W.WittRelationCertificateFramework
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem frobeniusLift_X_weight_of_le (l : σ) {b : ℝ} (hb : ω l ≤ b) :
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

private theorem one_mem_weight_at_most_zero2 : (1 : CoordPolynomial K fun _ : σ => m + 1) ∈ weightAtMost p (fun _ : σ => m +
    1) K ω 0 := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [indexWeight]

private theorem pow_mem_weightAtMost2 {Q : CoordPolynomial K fun _ : σ => m + 1} {a : ℝ} (hQ : Q ∈ weightAtMost p (fun _ : σ =>
    m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ weightAtMost p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weight_at_most_zero2
  | succ n ih =>
    rw [pow_succ]
    have h := mul_mem_weightAtMost ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem prod_mem_weightAtMost4 {ι : Type} (s : Finset ι) (f : ι → CoordPolynomial K fun _ : σ => m + 1) (a : ι
    → ℝ)
    (h : ∀ i ∈ s, f i ∈ weightAtMost p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ weightAtMost p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_at_most_zero2
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem
        hj))

end degrees

private theorem lifted_pair_product_weight_bound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      weightAtMost p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := prod_mem_weightAtMost4 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_mem_weightAtMost (pow_mem_weightAtMost2 (frobeniusLift_X_weight_of_le _ le_rfl) T) (pow_mem_weightAtMost2
          (frobeniusLift_X_weight_of_le _ le_rfl) κ)
  exact mem_weightAtMost_iff.2 fun x hx => (mem_weightAtMost_iff.1 h x hx).trans hb

section ParameterSection
variable (N q d t u : ℕ)

theorem levelExponent_eq_kappa18 : ∀ j, levelExponent2 d (importedKappa16 N q d t) (importedKappa19 N q d t u) j =
    importedKappa18 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [levelExponent2, importedKappa18, levelExponent_eq_kappa18 (j + 1)]
    rfl

theorem one_le_imported_kappa22 : 1 ≤ importedKappa22 N q d t u := by
  unfold importedKappa22
  exact Nat.one_le_pow _ _ (by omega)

private theorem kappa11_auxiliary_bounds (hd : 1 ≤ d) :
    N * (importedKappa9 N q t + importedKappa8 N q) ≤ importedKappa11 N q d t ∧ d * N ≤ importedKappa11 N q d t ∧
        1 ≤ importedKappa9 N q t + importedKappa8 N q := by
  have hs : 1 ≤ importedKappa8 N q := by unfold importedKappa8; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (importedKappa9 N q t + importedKappa8 N
        q)) := Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (importedKappa9 N q t + importedKappa8 N q)) = 2 * d * N ^ 2 * (importedKappa9 N q t + importedKappa8 N
        q) := by ring
    unfold importedKappa11
    omega
  unfold importedKappa11
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (importedKappa9 N q t + importedKappa8 N q) h1
  omega

theorem relation_variable_weight_nonneg (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : MultiIndexPresentationVariable N q d (importedKappa5 N t)) :
    0 ≤ multiIndexVariableWeight N q d t c h' x := by
  obtain ⟨hA, hKappaBound, hls⟩ := kappa11_auxiliary_bounds N q d t hd
  have hA' : (N : ℝ) * (importedKappa9 N q t + importedKappa8 N q) ≤ importedKappa11 N q d t := by exact_mod_cast hA
  have hDNLeKappaReal : (d : ℝ) * N ≤ importedKappa11 N q d t := by exact_mod_cast hKappaBound
  have hOneLeKappaSum : (1 : ℝ) ≤ importedKappa9 N q t + importedKappa8 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNNonneg : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * importedKappa13 N q d t) := by positivity
  have hl : (0 : ℝ) ≤ importedKappa9 N q t := by positivity
  have hs : (0 : ℝ) ≤ importedKappa8 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [multiIndexVariableWeight]; norm_num
  · simp only [multiIndexVariableWeight]; positivity
  · simp only [multiIndexVariableWeight]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * importedKappa11 N q d t := by nlinarith
    linarith
  · simp only [multiIndexVariableWeight]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (importedKappa9 N q t : ℝ) * ∑ i, c ρ i ≤ importedKappa9 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [multiIndexVariableWeight]; positivity
  · simp only [multiIndexVariableWeight]; positivity
  · simp only [multiIndexVariableWeight]; positivity
  · fin_cases k <;> simp [multiIndexVariableWeight] <;> positivity

end ParameterSection

theorem lifted_bezout_relation_mem (hR : LiftedRelationsMembership) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R :
    Type) [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex
        : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (MultiIndexPresentationVariable.seventhSingleton, i) * X (MultiIndexPresentationVariable.a,
                i) + X (MultiIndexPresentationVariable.eighthSingleton,
                i) * X (MultiIndexPresentationVariable.fifthSingleton, i) - C (M₀ : PrimeCoordinates.PrimeFieldClosure
                p)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
        (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) := by
  have h := hR N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i (one_le_imported_kappa22 N q
      d t u)
  have hx : specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X MultiIndexPresentationVariable.seventhSingleton * X MultiIndexPresentationVariable.a +
          X MultiIndexPresentationVariable.eighthSingleton * X MultiIndexPresentationVariable.fifthSingleton -
          C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem assemble_final_null_membership : FinalNullMembershipAssembly := by
  intro hS hC hSumMul hR N q d t u hN hd p _ hp R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hJ hj hM hMExtra hMAux c h' hc hh
  obtain ⟨h, δ, hDelta, hF⟩ := hS N q d t u hN hd p hp R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hJ hj hM hMExtra hMAux c h'
      hc hh
  obtain ⟨hWeightAux, hk⟩ := hSumMul N q d t u hN hd
  have hwa : multiIndexVariableWeight N q d t c h' MultiIndexPresentationVariable.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : multiIndexVariableWeight N q d t c h' MultiIndexPresentationVariable.fifthSingleton = (1 + 1 / (4 * d)) * h' := rfl
  have hWeightFormula : multiIndexVariableWeight N q d t c h' MultiIndexPresentationVariable.energy =
      (2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)) * importedKappa13 N q d t + 2 * importedKappa11 N q d t := rfl
  have hWeightGEq : multiIndexVariableWeight N q d t c h' MultiIndexPresentationVariable.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (MultiIndexRelationIndex N q d
      (importedKappa5 N t)) d (importedKappa10 N q t) (importedKappa22 N q
      d t u)
    (halfKappa22 N q d t u) (importedKappa16 N q d t) (d * (importedKappa12 N q d t + importedKappa16 N q d t))
    (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t +
        1)) distinguishedPresentationVariable (multiIndexVariableWeight N q d t c h') (multiIndexStageWeightBound N q
        d t u h')
    (multiIndexExponentSequence N q d t u) (importedKappa19 N q d t u) MultiIndexPresentationVariable.a
        MultiIndexPresentationVariable.fifthSingleton MultiIndexPresentationVariable.seventhSingleton
        MultiIndexPresentationVariable.eighthSingleton M₀ (liftedEnergyGProduct2 p N q d t)
    (d * (importedKappa12 N q d t * ((2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)) *
        importedKappa13 N q d t + 2 * importedKappa11 N q d
        t) +
      importedKappa16 N q d t * N)) h δ hd (by simp [MultiIndexPresentationVariable.a,
          MultiIndexPresentationVariable.fifthSingleton, MultiIndexPresentationVariable.one2]) hMExtra
    (relation_variable_weight_nonneg N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, levelExponent_eq_kappa18]
      exact le_rfl)
    (by rw [levelExponent_eq_kappa18]; exact hWeightAux) hk
    (fun i => lifted_bezout_relation_mem hR p N q d t u R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) hDelta
    (lifted_pair_product_weight_bound _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (lifted_pair_product_weight_bound _ _ _ _ _ (by
      simp only [hWeightFormula, hWeightGEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end ArithBounds.SubspaceTheorem2
