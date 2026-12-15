/- Reading edition
Combines matrix symmetries, rational weight approximations and exponential estimates to
construct coefficient families satisfying weighted principal part bounds for primes p ≥
37.
-/

module
public import P.Consequences.P.ParameterizedMatrixOptimizationWeights
public import P.Consequences.M.MatrixFourierAndExpansionSymmetriesPart2
public import P.Consequences.M.MatrixPrincipalPartSymmetryPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {liftO hMinpolyEval : ℕ → ℝ} {q : ℚ}

private structure MatrixSymmetry (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where
  det : ∀ X, (κ X).det = X.det
  pair : ∀ X Y, traceAdjugatePairing (κ X) (κ Y) = traceAdjugatePairing X Y
  smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X

private theorem MatrixSymmetry.trans {σ κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : MatrixSymmetry σ) (hκ : MatrixSymmetry κ) : MatrixSymmetry (σ.trans κ) :=
  ⟨fun X => by simp [hκ.det, hσ.det], fun X Y => by simp [hκ.pair, hσ.pair],
    fun k X => by simp [hκ.smul, hσ.smul]⟩

private theorem MatrixSymmetry.symm {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : MatrixSymmetry σ) : MatrixSymmetry σ.symm :=
  ⟨fun X => by rw [← hσ.det, Equiv.apply_symm_apply],
    fun X Y => by rw [← hσ.pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun k X => σ.injective (by rw [hσ.smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩

private theorem MatrixSymmetry.apply_eq_zero_iff {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : MatrixSymmetry κ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : κ X = 0 ↔ X = 0 := by
  have h0 : κ 0 = 0 := by simpa using hκ.smul 0 0
  exact ⟨fun h => κ.injective (h.trans h0.symm), fun h => h ▸ h0⟩

private theorem MatrixSymmetry.extended_weights_invariant {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : MatrixSymmetry κ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    orthogonalAndScalarWeight liftO hMinpolyEval (κ ψ) (κ X) m = orthogonalAndScalarWeight liftO hMinpolyEval ψ X m := by
  simp only [orthogonalAndScalarWeight, hκ.pair, ← hκ.smul, κ.injective.eq_iff]

private theorem MatrixSymmetry.fourier_sum_reindex {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : MatrixSymmetry κ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (traceAdjugatePairing (κ X) Y) * f Y =
      ∑ Y, ZMod.stdAddChar (traceAdjugatePairing X Y) * f (κ Y) := by
  rw [← Equiv.sum_comp κ]
  simp only [hκ.pair]

private theorem exists_mul_left_right_symmetry {a b : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hab : a.det * b.det = 1) :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), MatrixSymmetry σ ∧ ∀ X, σ X = a * X * b := by
  have ha : IsUnit a.det := IsUnit.of_mul_eq_one _ hab
  have hb : IsUnit b.det := IsUnit.of_mul_eq_one_right _ hab
  refine ⟨⟨fun X => a * X * b, fun X => a⁻¹ * X * b⁻¹, fun X => ?_, fun X => ?_⟩,
    ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp only [mul_assoc, mul_nonsing_inv _ hb, mul_one, nonsing_inv_mul_cancel_left _ _ ha]
  · simp only [mul_assoc, nonsing_inv_mul _ hb, mul_one, mul_nonsing_inv_cancel_left _ _ ha]
  · change (a * X * b).det = X.det
    rw [det_mul, det_mul]
    linear_combination X.det * hab
  · change traceAdjugatePairing (a * X * b) (a * Y * b) = traceAdjugatePairing X Y
    rw [← one_mul (traceAdjugatePairing X Y), ← hab]
    simp only [traceAdjugatePairing, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp

private theorem exists_adjugate_symmetry :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), MatrixSymmetry σ ∧ ∀ X, σ X = X.adjugate := by
  have hinv : Function.Involutive fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  refine ⟨hinv.toPerm _, ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp [det_adjugate]
  · change traceAdjugatePairing X.adjugate Y.adjugate = traceAdjugatePairing X Y
    simp only [traceAdjugatePairing, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp [adjugate_smul]

open Classical in
private noncomputable def matrixTransporters (liftMap ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset (Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
  Finset.univ.filter fun κ => MatrixSymmetry κ ∧ κ ψ = liftMap

private theorem mem_matrix_transporters_iff {liftMap ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} :
    κ ∈ matrixTransporters liftMap ψ ↔ MatrixSymmetry κ ∧ κ ψ = liftMap := by
  simp [matrixTransporters]

private theorem sum_transporters_comp {R : Type*} [AddCommMonoid R]
    {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} (hσ : MatrixSymmetry σ)
    (liftMap ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → R) :
    ∑ κ ∈ matrixTransporters liftMap (σ ψ), f (κ (σ X)) = ∑ κ ∈ matrixTransporters liftMap ψ, f (κ X) := by
  refine Finset.sum_nbij' (fun κ => σ.trans κ) (fun κ => σ.symm.trans κ) (fun κ hκ => ?_)
    (fun κ hκ => ?_) (fun κ _ => ?_) (fun κ _ => ?_) (fun κ _ => rfl)
  · rw [mem_matrix_transporters_iff] at hκ ⊢
    exact ⟨hσ.trans hκ.1, hκ.2⟩
  · rw [mem_matrix_transporters_iff] at hκ ⊢
    exact ⟨hσ.symm.trans hκ.1, by simpa using hκ.2⟩
  · ext1 X
    simp
  · ext1 X
    simp

private theorem card_transporters_eq_card_stabilizer {liftMap ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h₀ : liftMap.det ≠ 0)
    (h : ψ.det = liftMap.det) : (matrixTransporters liftMap ψ).card = (matrixTransporters liftMap liftMap).card := by
  have hu : IsUnit liftMap.det := isUnit_iff_ne_zero.2 h₀
  obtain ⟨σ, hσ, hSigmaX2⟩ := exists_mul_left_right_symmetry (a := ψ * liftMap⁻¹) (b := 1) (by
    rw [det_one, mul_one, det_mul, h, ← det_mul, mul_nonsing_inv _ hu, det_one])
  have e : σ liftMap = ψ := by rw [hSigmaX2, mul_one, nonsing_inv_mul_cancel_right _ _ hu]
  have := sum_transporters_comp hσ liftMap liftMap 0 fun _ => (1 : ℕ)
  rw [e] at this
  simpa using this

private theorem card_stabilizer_pos (liftMap : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    0 < (matrixTransporters liftMap liftMap).card :=
  Finset.card_pos.2 ⟨Equiv.refl _, mem_matrix_transporters_iff.2
    ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩

private theorem hasSum_shift_iff {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

private theorem HasMatrixLaurentExpansion.reduce_pole_order {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A M : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : HasMatrixLaurentExpansion F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : HasMatrixLaurentExpansion F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, hLow4, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (hasSum_shift_iff (a := fun m => c m X) hq M hLow4).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (hasSum_shift_iff (a := fun m => c m X) hq A fun m => hM m X).1 h1

open Classical in
private theorem slotIndicator_apply (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ) :
    optMatrixSum ψ i (m, X) = if optDegree i = m ∧ SlotMatrixCondition ψ i X then 1 else 0 := by
  simp only [optMatrixSum, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : optDegree i = m <;> simp [h]

private theorem singular_orthogonal_vector_apply (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    singularOrthogonalVector q ψ (m, X) = if m = 0 then
      (if X.det = 0 ∧ traceAdjugatePairing X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) else 0 := by
  simp only [singularOrthogonalVector, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq, Finsupp.smul_apply, smul_eq_mul]
  rcases eq_or_ne m 0 with rfl | h
  · simp [eq_comm (a := (0 : Matrix (Fin 2) (Fin 2) (ZMod p)))]
  · simp [h, h.symm]

open Classical in
private theorem truncated_weighted_vector_apply (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w : ℕ → ℚ) (m : ℕ) :
    truncatedWeightedVector q ψ n w (m, X) = singularOrthogonalVector q ψ (m, X) +
      ∑ i ∈ Finset.range n, if optDegree i = m ∧ SlotMatrixCondition ψ i X then w i else 0 := by
  simp [truncatedWeightedVector, slotIndicator_apply]

open Classical in
private theorem extended_weights_eq_filtered_sum (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (hm : 0 < m)
    (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    orthogonalAndScalarWeight liftO hMinpolyEval ψ X m = ∑ i ∈ Finset.range (3 * M),
      if optDegree i = m ∧ SlotMatrixCondition ψ i X then combinedResidueWeight liftO hMinpolyEval i else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {3 * k, 3 * k + 1, 3 * k + 2})]
  · have e0 : optDegree (3 * k) = k + 1 := by unfold optDegree; omega
    have e1 : optDegree (3 * k + 1) = k + 1 := by unfold optDegree; omega
    have e2 : optDegree (3 * k + 2) = k + 1 := by unfold optDegree; omega
    have m0 : 3 * k % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have rho_inv_mul_rho : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [SlotMatrixCondition, combinedResidueWeight, orthogonalAndScalarWeight, e0, e1, e2, m0, m1, rho_inv_mul_rho, hX]
    by_cases h0 : X = 0
    · subst h0
      have : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • ψ := ⟨0, by simp⟩
      simp [this, traceAdjugatePairing]
    · simp [h0]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [ite_eq_right]
    unfold optDegree
    omega

private theorem truncated_vector_weight_bounds {ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)} {M m : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i < 3 * M, 9999 / 10000 * combinedResidueWeight liftO hMinpolyEval i ≤ (w i : ℝ) ∧
      (w i : ℝ) ≤ 10001 / 10000 * combinedResidueWeight liftO hMinpolyEval i)
    (hm : 0 < m) (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    9999 / 10000 * orthogonalAndScalarWeight liftO hMinpolyEval ψ X m ≤ (truncatedWeightedVector q ψ (3 * M) w (m, X) : ℝ) ∧
      (truncatedWeightedVector q ψ (3 * M) w (m, X) : ℝ) ≤ 10001 / 10000 * orthogonalAndScalarWeight liftO hMinpolyEval ψ X m := by
  rw [extended_weights_eq_filtered_sum ψ X hm hM hX, truncated_weighted_vector_apply, singular_orthogonal_vector_apply,
      ite_eq_right hm.ne', zero_add,
    Finset.mul_sum, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;> split_ifs
  · exact (hw i (Finset.mem_range.1 hi)).1
  · simp
  · exact (hw i (Finset.mem_range.1 hi)).2
  · simp

private theorem truncated_vector_eq_zero_above_cutoff (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (w : ℕ → ℚ)
    (hM : M < m) : truncatedWeightedVector q ψ (3 * M) w (m, X) = 0 := by
  rw [truncated_weighted_vector_apply, singular_orthogonal_vector_apply, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  have := Finset.mem_range.1 hi
  unfold optDegree
  omega

private theorem truncated_vector_zero_of_det_eq_zero (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (n : ℕ) (w : ℕ → ℚ) (hX : X.det = 0) :
    truncatedWeightedVector q ψ n w (0, X) = (if traceAdjugatePairing X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) := by
  simp [truncated_weighted_vector_apply, singular_orthogonal_vector_apply, hX, optDegree]

theorem exists_bounded_data_of_weight_approx {t : ZMod p} (ht : t ≠ 0)
    (hp : 37 ≤ p) {M₀ : ℕ} (hM : p ^ 2 ≤ M₀) {w' : ℕ → ℚ}
    (hw' : ∀ i < 3 * M₀, 9999 / 10000 * combinedResidueWeight liftO hMinpolyEval i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * combinedResidueWeight liftO hMinpolyEval i)
    (hO : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ liftO n ∧ liftO n ≤ 39 * exp (-(n : ℝ) / √p))
    (hL : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ hMinpolyEval n ∧ hMinpolyEval n ≤ 39 * exp (-(n : ℝ) / (p * √p)))
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : IsBoundedDenominatorMatrixForm F)
    (hP : HasMatrixPrincipalPart F (truncatedWeightedVector q (diagonalWithDet t) (3 * M₀) w')) :
    ∃ N₀ c F', IsAdmissibleData t N₀ M₀ c F' ∧ WeightedPrincipalPartBounds liftO hMinpolyEval t N₀ M₀ c := by
  obtain ⟨⟨-, hS⟩, A, d₀, c, hd₀, hc, hq₀⟩ := hF
  obtain ⟨d, hdEstimate, hq⟩ : ∃ d : ℕ, 10 ^ 7 ≤ d ∧ ∀ m X, ∃ z : ℤ, c m X = z / d := by
    refine ⟨10 ^ 7 * d₀, Nat.le_mul_of_pos_right _ hd₀, fun m X => ?_⟩
    obtain ⟨z, hz⟩ := hq₀ m X
    refine ⟨10 ^ 7 * z, ?_⟩
    rw [hz, Int.cast_mul, Nat.cast_mul, Int.cast_pow, Nat.cast_pow, Int.cast_ofNat, Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num)]
  have hd : 0 < d := by omega
  obtain ⟨A', c', hc', hGenCond⟩ := hP
  obtain rfl := hc.coeffs_unique hc'
  choose z hz using hq
  have hNeZero2 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hInput5 : ∀ m X, (z m X : ℂ) = d * c m X := fun m X => by rw [hz]; field_simp
  have hEvalAux : ∀ (m : ℕ) X, (z (-(m : ℤ)) X : ℚ) = d * truncatedWeightedVector q (diagonalWithDet t) (3 * M₀) w' (m, X) :=
    fun m X => by
      have := hInput5 (-(m : ℤ)) X
      rw [hGenCond] at this
      exact_mod_cast this
  have hZero : ∀ m X, c m X = 0 → z m X = 0 := fun m X h => by
    have := hInput5 m X
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcM : HasMatrixLaurentExpansion F M₀ c := hc.reduce_pole_order fun m X hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [hGenCond, truncated_vector_eq_zero_above_cutoff _ _ _ (by omega), Rat.cast_zero]
  have hDetAux4 : (diagonalWithDet t).det = t := by simp [diagonalWithDet, det_fin_two]
  have hinv : ∀ {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}, MatrixSymmetry σ → ∀ ψ m X,
      (2 * p : ℤ) * ∑ κ ∈ matrixTransporters (diagonalWithDet t) (σ ψ), z m (κ (σ X)) =
        (2 * p : ℤ) * ∑ κ ∈ matrixTransporters (diagonalWithDet t) ψ, z m (κ X) := fun hσ ψ m X => by
    rw [sum_transporters_comp hσ]
  have hApprox2 : WeightedPrincipalPartBounds liftO hMinpolyEval t (2 * p * d * (matrixTransporters (diagonalWithDet t)
      (diagonalWithDet t)).card) M₀
      fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ matrixTransporters (diagonalWithDet t) ψ, z m (κ X) := by
    intro ψ hψ m X hm hmM hX
    rw [← card_transporters_eq_card_stabilizer (ψ := ψ) (by rwa [hDetAux4]) (by rw [hDetAux4, hψ])]
    have e : ∀ κ ∈ matrixTransporters (diagonalWithDet t) ψ,
        d * (9999 / 10000 * orthogonalAndScalarWeight liftO hMinpolyEval ψ X m) ≤ (z (-(m : ℤ)) (κ X) : ℝ) ∧
        (z (-(m : ℤ)) (κ X) : ℝ) ≤ d * (10001 / 10000 * orthogonalAndScalarWeight liftO hMinpolyEval ψ X m) := fun κ hκ => by
      obtain ⟨hκ, hKappaSpec8⟩ := mem_matrix_transporters_iff.1 hκ
      have h1 : (z (-(m : ℤ)) (κ X) : ℝ) = d * (truncatedWeightedVector q (diagonalWithDet t) (3 * M₀) w' (m, κ X) : ℝ) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (hEvalAux m (κ X))
      have h2 := truncated_vector_weight_bounds (q := q) (ψ := diagonalWithDet t) (X := κ X) hw' hm hmM (by rwa [hκ.det])
      rw [← hκ.extended_weights_invariant, hKappaSpec8, h1]
      exact ⟨by gcongr; exact h2.1, by gcongr; exact h2.2⟩
    have l1 := Finset.card_nsmul_le_sum _ _ _ fun κ hκ => (e κ hκ).1
    have routing_lower_bound := Finset.sum_le_card_nsmul _ _ _ fun κ hκ => (e κ hκ).2
    rw [nsmul_eq_mul] at l1 routing_lower_bound
    have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l1 hp0],
      by linarith [mul_le_mul_of_nonneg_left routing_lower_bound hp0]⟩
  refine ⟨2 * p * d * (matrixTransporters (diagonalWithDet t) (diagonalWithDet t)).card,
    fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ matrixTransporters (diagonalWithDet t) ψ, z m (κ X),
    fun ψ X τ => 2 * p * d * ∑ κ ∈ matrixTransporters (diagonalWithDet t) ψ, F (κ X) τ,
    ⟨hdEstimate.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (card_stabilizer_pos _))), hM, fun ψ hψ => ?_⟩, hApprox2⟩
  rw [← card_transporters_eq_card_stabilizer (ψ := ψ) (by rwa [hDetAux4]) (by rw [hDetAux4, hψ])]
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX hXZero => ?_, fun m X hm hmM hX => ?_,
    fun g h m X => ?_, fun m X => ?_, fun u m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := matrixTransporters (diagonalWithDet t) ψ) fun κ _ => (hcM (κ X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := matrixTransporters (diagonalWithDet t) ψ) fun κ _ => (hcM (κ X)).1.2 τ).mul_left
      (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [hInput5, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ ∈ matrixTransporters (diagonalWithDet t) ψ, F (κ X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (traceAdjugatePairing X Y) * F (κ Y) τ) := fun κ hκ => by
      rw [hS, matrixFourierTransform, (mem_matrix_transporters_iff.1 hκ).1.fourier_sum_reindex, Finset.mul_sum]
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ _ => hZero _ _ ((hcM (κ X)).2.1 m hm), mul_zero]
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ hκ => hZero _ _
      ((hcM (κ X)).2.2 m (by rwa [(mem_matrix_transporters_iff.1 hκ).1.det])), mul_zero]
  · have e : ∀ κ ∈ matrixTransporters (diagonalWithDet t) ψ, z 0 (κ X) =
        d * (if traceAdjugatePairing X ψ = 0 then 1 else 0) := fun κ hκ => by
      obtain ⟨hκ, hKappaSpec8⟩ := mem_matrix_transporters_iff.1 hκ
      have := hEvalAux 0 (κ X)
      rw [truncated_vector_zero_of_det_eq_zero _ _ _ (by rwa [hκ.det]), ← hKappaSpec8, hκ.pair] at this
      simp only [hκ.apply_eq_zero_iff, hXZero, ↓reduceIte, add_zero] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · have h := hApprox2 ψ hψ m X hm hmM hX
    rw [← card_transporters_eq_card_stabilizer (ψ := ψ) (by rwa [hDetAux4]) (by rw [hDetAux4, hψ])] at h
    have h1 : periodExponentialWeights ψ X m / 1000 ≤ orthogonalAndScalarWeight liftO hMinpolyEval ψ X m ∧
        0 ≤ periodExponentialWeights ψ X m ∧
        orthogonalAndScalarWeight liftO hMinpolyEval ψ X m ≤ 39 * slowExponentialWeights ψ X m ∧ 0 ≤ slowExponentialWeights ψ X m := by
      unfold periodExponentialWeights orthogonalAndScalarWeight slowExponentialWeights
      refine ⟨?_, by positivity, ?_, by positivity⟩ <;> split_ifs <;>
        linarith [(hO m hm).1, (hO m hm).2, (hL m hm).1, (hL m hm).2]
    generalize (2 * p * d * (matrixTransporters (diagonalWithDet t) ψ).card : ℕ) = N at h ⊢
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    exact ⟨by linarith [h.1, mul_le_mul_of_nonneg_left h1.1 hN, mul_nonneg hN h1.2.1],
      by linarith [h.2, mul_le_mul_of_nonneg_left h1.2.2.1 hN, mul_nonneg hN h1.2.2.2]⟩
  · obtain ⟨σ, hσ, e⟩ := exists_mul_left_right_symmetry (a := g.1) (b := h.1) (by simp)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := exists_adjugate_symmetry (p := p)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := exists_mul_left_right_symmetry (a := (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (b := (u⁻¹ : GL (Fin 2) (ZMod p))) (by rw [← det_mul, Units.mul_inv, det_one])
    simpa only [e] using hinv hσ ψ m X

end ArithmeticResults
