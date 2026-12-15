/- Reading edition
Partitions polynomial coordinates into residue classes and uses multiplication matrix
formulas to show that pullback preserves shift stability and Frobenius pullback preserves
saturation.
-/

module

public import P.Auxiliary.P.PolynomialMatricesAndSaturation

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialTruncation
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} {q : ℕ}

abbrev residueCount (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem lt_residue_count_iff {r : ℕ} (hr : r < q) {e j : ℕ} : j < residueCount q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem residue_count_add_modulus {r : ℕ} (hr : r < q) (e : ℕ) : residueCount q r (e + q) = residueCount q r e + 1 := by
  rw [residueCount, residueCount, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem residue_count_mul {r : ℕ} (hr : r < q) (m : ℕ) : residueCount q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (lt_residue_count_iff hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def stepIndex (e : ℕ) (r : Fin q) (j : Fin (residueCount q r e)) : Fin e := ⟨q * j + r, (lt_residue_count_iff r.2).1 j.2⟩

theorem step_index_bijective (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (residueCount q r e) => stepIndex e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (lt_residue_count_iff (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem sum_residue_count (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, residueCount q r e = e := by
  simpa using Fintype.card_of_bijective (step_index_bijective hq e)

theorem residue_count_succ_cases (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → residueCount q r e = e / q ∧ residueCount q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → residueCount q r (e + 1) = residueCount q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (lt_residue_count_iff (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [lt_residue_count_iff r.2, lt_residue_count_iff r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem pull_eq_reindexed_stack (a : StructuralData M) (e : ℕ) : a.pull q e = blockProduct (stepIndex e) fun r : Fin q =>
    a (residueCount q r e) := by
  refine iInf_congr fun r => congrArg (comap2 · _) ?_
  ext j i
  simp [representativeOrZero, selectionMatrix, stepIndex, Fin.ext_iff]

theorem dimension_pull (hq : 0 < q) (a : StructuralData M) (e : ℕ) : size2 (a.pull q e) = ∑ r : Fin q,
    size2 (a (residueCount q r e)) := by
  rw [pull_eq_reindexed_stack, dim_blockProduct_eq_sum (step_index_bijective hq e)]

theorem map_pull_le_of_submatrix (hq : 0 < q) {a a' : StructuralData M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (residueCount q r e)).map (t.submatrix (stepIndex e' r') (stepIndex e r)) ≤ a' (residueCount q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pull_eq_reindexed_stack, pull_eq_reindexed_stack]
  exact map_le_blockProduct _ fun r' => map_blockProduct_le (step_index_bijective hq e) (h r')

theorem coeff_mul_expand {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu hWitness => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, hWitness]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']

theorem coeff_matrix_mul_expand_submatrix {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (sigmaMatrices f n).submatrix (stepIndex n r) id = P.coeff r • sigmaMatrices u (residueCount q r n) := by
  ext i j
  exact (congrArg (coeff · _) (h j)).trans (coeff_mul_expand hP (u j) i r.2)

theorem mult_matrix_X_pow_submatrix (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (multMatrix (X ^ k : K[X]) e e').submatrix (stepIndex e' r') (stepIndex e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • multMatrix (X ^ ((k + r) / q)) (residueCount q r e) (residueCount q r' e') := by
  refine coeff_matrix_mul_expand_submatrix (f := fun j => X ^ k * X ^ (stepIndex e r j : ℕ))
      (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [stepIndex, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem mult_matrix_expand_submatrix (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (multMatrix (expand K q u) e e').submatrix (stepIndex e' r') (stepIndex e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • multMatrix u (residueCount q r e) (residueCount q r' e') := by
  refine coeff_matrix_mul_expand_submatrix (f := fun j => expand K q u * X ^ (stepIndex e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [stepIndex, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : StructuralData M}

theorem map_pull_X_pow_le (hq : 0 < q) (h : a.IsShiftStable) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (multMatrix (X ^ k) e e') ≤ a.pull q e' := by
  refine map_pull_le_of_submatrix hq fun r' r => ?_
  rw [mult_matrix_X_pow_submatrix hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine map_poly_le_of_stable h fun j hj => (lt_residue_count_iff r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [lt_residue_count_iff r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, map_zero2]
    exact bot_le

theorem is_shift_stable_pull (hq : 0 < q) (h : a.IsShiftStable) : (a.pull q).IsShiftStable := fun α β e => by
  have : shiftMatrix α β e = α • multMatrix (X ^ 1) e (e + 1) + β • multMatrix (X ^ 0) e (e + 1) := by
    ext i j
    simp [shiftMatrix_eq_multMatrix, multMatrix, add_mul, mul_assoc]
  rw [this]
  exact (map_add_le_sup _ _ _).trans (sup_le
    ((map_smul_matrix_le _ _ _).trans (map_pull_X_pow_le hq h (by omega)))
    ((map_smul_matrix_le _ _ _).trans (map_pull_X_pow_le hq h (by omega))))

theorem comap_pull_expand_le (hq : 0 < q) {u : K[X]} (h : ExactPolynomialComap a u 1) (e : ℕ) :
    (a.pull q (e + q)).comap2 (multMatrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [pull_eq_reindexed_stack] at hx ⊢
  refine (mem_blockProduct _).2 fun r => ?_
  rw [← h.comap_eq _ _ (residue_count_add_modulus r.2 e)]
  have hr : act2 M.W ((multMatrix (expand K q u) e (e + q)).submatrix (stepIndex _ r) id) x ∈ (a _).1 :=
    (mem_blockProduct _).1 (mem_comap2.1 hx) r
  rw [arithmeticAction_eq_sum_blocks (step_index_bijective hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [mult_matrix_expand_submatrix] using hr
  · simp [mult_matrix_expand_submatrix, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem linear_pow_eq_expand_frobenius (Λ : FrobeniusData K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.action_eq_iff_eventually, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.action_eq_iff_eventually, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem frobenius_pair_ne_zero (Λ : FrobeniusData K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem is_saturated_pull (Λ : FrobeniusData K) (h : a.IsSaturated2) : (a.pull Λ.q).IsSaturated2 := fun α β e h₀ => by
  have hmul := is_shift_stable_pull Λ.q_pos (stable_of_isSaturated h)
  refine le_antisymm ?_ (map_le_iff_le_comap2.1 (hmul α β e))
  refine le_trans ?_ (comap_pull_expand_le Λ.q_pos (ExactPolynomialComap.ratio_scalar_descends h (frobenius_pair_ne_zero Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := natDegree_linear_le_one α β
  rw [← linear_pow_eq_expand_frobenius, ← pow_sub_one_mul hq.ne', ← mulMatrix_mul_mulMatrix _ (e' :=
      e + 1) (by omega), ← comap_comap2, shiftMatrix_eq_multMatrix]
  refine comap_mono2 _ (map_le_iff_le_comap2.1 (map_poly_le_of_stable hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end PolynomialTruncation
end LocalModels
end AuxiliaryTheory
