/- Reading edition
Writes the ambiguity function as a quadratic form, uses character orthogonality and the
Weil representation covariance to bound p times squared matrix coefficients by a sum over
ambiguity values.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticResults

open Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma scaledAddChar_add (s t : ZMod p) : scaledAddChar (s + t) = scaledAddChar s * scaledAddChar t := by
  simp only [scaledAddChar, mul_add, AddChar.map_add_eq_mul]

private lemma scaledAddChar_mul_rearrange {c : ℂ} {s t s' t' : ZMod p} (h : s + t = s' + t') :
    scaledAddChar s * (c * scaledAddChar t) = c * scaledAddChar s' * scaledAddChar t' := by
  rw [mul_left_comm, mul_assoc, ← scaledAddChar_add, ← scaledAddChar_add, h]

private noncomputable def ambiguityMatrix (a b : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun x y => if y = x + a then scaledAddChar (-(2 * x + a) * b) else 0

private lemma ambiguity_eq_dot_matrix (φ : ZMod p → ℂ) (a b : ZMod p) :
    ambiguityFunction φ a b = star φ ⬝ᵥ (ambiguityMatrix a b *ᵥ φ) := by
  simp only [ambiguityFunction, dotProduct, mulVec, ambiguityMatrix, Pi.star_apply, RCLike.star_def, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma sum_scaledAddChar_orthogonal (hp : 5 ≤ p) (a x y : ZMod p) :
    ∑ b : ZMod p, scaledAddChar (-(2 * x + a) * b) * starRingEnd ℂ (scaledAddChar (-(2 * y + a) * b)) =
      if x = y then (p : ℂ) else 0 := by
  have hp' : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h2p
    omega
  have hLarge2 : (48 : ZMod p) ≠ 0 := by
    intro h
    have hpDvd4 : p ∣ 2 ^ 4 * 3 := (ZMod.natCast_eq_zero_iff _ p).1 (by exact_mod_cast h)
    rcases (Nat.Prime.dvd_mul hp').1 hpDvd4 with h' | h'
    · have := Nat.le_of_dvd (by norm_num) (hp'.dvd_of_dvd_pow h')
      omega
    · have := Nat.le_of_dvd (by norm_num) h'
      omega
  have hPointwise : ∀ b : ZMod p, (48 : ZMod p)⁻¹ * (-(2 * x + a) * b) + -((48 : ZMod p)⁻¹ * (-(2 * y + a) * b)) =
      b * ((48 : ZMod p)⁻¹ * 2 * (y - x)) := fun b => by ring
  simp only [scaledAddChar, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, hPointwise]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hNonzero : (48 : ZMod p)⁻¹ * 2 * (y - x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero hLarge2) h2) (sub_ne_zero.2 (Ne.symm hxy))
    simp [hNonzero, hxy]

private lemma sum_ambiguity_mul_conj (hp : 5 ≤ p) (u w : ZMod p → ℂ) :
    ∑ v : Fin 2 → ZMod p, ambiguityFunction u (v 1) (v 0) * starRingEnd ℂ (ambiguityFunction w (v 1) (v 0)) =
      (p : ℂ) * ((star w ⬝ᵥ u) * starRingEnd ℂ (star w ⬝ᵥ u)) := by
  have hExp : ∀ a b, ambiguityFunction u a b * starRingEnd ℂ (ambiguityFunction w a b) = ∑ x, ∑ y,
      (u (x + a) * starRingEnd ℂ (u x) * (starRingEnd ℂ (w (y + a)) * w y)) *
        (scaledAddChar (-(2 * x + a) * b) * starRingEnd ℂ (scaledAddChar (-(2 * y + a) * b))) := by
    intro a b
    simp only [ambiguityFunction, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [← (piFinTwoEquiv fun _ => ZMod p).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, hExp]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
      (u (x + a) * starRingEnd ℂ (u x) * (starRingEnd ℂ (w (y + a)) * w y)) *
        (scaledAddChar (-(2 * x + a) * b) * starRingEnd ℂ (scaledAddChar (-(2 * y + a) * b))) =
      ∑ x : ZMod p, u (x + a) * starRingEnd ℂ (w (x + a)) * (starRingEnd ℂ (u x) * w x * p) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_scaledAddChar_orthogonal hp, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  simp only [hinner]
  rw [Finset.sum_comm]
  have hshift : ∀ x : ZMod p, ∑ a : ZMod p, u (x + a) * starRingEnd ℂ (w (x + a)) *
      (starRingEnd ℂ (u x) * w x * p) = ∑ z : ZMod p, u z * starRingEnd ℂ (w z) *
      (starRingEnd ℂ (u x) * w x * p) :=
    fun x => Equiv.sum_comp (Equiv.addLeft x) fun z => u z * starRingEnd ℂ (w z) *
      (starRingEnd ℂ (u x) * w x * p)
  simp only [hshift, dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma ambiguityMatrix_weil_commute {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ)
    (g : SL(2, ZMod p)) (a b : ZMod p) :
    ambiguityMatrix (g 1 0 * b + g 1 1 * a) (g 0 0 * b + g 0 1 * a) * ρ g = ρ g * ambiguityMatrix a b := by
  have hDetAux4 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  ext x z
  simp only [mul_apply, ambiguityMatrix, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (z - a) (fun y _ hy => ite_eq_right fun h => hy (eq_sub_of_add_eq h.symm))
    (by simp), ite_eq_left (by ring)]
  by_cases hγ : g 1 0 = 0
  · obtain ⟨c, -, hc⟩ := hρ.2.2.2 g hγ
    rw [hc, hc]
    simp only [hγ, zero_mul, zero_add, mul_zero, sub_zero] at hDetAux4 ⊢
    by_cases h1 : z - a = g 0 0 * x
    · rw [ite_eq_left (by linear_combination h1 - a * hDetAux4), ite_eq_left h1]
      refine scaledAddChar_mul_rearrange ?_
      linear_combination (2 * g 0 1 * a * x - a * b + g 0 1 * g 1 1 * a ^ 2) * hDetAux4 + 2 * b * h1
    · rw [ite_eq_right (fun h => h1 (by linear_combination h + a * hDetAux4)), ite_eq_right h1]
      simp
  · obtain ⟨c, hc⟩ := hρ.2.2.1 g hγ
    rw [hc, hc]
    refine scaledAddChar_mul_rearrange ?_
    field_simp
    linear_combination (2 * x * a + (g 1 0 * b + g 1 1 * a) * a) * hDetAux4

private lemma ambiguity_weil_invariant {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ)
    (g : SL(2, ZMod p)) (φ : ZMod p → ℂ) (v : Fin 2 → ZMod p) :
    ambiguityFunction (ρ g *ᵥ φ) ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) = ambiguityFunction φ (v 1) (v 0) := by
  have hWitness : ∀ i, (g.1 *ᵥ v) i = g i 0 * v 0 + g i 1 * v 1 := fun i => by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hunit : (ρ g)ᴴ * ρ g = 1 := mul_eq_one_comm.mp (hρ.1 g)
  rw [ambiguity_eq_dot_matrix, ambiguity_eq_dot_matrix, hWitness, hWitness, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ambiguityMatrix_weil_commute hρ, ← Matrix.mul_assoc, hunit,
    Matrix.one_mul]

private lemma mulVec_mulVec_of_mul_eq_one (h k : SL(2, ZMod p)) (hk : h * k = 1) (v : Fin 2 → ZMod p) :
    h.1 *ᵥ (k.1 *ᵥ v) = v := by
  simpa [← mulVec_mulVec] using congrArg (fun M : SL(2, ZMod p) => M.1 *ᵥ v) hk

theorem matrix_coefficient_ambiguity_bound : MatrixCoefficientAmbiguityBound := by
  intro p _ ρ hp hρ g φ φ'
  let e : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) :=
    { toFun := fun v => g.1 *ᵥ v
      invFun := fun v => (g⁻¹).1 *ᵥ v
      left_inv := fun v => by simpa using mulVec_mulVec_of_mul_eq_one g⁻¹ g (inv_mul_cancel g) v
      right_inv := fun v => by simpa using mulVec_mulVec_of_mul_eq_one g g⁻¹ (mul_inv_cancel g) v }
  have hsum := sum_ambiguity_mul_conj hp (ρ g *ᵥ φ) φ'
  have hleft : (p : ℝ) * ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ^ 2 = ‖∑ v : Fin 2 → ZMod p,
      ambiguityFunction (ρ g *ᵥ φ) (v 1) (v 0) * starRingEnd ℂ (ambiguityFunction φ' (v 1) (v 0))‖ := by
    rw [hsum, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_natCast]
    norm_cast
    rw [Real.norm_of_nonneg (by positivity)]
  rw [hleft]
  calc _ ≤ ∑ v : Fin 2 → ZMod p,
        ‖ambiguityFunction (ρ g *ᵥ φ) (v 1) (v 0) * starRingEnd ℂ (ambiguityFunction φ' (v 1) (v 0))‖ := norm_sum_le _ _
    _ = ∑ v : Fin 2 → ZMod p, ‖ambiguityFunction (ρ g *ᵥ φ) (v 1) (v 0)‖ * ‖ambiguityFunction φ' (v 1) (v 0)‖ := by
        simp only [norm_mul, RCLike.norm_conj]
    _ = ∑ v : Fin 2 → ZMod p, ‖ambiguityFunction (ρ g *ᵥ φ) ((e v) 1) ((e v) 0)‖ * ‖ambiguityFunction φ' ((e v) 1) ((e v) 0)‖ :=
        (Equiv.sum_comp e (fun w => ‖ambiguityFunction (ρ g *ᵥ φ) (w 1) (w 0)‖ * ‖ambiguityFunction φ' (w 1) (w 0)‖)).symm
    _ = _ := by simp only [e, Equiv.coe_fn_mk, ambiguity_weil_invariant hρ]

end ArithmeticResults
