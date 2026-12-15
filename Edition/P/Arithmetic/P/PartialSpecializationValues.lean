/- Reading edition
Develops partial specializations given by a subring with a ring map, proving value rules
for zero, sums, products, inverses, pullbacks, polynomial evaluation, and preservation of
polynomial relations.
-/

import P.Arithmetic.H.HeightBoundReductionChain

noncomputable section

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.PartialSpecialization

open ArithmeticCore.V

variable {K F : Type} [Field K] [Field F]

theorem val_eq_map_of_mem (z : RationalPoint2 K F) {y : K} (hy : y ∈ z.A) : z.val y = z.φ ⟨y, hy⟩ := by
  simp [RationalPoint2.val, hy]

theorem val_eq_zero_of_not_mem3 (z : RationalPoint2 K F) {y : K} (hy : y ∉ z.A) : z.val y = 0 := by
  simp [RationalPoint2.val, hy]

theorem mem_and_val_mul (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_map_of_mem z ha, val_eq_map_of_mem z hb, val_eq_map_of_mem z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem mem_and_val_add (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_map_of_mem z ha, val_eq_map_of_mem z hb, val_eq_map_of_mem z (z.A.add_mem ha hb), ← map_add]
  rfl

theorem val_one2 (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_eq_map_of_mem z z.A.one_mem, ← map_one z.φ]
  rfl

theorem val_ne_zero_of_inv_mem (z : RationalPoint2 K F) {a : K} (h0 : a ≠ 0) (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  intro h
  have := mem_and_val_mul z ha ha'
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

def pull {K₀ : Type} [Field K₀] (ι : K₀ →+* K) (z : RationalPoint2 K F) : RationalPoint2 K₀ F :=
  ⟨z.A.comap ι, z.φ.comp (ι.restrict (z.A.comap ι) z.A fun _ h => h)⟩

theorem pull_val {K₀ : Type} [Field K₀] (ι : K₀ →+* K) (z : RationalPoint2 K F) (y : K₀) :
    (pull ι z).val y = z.val (ι y) := by
  by_cases hy : ι y ∈ z.A
  · rw [val_eq_map_of_mem _ (show y ∈ (pull ι z).A from hy), val_eq_map_of_mem z hy]
    rfl
  · rw [val_eq_zero_of_not_mem3 _ (show y ∉ (pull ι z).A from hy), val_eq_zero_of_not_mem3 z hy]

theorem mem_and_val_aeval_rat2 [CharZero K] [CharZero F] (z : RationalPoint2 K F) (hq : ∀ q : ℚ, (q : K) ∈ z.A ∧ z.val q = q)
    {σ : Type} (y : σ → K) (hy : ∀ i, y i ∈ z.A) (R : MvPolynomial σ ℚ) :
    MvPolynomial.aeval y R ∈ z.A ∧
      z.val (MvPolynomial.aeval y R) = MvPolynomial.aeval (fun i => z.val (y i)) R := by
  induction R using MvPolynomial.induction_on with
  | C q => simpa using hq q
  | add p r hp hr =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hr.1, by rw [mem_and_val_add z hp.1 hr.1, hp.2, hr.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hy i), by rw [mem_and_val_mul z hp.1 (hy i), hp.2]⟩

theorem val_preserves_poly_relation (z : RationalPoint2 K F) {N : ℕ} (c : Fin N → K) (x : K) (hc : ∀ j, c j ∈ z.A) (hx : x ∈ z.A)
    (h : ∑ j, c j * x ^ (j : ℕ) = 0) : ∑ j, z.val (c j) * z.val x ^ (j : ℕ) = 0 := by
  have h' : (∑ j, (⟨c j, hc j⟩ : z.A) * ⟨x, hx⟩ ^ (j : ℕ)) = 0 := Subtype.ext (by simpa using h)
  have := congrArg z.φ h'
  simp only [map_sum, map_mul, map_pow, map_zero] at this
  simpa only [val_eq_map_of_mem z (hc _), val_eq_map_of_mem z hx] using this

theorem exists_aeval_polynomial_relation {K₀ : Type} [Field K₀] [CharZero K₀] {n : ℕ} {τ₀ : Fin n → K₀}
    (hτ : IsTranscendenceBasis ℚ τ₀) {g : Fin n → K₀} (hg : AlgebraicIndependent ℚ g) (x : K₀) :
    ∃ (N : ℕ) (R : Fin (N + 2) → MvPolynomial (Fin n) ℚ), MvPolynomial.aeval g (R (Fin.last _)) ≠ 0 ∧
      ∑ j, MvPolynomial.aeval g (R j) * x ^ (j : ℕ) = 0 := by
  have hb : IsTranscendenceBasis ℚ g :=
    hg.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← hτ.cardinalMk_eq_trdeg])
  have := hb.isAlgebraic
  obtain ⟨q, hqPos2, hEvalQ2⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin ℚ (Set.range g)) x
  have hdeg : 0 < q.natDegree :=
    Polynomial.natDegree_pos_of_aeval_root hqPos2 hEvalQ2 fun a ha => Subtype.ext (by simpa using ha)
  obtain ⟨N, hN⟩ : ∃ N, q.natDegree = N + 1 := ⟨q.natDegree - 1, by omega⟩
  have hmem : ∀ j : Fin (N + 2), ∃ R : MvPolynomial (Fin n) ℚ, MvPolynomial.aeval g R = (q.coeff j : K₀) := fun j => by
    have h2 : ((q.coeff j : Algebra.adjoin ℚ (Set.range g)) : K₀) ∈ (MvPolynomial.aeval (R := ℚ) g).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval ℚ g]
      exact (q.coeff j).2
    obtain ⟨R, hR⟩ := h2
    exact ⟨R, hR⟩
  choose R hR using hmem
  refine ⟨N, R, ?_, ?_⟩
  · rw [hR]
    have : q.coeff (N + 1) ≠ 0 := by
      rw [← hN]
      exact Polynomial.leadingCoeff_ne_zero.mpr hqPos2
    simpa using this
  · rw [Polynomial.aeval_eq_sum_range, hN] at hEvalQ2
    rw [← hEvalQ2, Finset.sum_range (fun i => q.coeff i • x ^ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR, Algebra.smul_def]
    rfl

end ArithmeticCore.ImportedLogarithmicSpecialAck.PartialSpecialization
