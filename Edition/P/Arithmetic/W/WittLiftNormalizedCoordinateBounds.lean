/- Reading edition
Establishes multiplicative closure and cancellation for normalized second Witt coordinate
bounds and uses them to certify regularity of lifts.
-/

module
public import P.Arithmetic.R.RegularWittLiftComparisonBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial WittTwo
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p]

namespace WittCurveModel
variable (M : WittCurveModel p k K A) (E : α → A) (P : Place2 k K)

omit [CharP K p] in
def HasBoundedNormalizedSecondCoordinate (u : A) : Prop :=
  M.red u ≠ 0 ∧ ∀ φ : M.Lift, M.IsLocallyBoundedLift E P φ → P.1 (φ.secondCoordinate u / M.red u ^ p) ≤ WithZero.exp (p : ℤ)

variable {M E P} {u v : A}

private theorem second_coord_one (φ : M.Lift) : φ.secondCoordinate 1 = 0 := by
  have h := φ.second_coord_mul 1 1
  rw [mul_one, map_one, one_pow, one_mul] at h
  linear_combination -h

private theorem normalized_second_coord_mul (φ : M.Lift) (hu : M.red u ≠ 0) (hWitness : M.red v ≠ 0) :
    φ.secondCoordinate (u * v) / M.red (u * v) ^ p = φ.secondCoordinate u / M.red u ^ p + φ.secondCoordinate v / M.red v ^ p := by
  rw [φ.second_coord_mul, map_mul, mul_pow]
  field_simp
  ring

theorem normalized_bound_one : M.HasBoundedNormalizedSecondCoordinate E P 1 := by
  refine ⟨by simp, fun φ _ => ?_⟩
  simp [second_coord_one]

theorem HasBoundedNormalizedSecondCoordinate.mul (hu : M.HasBoundedNormalizedSecondCoordinate E P u) (hWitness : M.HasBoundedNormalizedSecondCoordinate E P v) : M.HasBoundedNormalizedSecondCoordinate E P (u * v) := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hu.1 hWitness.1, fun φ hφ => ?_⟩
  rw [normalized_second_coord_mul φ hu.1 hWitness.1]
  exact (Valuation.map_add _ _ _).trans (max_le (hu.2 φ hφ) (hWitness.2 φ hφ))

theorem HasBoundedNormalizedSecondCoordinate.pow (hu : M.HasBoundedNormalizedSecondCoordinate E P u) (n : ℕ) : M.HasBoundedNormalizedSecondCoordinate E P (u ^ n) := by
  induction n with
  | zero => simpa using normalized_bound_one
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem normalized_bound_prod {ι : Type} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, M.HasBoundedNormalizedSecondCoordinate E P (f i)) :
    M.HasBoundedNormalizedSecondCoordinate E P (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ ha hb => ha.mul hb) normalized_bound_one h

theorem HasBoundedNormalizedSecondCoordinate.of_mul_right2 (hWitness : M.HasBoundedNormalizedSecondCoordinate E P v) (h : M.HasBoundedNormalizedSecondCoordinate E P (u * v)) : M.HasBoundedNormalizedSecondCoordinate E P u := by
  have hu : M.red u ≠ 0 := fun h0 => h.1 (by rw [map_mul, h0, zero_mul])
  refine ⟨hu, fun φ hφ => ?_⟩
  have he := normalized_second_coord_mul φ hu hWitness.1
  rw [← sub_eq_iff_eq_add.2 he]
  exact (Valuation.map_sub _ _ _).trans (max_le (h.2 φ hφ) (hWitness.2 φ hφ))

omit [CharP K p] in
theorem normalized_bound_of_integral (hu : u ∈ M.regularSubalgebra2 E P) (h0 : M.red u ≠ 0) (h1 : P.ord2 (M.red u) ≤ 1) :
    M.HasBoundedNormalizedSecondCoordinate E P u := by
  refine ⟨h0, fun φ hφ => ?_⟩
  have hle := ((mem_regularSubalgebra_iff2.1 hu) φ hφ).2
  rw [map_div₀, map_pow, Place2.v_eq_sum_V P h0, div_le_iff₀ (pow_pos (zero_lt_iff.2 WithZero.exp_ne_zero) _),
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  refine hle.trans ?_
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul]
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  nlinarith

theorem normalized_bound_of_factorization {D N Z : A} {e : ℕ} (h : u * D = N * Z ^ e) (hD : D ∈ M.regularSubalgebra2 E P)
    (hD1 : P.1 (M.red D) = 1) (hN : N ∈ M.regularSubalgebra2 E P) (hN1 : P.1 (M.red N) = 1)
    (hDataZ : Z ∈ M.regularSubalgebra2 E P) (hZPos : M.red Z ≠ 0) (hOneLeZ : P.ord2 (M.red Z) ≤ 1) : M.HasBoundedNormalizedSecondCoordinate E P u := by
  have unit {w : A} (hw : w ∈ M.regularSubalgebra2 E P) (hw1 : P.1 (M.red w) = 1) : M.HasBoundedNormalizedSecondCoordinate E P w :=
    normalized_bound_of_integral hw (fun h => by simp [h] at hw1) (by simp [Place2.ord2, hw1])
  refine (unit hD hD1).of_mul_right2 ?_
  rw [h]
  exact (unit hN hN1).mul ((normalized_bound_of_integral hDataZ hZPos hOneLeZ).pow e)

omit [Fact p.Prime] [CharP K p] in
private theorem valuation_aeval_le_one2 {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    have ha : P.1 (algebraMap k K a) ≤ 1 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [P.2.2 a ha]
    exact mul_le_one' ha (pow_le_one' ht n)

theorem normalized_bound_monic_aeval_of_inv {w : A} (huw : u * w = 1) (hw : w ∈ M.regularSubalgebra2 E P) (hw1 : P.1 (M.red w) < 1)
    (hlog : M.HasBoundedNormalizedSecondCoordinate E P w) {π : (WittTwo p k)[X]} (hπ : π.Monic) : M.HasBoundedNormalizedSecondCoordinate E P (aeval u π) := by
  let : Invertible u := ⟨w, by rw [mul_comm, huw], huw⟩
  have hRevSub : aeval u π * w ^ π.natDegree = aeval w π.reverse := by
    have h := eval₂_reverse_mul_pow (algebraMap (WittTwo p k) A) u π
    rw [← aeval_def, ← aeval_def, show (⅟u : A) = w from rfl] at h
    rw [← h, mul_assoc, ← mul_pow, huw, one_pow, mul_one]
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := π.reverse)
  rw [coeff_zero_reverse, hπ.leadingCoeff, sub_eq_iff_eq_add] at hq
  have hR : aeval w π.reverse = 1 + w * aeval w q := by
    rw [hq, map_add, map_mul, aeval_X, map_one, map_one, add_comm]
  have hmem : aeval w π.reverse ∈ M.regularSubalgebra2 E P :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hw) (aeval_mem_adjoin_singleton _ _)
  have hv1 : P.1 (M.red (aeval w π.reverse)) = 1 := by
    rw [hR, map_add, map_one, map_mul]
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul, red_aeval_eq_aeval_map_first_coeff]
    calc P.1 (M.red w) * P.1 (aeval (M.red w) (q.map firstCoeff)) ≤ P.1 (M.red w) * 1 :=
          mul_le_mul_right (valuation_aeval_le_one2 hw1.le _) _
      _ < 1 := by rwa [mul_one]
  have hLogBound3 : M.HasBoundedNormalizedSecondCoordinate E P (aeval w π.reverse) :=
    normalized_bound_of_integral hmem (fun h => by simp [h] at hv1) (by simp [Place2.ord2, hv1])
  exact (hlog.pow _).of_mul_right2 (hRevSub ▸ hLogBound3)

theorem HasBoundedNormalizedSecondCoordinate.locally_bounded_of_second_coordinate_zero [IsAlgClosed k] [hasGraphSizeBound k K] (hx : IsSeparatingElement k M.base_proof) (hu : M.HasBoundedNormalizedSecondCoordinate E P u)
    (hValEq : ((P.ord2 (M.red u) : ℤ) : k) ≠ 0) (hex : ∃ φ : M.Lift, M.IsLocallyBoundedLift E P φ) {ψ : M.Lift}
    (hψ : ψ.secondCoordinate u = 0) : M.IsLocallyBoundedLift E P ψ := by
  obtain ⟨φ, hφ⟩ := hex
  have hd := valuation_deriv_eq_of_order_ne_zero hx P hValEq
  have hNz2 : P.1 (M.red u) ≠ 0 := by simpa using hu.1
  refine hφ.regular_of_vanishing_and_bound hx (u := u) (fun h => ?_) ?_ hψ
  · rw [h, map_zero, eq_comm, mul_eq_zero] at hd
    exact hd.elim hNz2 WithZero.exp_ne_zero
  · have hl := hu.2 φ hφ
    rw [map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 hNz2) _)] at hl
    refine hl.trans (le_of_eq ?_)
    rw [hd, mul_pow, mul_comm (WithZero.exp (p : ℤ)), mul_assoc, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 2
    simp only [nsmul_eq_mul]
    ring

end WittCurveModel
end ArithmeticCore.FrobeniusProjectiveFiltration
