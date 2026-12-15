/- Reading edition
Computes polynomial evaluation on dual numbers using partial derivatives and constructs a
coordinate-preserving equivalence between two point descriptions under the chart
hypotheses.
-/

module
public import P.Consequences.U.UniversalPairsOfChartPoints

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial TrivSqZeroExt

namespace CotangentRealizationReduction
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)
  {L : Type} [Field L] [Algebra k L]

theorem aeval_smul_of_homogeneous {R : Type} [CommRing R] [Algebra k R] {φ : MvPolynomial (Fin (r + 1)) k}
    {n : ℕ} (h : φ.IsHomogeneous n) (c : R) (x : Fin (r + 1) → R) : aeval (c • x) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := h (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdeg
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem aeval_dual_number_eq_sum {R : Type} [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p =
      inl (aeval x p) + inr (∑ l, y l * aeval x (pderiv l p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, add_comm]

theorem has_const_smul {P : T.CoordinateFamily L} {x : Fin (r + 1) → L} (h : T.Has2 P x) {u : L} (hu : u ≠ 0) : T.Has2 P (u • x) := by
  obtain ⟨j, hj, hP⟩ := h
  refine ⟨j, by simp [hj, hu], ?_⟩
  convert hP using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem has_of_chart_coordinates {P : T.CoordinateFamily L} {j : Fin (r + 1)} {v : Fin (r + 1) → L} (h : T.FieldInequalityAt P j v) : T.Has2 P v := by
  simpa using PolynomialSubtractionLawExistence.has_smul_of_chart_rep T h one_ne_zero

theorem exists_smul_of_has_coordinates {P : T.CoordinateFamily L} {x y : Fin (r + 1) → L} (hx : T.Has2 P x) (hy : T.Has2 P y) :
    ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨j, hj, hjSpec7⟩ := hx
  obtain ⟨i, hi, hPi⟩ := hy
  have h := T.compatible3 hjSpec7 hPi
  have hxi : x i ≠ 0 := by
    intro h0
    have := congrFun h j
    simp [h0, hj] at this
  refine ⟨y i / x i, div_ne_zero hi hxi, ?_⟩
  ext l
  have hl := congrFun h l
  simp only [Pi.smul_apply, smul_eq_mul] at hl ⊢
  rw [show x l = x j * ((x j)⁻¹ * x l) by field_simp, hl]
  field_simp

theorem eq_of_common_coordinates {P Q : T.CoordinateFamily L} {x : Fin (r + 1) → L} (hP : T.Has2 P x) (hQ : T.Has2 Q x) : P = Q := by
  obtain ⟨j, hj, hjSpec7⟩ := hP
  exact T.ext hjSpec7 (PolynomialSubtractionLawExistence.chart_rep_of_normalize T hQ (T.chartOf2 hjSpec7) hj)

variable {ω : importedLogForms ρ}

theorem exists_point_of_bounded (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.CoordinateFamily L) :
    ∃ (P' : ω.RationalPoint2 L) (x : Fin (r + 1) → L), P'.Has2 x ∧ T.Has2 P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.pointLift hx
  obtain ⟨P', hP'⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ h1.2 ⟨j, hΛ j, by simp [h1.1]⟩
  exact ⟨P', x, hP', has_of_chart_coordinates T hx⟩

def toRationalPoint2 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.CoordinateFamily L) : ω.RationalPoint2 L :=
  (exists_point_of_bounded T hρ hΛ P).choose

theorem to_points_has_iff (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.CoordinateFamily L) (x : Fin (r + 1) → L) :
    (toRationalPoint2 T hρ hΛ P).Has2 x ↔ T.Has2 P x := by
  obtain ⟨x₀, h1, h2⟩ := (exists_point_of_bounded T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul h1 h
    exact has_const_smul T h2 hu
  · obtain ⟨u, hu, rfl⟩ := exists_smul_of_has_coordinates T h2 h
    exact h1.smul hu

theorem to_points_bijective (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.degreeBound30 j) :
    Function.Bijective (toRationalPoint2 (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (exists_point_of_bounded T hρ hΛ P).choose_spec
    have h3 : (toRationalPoint2 T hρ hΛ Q).Has2 x := hPQ ▸ h1
    exact eq_of_common_coordinates T h2 ((to_points_has_iff T hρ hΛ Q x).mp h3)
  · have hrep := importedLogForms.RationalPoint2.has_rep P'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrep.ne_zero_of_ne_zero
    have hj' : P'.1.rep j ≠ 0 := hj
    have hWitness := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution (hT j) (by simp [hj']) (hWitness.satisfies_equations hρ)
    refine ⟨P, importedLogForms.RationalPoint2.Has2.ext ((to_points_has_iff T hρ hΛ P _).mpr (has_of_chart_coordinates T hP)) hWitness⟩

def pointsEquiv (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.degreeBound30 j) : T.CoordinateFamily L ≃ ω.RationalPoint2 L :=
  Equiv.ofBijective _ (to_points_bijective T hρ hΛ hT)

theorem change_point_equiv_has_iff (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.degreeBound30 j) (P : T.CoordinateFamily L)
    (x : Fin (r + 1) → L) : (pointsEquiv T hρ hΛ hT P).Has2 x ↔ T.Has2 P x :=
  to_points_has_iff T hρ hΛ P x

end CotangentRealizationReduction
end ArithmeticResults.LogCotangent2
