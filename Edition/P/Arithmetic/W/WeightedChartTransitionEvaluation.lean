/- Reading edition
Evaluates homogenized chart substitutions and derives the target equation, invertibility
of its derivative and a common unit relating weighted coordinate numerators across charts.
-/

module
public import P.Arithmetic.C.ChartAndBranchPolynomialNaturality

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {σ : RectangleRepresentation} {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : σ.Γ → R[X][Y]}
  {N : σ.coefficientSpace → R[X][Y]} {c : σ.Γ} {X₀ Y₀ u v : S}

namespace RectangleRepresentation

private theorem aeval_aeval_eq_zero_of_dvd {A B : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B) :
    aevalAeval X₀ Y₀ B = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, h0, zero_mul]

private theorem aeval_aeval_eq_of_dvd_sub {A B B' : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B - B') :
    aevalAeval X₀ Y₀ B = aevalAeval X₀ Y₀ B' :=
  sub_eq_zero.mp (by rw [← map_sub]; exact aeval_aeval_eq_zero_of_dvd h0 h)

theorem aeval_aeval_homogenized_substitution (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (hWitness : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2))) {d : ℕ} {q : R[X][Y]}
    (hq : TotalDegreeLE d q) :
    aevalAeval X₀ Y₀ (σ.evalHomogenizedNumerator N c d q) = aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ d * aevalAeval u v q := by
  rw [evalHomogenizedNumerator, map_homogeneous_eval2, ← hu, ← hWitness, hq.homogeneous_eval_scaled]

theorem exists_transition_scale (h0 : aevalAeval X₀ Y₀ (G σ.baseChart) = 0)
    (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (hWitness : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)))) (hp : IsUnit (aevalAeval X₀ Y₀ (σ.homogenizedDerivative G N c))) :
    ∃ κ : S, κ * (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.chartDegree2 + 2) *
          aevalAeval X₀ Y₀ (σ.homogenizedDerivative G N c) ^ σ.chartDegree2) =
        aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.chartDegree2 ^ 2 * (aevalAeval X₀ Y₀ (σ.chartTransitionOperator G N c) *
          aevalAeval X₀ Y₀ (derivative (G σ.baseChart)) ^ (σ.chartDegree2 - 1)) ∧
      ∀ (k : ℕ) (q q' : R[X][Y]), TotalDegreeLE (k * σ.chartDegree2 ^ 2) q' → σ.IsChartTransition G N c k q q' →
        aevalAeval X₀ Y₀ q = aevalAeval u v q' * κ ^ k := by
  have hD : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.chartDegree2 + 2) *
      aevalAeval X₀ Y₀ (σ.homogenizedDerivative G N c) ^ σ.chartDegree2) := (hd.pow _).mul (hp.pow _)
  refine ⟨aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.chartDegree2 ^ 2 * (aevalAeval X₀ Y₀ (σ.chartTransitionOperator G N c) *
      aevalAeval X₀ Y₀ (derivative (G σ.baseChart)) ^ (σ.chartDegree2 - 1)) * Ring.inverse
      (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.chartDegree2 + 2) * aevalAeval X₀ Y₀ (σ.homogenizedDerivative G N c) ^ σ.chartDegree2),
    by rw [mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one], fun k q q' hq' hT => ?_⟩
  have h := aeval_aeval_eq_of_dvd_sub h0 hT
  simp only [map_mul, map_pow] at h
  rw [aeval_aeval_homogenized_substitution hu hWitness hq'] at h
  refine (hD.pow k).mul_right_cancel ?_
  rw [h, mul_assoc (aevalAeval u v q'), ← mul_pow, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hD,
    mul_one]
  ring

theorem Core.chart_transition_evaluation {x : σ.ChartParameterIndex → R} (h : Core x) (h0 : aevalAeval X₀ Y₀ (baseEquation x) = 0)
    (hu : u * aevalAeval X₀ Y₀ (baseNumerator x (σ.s c 0)) = aevalAeval X₀ Y₀ (baseNumerator x (σ.s c 1)))
    (hWitness : v * aevalAeval X₀ Y₀ (baseNumerator x (σ.s c 0)) = aevalAeval X₀ Y₀ (baseNumerator x (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (baseNumerator x (σ.s c 0))))
    (hp : IsUnit (aevalAeval X₀ Y₀ (σ.homogenizedDerivative (equation2 x) (baseNumerator x) c))) :
    aevalAeval u v (equation2 x c) = 0 ∧ IsUnit (aevalAeval u v (derivative (equation2 x c))) ∧
      aevalAeval u v (chartNumerator x c (σ.s c 0)) * aevalAeval u v (unitWitness x c) =
        aevalAeval u v (derivative (equation2 x c)) ^ (4 * σ.chartDegree2 + 1) ∧
      ∃ κ : S, IsUnit κ ∧ ∀ s, aevalAeval X₀ Y₀ (baseNumerator x s) = aevalAeval u v (chartNumerator x c s) * κ ^ σ.wt s := by
  have hq := (totalDegreeLE_equation x c).derivative2
  have heq : aevalAeval u v (equation2 x c) = 0 := by
    have h1 := aeval_aeval_eq_zero_of_dvd h0 (h.eqn c)
    rw [aeval_aeval_homogenized_substitution hu hWitness (totalDegreeLE_equation x c)] at h1
    exact (hd.pow _).mul_left_cancel (h1.trans (mul_zero _).symm)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [homogenizedDerivative, aeval_aeval_homogenized_substitution hu hWitness hq] at hp
    exact isUnit_of_mul_isUnit_right hp
  · have h1 := aeval_aeval_eq_of_dvd_sub (X₀ := u) (Y₀ := v) heq (h.unit c)
    simpa only [map_mul, map_pow] using h1
  · obtain ⟨κ, -, hκ⟩ := exists_transition_scale (G := equation2 x) (N := baseNumerator x) h0 hu hWitness hd hp
    have ht := fun s => hκ (σ.wt s) (baseNumerator x s) (chartNumerator x c s) (totalDegreeLE_coordinateNumerator x c s)
        (h.transition c s)
    refine ⟨κ, ?_, ht⟩
    have h1 := ht (σ.s c 0)
    rw [h1, σ.sectionWeight c 0] at hd
    exact (isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_right hd)

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
