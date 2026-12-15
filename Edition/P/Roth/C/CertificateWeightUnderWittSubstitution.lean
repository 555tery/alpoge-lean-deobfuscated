/- Reading edition
Computes the real weights of lower Witt coordinates and the shifted auxiliary variable to
show that substitution sends weight E to weight at most E/p.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem real_weighted_homogeneous_sum {σ R ι : Type} [CommSemiring R] {w : σ → ℝ} {m : ℝ} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨i, hi, hTermNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact h i hi hTermNe

theorem is_weighted_homogeneous_sub3 {σ R : Type} [CommRing R] {w : σ → ℝ} {m : ℝ} {φ ψ : MvPolynomial σ R}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  intro d hd
  rw [MvPolynomial.coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact hψ hd
  · exact hφ h

theorem real_homogeneous_of_weight_eq {σ R : Type} [CommSemiring R] {w : σ → ℝ} {m m' : ℝ}
    {φ : MvPolynomial σ R} (h : φ.IsWeightedHomogeneous w m) (e : m = m') : φ.IsWeightedHomogeneous w m' :=
  e ▸ h

theorem real_weight_eq_cast (a b : ℕ) (i : Fin 2) : realWeights a b i = (ArithmeticCore.Roth2.wt a b i : ℝ) := by
  fin_cases i <;> simp [realWeights, ArithmeticCore.Roth2.wt]

theorem lower_coordinate_weight_eq (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    realWeights a b i * coordWeight p (depthTwoCoordIdx i 0) = (ArithmeticCore.Roth2.wt a b i : ℝ) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : coordWeight p (depthTwoCoordIdx i 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
  rw [hd, zero_add, pow_one, real_weight_eq_cast]
  field_simp <;> ring

theorem upper_coordinate_weight_eq (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    realWeights a b i * coordWeight p (depthTwoCoordIdx i 1) = (ArithmeticCore.Roth2.wt a b i : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : coordWeight p (depthTwoCoordIdx i 1) = (p : ℝ) ^ 2 / (p : ℝ) ^ 2 := rfl
  rw [hd, div_self (pow_ne_zero 2 hp), mul_one, real_weight_eq_cast]

theorem weight_map_lower_coordinates (p : ℕ) [Fact p.Prime] (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) (m.mapDomain fun i => depthTwoCoordIdx i 0) =
      (Finsupp.weight (ArithmeticCore.Roth2.wt a b) m : ℝ) / p := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, Nat.cast_add, add_div]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
    have h : realWeights a b (depthTwoCoordIdx i 0).1.1 * coordWeight p (depthTwoCoordIdx i 0) = (ArithmeticCore.Roth2.wt a b i : ℝ) / p :=
      lower_coordinate_weight_eq p a b i
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    rw [h]
    ring

theorem lo_weighted_homogeneous {p : ℕ} [Fact p.Prime] (a b e : ℕ) {f : BivariatePolynomial p}
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) e) :
    (lo p f).IsWeightedHomogeneous (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) ((e : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine real_weighted_homogeneous_sum _ _ fun m hm => ?_
  rw [lo, rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_map_lower_coordinates, hf (mem_support_iff.1 hm)]

theorem shifted_weighted_homogeneous (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    (weightedWittMinor p a b).IsWeightedHomogeneous (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t1 := ((isWeightedHomogeneous_C (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) (b : ResidueFieldClosure p)).mul
    ((isWeightedHomogeneous_X (ResidueFieldClosure p) (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) (depthTwoCoordIdx 1 0)).pow p)).mul
    (isWeightedHomogeneous_X (ResidueFieldClosure p) (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) (depthTwoCoordIdx 0 1))
  have t2 := ((isWeightedHomogeneous_C (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) (a : ResidueFieldClosure p)).mul
    ((isWeightedHomogeneous_X (ResidueFieldClosure p) (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) (depthTwoCoordIdx 0 0)).pow p)).mul
    (isWeightedHomogeneous_X (ResidueFieldClosure p) (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) (depthTwoCoordIdx 1 1))
  have h0 : (ArithmeticCore.Roth2.wt a b 0 : ℝ) = a := by simp [ArithmeticCore.Roth2.wt]
  have h1 : (ArithmeticCore.Roth2.wt a b 1 : ℝ) = b := by simp [ArithmeticCore.Roth2.wt]
  have e1 : (0 : ℝ) + p • (realWeights a b 1 * coordWeight p (depthTwoCoordIdx 1 0)) + realWeights a b 0 * coordWeight p (depthTwoCoordIdx 0 1) = a + b := by
    rw [lower_coordinate_weight_eq, upper_coordinate_weight_eq, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  have e2 : (0 : ℝ) + p • (realWeights a b 0 * coordWeight p (depthTwoCoordIdx 0 0)) + realWeights a b 1 * coordWeight p (depthTwoCoordIdx 1 1) = a + b := by
    rw [lower_coordinate_weight_eq, upper_coordinate_weight_eq, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  unfold weightedWittMinor
  exact is_weighted_homogeneous_sub3 (real_homogeneous_of_weight_eq t1 e1) (real_homogeneous_of_weight_eq t2 e2)

theorem certificate_weight_bound : CertificateWeightBound := by
  intro p _ a b E Q hQ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (copyIndex p a b Q).IsWeightedHomogeneous (fun v : CoordIndex binaryDepthTwo => realWeights a b v.1.1 * coordWeight p v) ((E : ℝ) / p) := by
    rw [copyIndex, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine real_weighted_homogeneous_sum _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (lo_weighted_homogeneous a b _ (hQ j).1).mul ((shifted_weighted_homogeneous p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro d hd
      exact absurd (by simp) hd
  exact mem_weightAtMost_iff.2 fun m hm => (hh (mem_support_iff.1 hm)).le

end ArithmeticCore.Roth2.MonicPolynomialData
