/- Reading edition
Shows that a decomposition F = ∑ Gⱼ·Aⱼ with weighted homogeneous parts can be replaced by
one whose cofactors have exact complementary weights, by taking weighted homogeneous
components.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem coeff_mul_weighted_component {σ R : Type} [CommSemiring R] {w : σ → ℝ}
    {G : MvPolynomial σ R} {g : ℝ} (hG : G.IsWeightedHomogeneous w g) (A : MvPolynomial σ R) (c : ℝ)
    (d : σ →₀ ℕ) :
    (G * weightedHomogeneousComponent w c A).coeff d =
      if Finsupp.weight w d = g + c then (G * A).coeff d else 0 := by
  classical
  split_ifs with h
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · rfl
    · by_cases hGNonneg : G.coeff x.1 = 0
      · rw [hGNonneg, zero_mul, zero_mul]
      · exfalso
        apply h2
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG hGNonneg] at h
        linarith
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · by_cases hGNonneg : G.coeff x.1 = 0
      · rw [hGNonneg, zero_mul]
      · exfalso
        apply h
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG hGNonneg, h2]
    · rw [mul_zero]

theorem exact_weight_decomposition : BoundedWeightCoefficientSelection := by
  intro p _ ω n F G A w g hF hG hsum
  classical
  have hom : ∀ {Q : CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo} {γ : ℝ},
      Q ∈ exactWeight p binaryDepthTwo (ResidueFieldClosure p) ω γ →
      Q.IsWeightedHomogeneous (fun v : CoordIndex binaryDepthTwo => ω v.1.1 * coordWeight p v) γ :=
    fun h _ hd => mem_exactWeight_iff.1 h _ (mem_support_iff.2 hd)
  refine ⟨fun j => weightedHomogeneousComponent (fun v : CoordIndex binaryDepthTwo => ω v.1.1 * coordWeight p v) (w - g j) (A j),
    fun j => mem_weightAtMost_iff.2 fun m hm =>
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 hm)).le, ?_⟩
  refine MvPolynomial.ext _ _ fun d => ?_
  have key := fun j => coeff_mul_weighted_component (hom (hG j)) (A j) (w - g j) d
  simp only [MvPolynomial.coeff_sum]
  by_cases h : Finsupp.weight (fun v : CoordIndex binaryDepthTwo => ω v.1.1 * coordWeight p v) d = w
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : CoordIndex binaryDepthTwo => ω v.1.1 * coordWeight p v) (w - g j) (A j)).coeff d =
        (G j * A j).coeff d := fun j _ => by
      rw [key j]
      exact if_pos (by rw [h]; ring)
    rw [Finset.sum_congr rfl e, hsum, MvPolynomial.coeff_sum]
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : CoordIndex binaryDepthTwo => ω v.1.1 * coordWeight p v) (w - g j) (A j)).coeff d = 0 :=
      fun j _ => by
        rw [key j]
        exact if_neg fun h' => h (by linarith)
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    by_contra hNonzero
    exact h (hom hF hNonzero)

end ArithmeticCore.Roth2.MonicPolynomialData
