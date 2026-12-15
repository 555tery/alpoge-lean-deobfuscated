/- Reading edition
Factors a quotient of powers into rescaled terms over a field and applies the identity in
a conditional local argument.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



theorem div_pow_mul_pow_eq_rescaled {K : Type} [Field K] (s r u constantFamily2 matrixCentralizer η : K) (m k : ℕ)
    (hu : u ≠ 0) (hr : r ≠ 0) (hCoeff3 : constantFamily2 ≠ 0) (hcz : matrixCentralizer ≠ 0) (hη : η ≠ 0) :
    s ^ m / (r ^ m * η ^ k) =
      (u * s) ^ m * ((u * constantFamily2 ^ k * r) ^ m)⁻¹ * ((constantFamily2 / matrixCentralizer) ^ m * (η / matrixCentralizer ^ m)⁻¹) ^ k := by
  rw [inv_div, div_pow, div_mul_div_comm, mul_comm (matrixCentralizer ^ m) η,
    mul_div_mul_right _ _ (pow_ne_zero m hcz), div_pow, ← pow_mul]
  field_simp
  ring

theorem local_bound_of_rescaled_quotients : PresentationRatioStep := by
  intro _ hU X _ n n' c s r k hc hP y
  obtain ⟨u, ⟨hs, -⟩, ⟨-, j, hj⟩⟩ := hP y
  obtain ⟨t, ht, hto, hDenom2⟩ := eventually_nhds_iff.mp (hc y)
  set v := u * c y ^ k * r j with hWitness
  let O : X.Opens := ⟨t ∩ {z | IsUnitAt2 z v} ∩ ⋂ i, {z | u * s i ∈ localRing2 z},
    (hto.inter ((hU X).1 v).2.1).inter (isOpen_iInter_of_finite fun i => ((hU X).1 _).1)⟩
  have hNz2 : v ≠ 0 := hj.1
  have hu0 : u ≠ 0 := by rintro rfl; simp [hWitness] at hNz2
  have hr0 : r j ≠ 0 := by rintro h; simp [hWitness, h] at hNz2
  have hCoeff3 : c y ≠ 0 := by
    intro h; have := (ht y hDenom2).1; simp [h] at this
  refine ⟨O, j, ⟨⟨hDenom2, ?_⟩, ?_⟩, hr0, ?_⟩
  · simpa [hWitness, mul_assoc, mul_comm, mul_left_comm] using hj
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hs
  · rintro z ⟨⟨hzt, hValNe⟩, hzs⟩ m η i hη
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hzs
    have hcz : c z ≠ 0 := by
      intro h; have := (ht z hzt).1; simp [h] at this
    have hEta : η ≠ 0 := by rintro rfl; simp at hη; exact hη.1 rfl
    rw [div_pow_mul_pow_eq_rescaled (s i) (r j) u (c y) (c z) η m k hu0 hr0 hCoeff3 hcz hEta]
    refine mul_mem (mul_mem (pow_mem (hzs i) _) ?_)
      (pow_mem (mul_mem (pow_mem (ht z hzt).2.1 _) hη.2.2) _)
    rw [← inv_pow]
    exact pow_mem hValNe.2.2 _

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
