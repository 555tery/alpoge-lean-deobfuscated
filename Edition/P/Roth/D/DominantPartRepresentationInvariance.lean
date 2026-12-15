/- Reading edition
Shows the dominant part depends only on the distinct root-polynomial pairs, is identical
for any two class forms of the same residue, and has vanishing imaginary part under
conjugation symmetry.
-/

import P.Roth.E.ExponentialPolynomialClassUniqueness
import P.Roth.E.ExponentialSumCoefficientUniqueness

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem dominantPart_eq_image_sum [DecidableEq (ℂ × ℂ[X])] {s : ℕ} {β : Fin s → ℂ}
    (Q : Fin s → ℂ[X]) (hβ : Function.Injective β) (x : ℝ) (m : ℕ) :
    realDominantPart β Q x m =
      (∑ p ∈ (Finset.univ.image fun i => (β i, Q i)).filter (fun p => ‖p.1‖ =
          (((Finset.univ.image fun i => (β i, Q i)).sup fun p => ‖p.1‖₊ : NNReal) : ℝ)),
        p.2.eval (x : ℂ) * p.1 ^ m).re := by
  rw [Finset.filter_image, Finset.sum_image fun i _ j _ hij => hβ (Prod.ext_iff.mp hij).1,
    Finset.sup_image]
  rfl

theorem dominantPart_repr_invariant {u : ℕ → ℤ} {L r s s' : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]} (h : ResidueClassExponentialForm u L r β Q)
    (h' : ResidueClassExponentialForm u L r β' Q') (x : ℝ) (m : ℕ) :
    realDominantPart β Q x m = realDominantPart β' Q' x m := by
  classical
  have himage : (Finset.univ.image fun i => (β i, Q i)) =
      Finset.univ.image fun j => (β' j, Q' j) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj, hj'⟩ := exists_matching_class_term exp_poly_coefficients_unique h h' i
      exact ⟨j, by rw [hj, hj']⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi, hi'⟩ := exists_matching_class_term exp_poly_coefficients_unique h' h j
      exact ⟨i, by rw [hi, hi']⟩
  rw [dominantPart_eq_image_sum Q h.1, dominantPart_eq_image_sum Q' h'.1, himage]

theorem dominant_sum_im_zero {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : Function.Injective β)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)) (x : ℝ)
    (m : ℕ) : (∑ i ∈ maximalModulusIndices β, (Q i).eval (x : ℂ) * β i ^ m).im = 0 := by
  choose c hc using hconj
  have hcc : ∀ i, c (c i) = i := fun i =>
    hβ (by rw [(hc (c i)).1, (hc i).1, Complex.conj_conj])
  have hmem : ∀ i ∈ maximalModulusIndices β, c i ∈ maximalModulusIndices β := by
    intro i hi
    simp only [maximalModulusIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [(hc i).1, Complex.norm_conj, hi]
  rw [← Complex.conj_eq_iff_im, map_sum]
  refine Finset.sum_nbij' c c hmem hmem (fun i _ => hcc i) (fun i _ => hcc i) fun i _ => ?_
  have hx : (Q i).eval₂ (starRingEnd ℂ) (x : ℂ) = starRingEnd ℂ ((Q i).eval (x : ℂ)) := by
    simpa using Polynomial.eval₂_hom (p := Q i) (starRingEnd ℂ) (x : ℂ)
  rw [(hc i).1, (hc i).2, Polynomial.eval_map, hx, map_mul, map_pow]

end ArithmeticCore.Roth2.Positivity2
