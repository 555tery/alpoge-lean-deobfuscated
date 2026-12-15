/- Reading edition
Proves transitivity of projective specialisation, constructs specialisations from common
ring coordinates and reverses specialisation when normalized coordinate transcendence
degrees do not decrease.
-/

module
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation
public import P.Consequences.P.PolynomialRelationsByTranscendenceDegree

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}

namespace SpecialisationsClosedUnderSubAdd

theorem aeval_smul_of_is_homogeneous4 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem aeval_comp_alg_hom4 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

end SpecialisationsClosedUnderSubAdd

namespace importedLogForms
variable {E K L L' R : Type} [Field E] [Field K] [Field L] [Field L'] [Algebra k E] [Algebra k K] [Algebra k L] [Algebra k L']
  [Algebra E K] [Algebra E L] [Algebra E L']

theorem RationalPoint2.Specialises2.trans {P : ω.RationalPoint2 K} {p : ω.RationalPoint2 L} {p' :
    ω.RationalPoint2 L'} (h : P.Specialises2 E p)
    (h' : p.Specialises2 E p') : P.Specialises2 E p' :=
  fun q e hq h0 => h' q e hq (h q e hq h0)

theorem RationalPoint2.specialises_of_common_coordinates [CommRing R] [Algebra E R] (i : R →ₐ[E] K) (hi : Function.Injective i)
    (φ : R →ₐ[E] L) {P : ω.RationalPoint2 K} {p : ω.RationalPoint2 L} (z : Fin (r + 1) → R) (hP : P.Has2 fun l => i (z l))
    (hp : p.Has2 fun l => φ (z l)) : P.Specialises2 E p := by
  intro q e hq h0
  obtain ⟨u, hu, hrep⟩ := hP.exists_finite_approx_smul (RationalPoint2.has_rep P)
  rw [hrep, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq, SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4] at h0
  have h1 : aeval z q = 0 := hi (by rw [map_zero]; exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hu))
  obtain ⟨v, -, hExpansion3⟩ := hp.exists_finite_approx_smul (RationalPoint2.has_rep p)
  rw [hExpansion3, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq,
      SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, h1, map_zero,
    mul_zero]

theorem RationalPoint2.Specialises2.local_model_log_estimate (hρ : Homogeneous2 ρ) {P : ω.RationalPoint2 K} {p : ω.RationalPoint2 L}
    (h : P.Specialises2 E p) : ∃ (b : Fin (r + 1)) (ξ : Fin (r + 1) → K) (x : Fin (r + 1) → L), P.Has2 ξ ∧ p.Has2 x ∧
      ω.InChart2 b ξ ∧ ω.InChart2 b x ∧ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  obtain ⟨b, x, hx, hpx⟩ := RationalPoint2.exists_normalized_rep hρ p
  have hXiNeZero : P.1.rep b ≠ 0 := h.ne_zero_of_ne_zero (RationalPoint2.has_rep P) hpx (by rw [hx.2.1]; exact one_ne_zero)
  have hHas : P.Has2 ((P.1.rep b)⁻¹ • P.1.rep) := (RationalPoint2.has_rep P).smul (inv_ne_zero hXiNeZero)
  have hXiAux2 : ((P.1.rep b)⁻¹ • P.1.rep) b = 1 := by simp [hXiNeZero]
  refine ⟨b, _, x, hHas, hpx, ⟨hx.1, hXiAux2, hHas.satisfies_equations hρ⟩, hx, ?_⟩
  exact (RationalPoint2.specialises_iff_normalized_aeval hHas hpx hXiAux2 hx.2.1).1 h

theorem RationalPoint2.Specialises2.reverse_of_trdeg_le {P : ω.RationalPoint2 K} {p : ω.RationalPoint2 L} {ξ : Fin (r + 1) → K}
    {x : Fin (r + 1) → L} {b : Fin (r + 1)} (h : P.Specialises2 E p) (hP : P.Has2 ξ) (hp : p.Has2 x) (hξ : ξ b = 1)
    (hx : x b = 1) (ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x))) : p.Specialises2 E P := by
  rw [RationalPoint2.specialises_iff_normalized_aeval hp hP hx hξ]
  exact fun q hq => SpecialisationsClosedUnderSubAdd.aeval_eq_zero_of_transfer_of_trdeg_le ξ x
      ((RationalPoint2.specialises_iff_normalized_aeval hP hp hξ hx).1 h) ht q hq

end importedLogForms
end ArithmeticResults.LogCotangent2
