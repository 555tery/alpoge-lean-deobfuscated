/- Reading edition
Bounds the height of a quotient of two bounded polynomial values at a point whose extra
coordinates are bounded ratios, by homogenizing with numerators and denominators and
tracking coefficient norms and degrees.
-/

import P.ExplicitBounds.T.TransferCertificateBoundStatements
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace QuotientSubstitutionBound

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def clearDenominators3 [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem eval_split_eq_aeval {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem le_totalDegree_of_mem_split_support {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_coeff_sum_alg_equiv] at hγ
  have h := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.exponent_le_total_degree_of_mem_support
      _ (mem_support_iff.mpr hγ)
      (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem split_coeff_norm_sum_le (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm ((split P).coeff β) ≤
        DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_sum_rename_le Sum.swap P)
  unfold DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl
            fun x _ => by rw [split, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_coeff_sum_alg_equiv]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_coeff_sum_alg_equiv] at h
        exact mem_support_iff.mpr h

theorem homogenizedComp_bounded [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : Bounded2 g P) :
    Bounded2 (g + card Ψ * (g * e)) (clearDenominators3 g num den P) := by
  have hMonomialProductBounded : ∀ β ∈ (split P).support,
      Bounded2 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod Finset.univ
        (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow (hnd f).1 (β f))
              (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((le_totalDegree_of_mem_split_support hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, Bounded2 g ((split P).coeff β) := fun β =>
    DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_coeff_sum_alg_equiv
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (hMonomialProductBounded β hβ).1)
  · change DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm _ ≤ _
    calc DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm (clearDenominators3 g num den P)
        ≤ ∑ β ∈ (split P).support, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm
            ((split P).coeff β) * 2 ^
            (card Ψ * (g * e)) :=
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_l1_norm_sum_le _ _).trans
              (Finset.sum_le_sum fun β hβ =>
            (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_l1_norm_mul_le _ _).trans
                (Nat.mul_le_mul_left _ (hMonomialProductBounded β
                hβ).2))
      _ ≤ DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (split_coeff_norm_sum_le P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aeval_homogenizedComp [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (clearDenominators3 g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← eval_split_eq_aeval, eval₂_eq', clearDenominators3, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((le_totalDegree_of_mem_split_support hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end QuotientSubstitutionBound

open QuotientSubstitutionBound in
theorem quotient_value_bound : QuotientSubstitutionBound := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ hPolyRelation
  choose num den hnum hden hNonzero hrel using hq
  have hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => hNonzero f)
  refine ⟨clearDenominators3 g num den P, clearDenominators3 g num den Q,
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hsize
      (homogenizedComp_bounded hnd hP),
    DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hsize (homogenizedComp_bounded hnd hQ), ?_, ?_⟩
  · rw [aeval_homogenizedComp w q hrel hQ.1]
    exact mul_ne_zero hD hPolyRelation
  · rw [aeval_homogenizedComp w q hrel hQ.1, aeval_homogenizedComp w q hrel hP.1]
    field_simp

end ArithBounds.ProjectiveEstimates.TransferCertificate
