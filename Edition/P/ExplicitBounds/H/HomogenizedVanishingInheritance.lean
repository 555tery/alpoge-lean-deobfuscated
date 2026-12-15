/- Reading edition
Proves that bounded polynomial relations vanishing at a point extend to an augmented point
of ratio coordinates, by homogenizing with numerators and denominators and bounding each
monomial and the combined sum.
-/

import P.ExplicitBounds.T.TransferCertificateBoundStatements
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace QuotientVanishingTransfer

variable {τ Ψ : Type} [Fintype Ψ]

def clearDenominators4 (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem prod_support_pow_split {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aeval_clearDenominators {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (clearDenominators4 g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [clearDenominators4, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g :=
      fun f => (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.exponent_le_total_degree_of_mem_support
          h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [prod_support_pow_split, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem monomial_left_bounded {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : Bounded2 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm _ ≤ _
    rw [DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_l1_norm_monomial]
    simpa using Nat.one_le_two_pow

theorem num_pow_den_pow_bounded {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : Bounded2 e num)
    (hd : Bounded2 e den)
    (hk : k ≤ g) : Bounded2 (g * e) (num ^ k * den ^ (g - k)) := by
  have := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow hn k)
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem sum_C_mul_bounded {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, Bounded2 G (T a)) :
    Bounded2 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm _ ≤ _
    have hTermBound : ∀ a ∈ s, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm
        (C (c a) * T a) ≤ (c a).natAbs * 2 ^
        G := fun a ha => by
      refine (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_l1_norm_mul_le _ _).trans ?_
      rw [C_apply, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_l1_norm_monomial]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeffL1Norm (∑ a ∈ s,
        C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^
          G :=
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.coeff_l1_norm_sum_le _ _).trans
              (Finset.sum_le_sum hTermBound)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem bounded_clearDenominators {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : Bounded2 g h) :
    Bounded2 (g + (g + card Ψ * (g * e))) (clearDenominators4 g num den h) := by
  refine sum_C_mul_bounded h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (monomial_left_bounded hh.1 ha) ?_
  have := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      num_pow_den_pow_bounded (hnd f).1 (hnd f).2 ((DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.exponent_le_total_degree_of_mem_support h
          ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end QuotientVanishingTransfer

theorem vanishing_inherited : QuotientVanishingTransfer := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw hq h hh h0
  have hK := QuotientVanishingTransfer.aeval_clearDenominators num den hh.1 y q fun f => (hy f).2
  have hS := QuotientVanishingTransfer.aeval_clearDenominators num den hh.1 w q' fun f => (hw f).2
  have hB : Bounded2 (2 * (g + 1) * (card Ψ * e + 1)) (QuotientVanishingTransfer.clearDenominators4 g num den h) :=
    DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
        (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (QuotientVanishingTransfer.bounded_clearDenominators num den hnd hh)
  have h1 := hq _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end ArithBounds.ProjectiveEstimates.TransferCertificate
