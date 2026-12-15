/- Reading edition
Proves that a divisible expansion with respect to one directional auxiliary linear
polynomial transfers to any other direction, using a Frobenius twisted Euler identity and
a cross relation between directions.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem intCast_pow_char {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

private theorem natCast_pow_char {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := intCast_pow_char (p := p) (R := R) (n : ℤ)
  simpa using h

private theorem is_weighted_homogeneous_reduce_polynomial {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (reducePolynomial p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [reducePolynomial, coeff_map, h0]

private theorem pderiv_isWeightedHomogeneous {w : Fin 2 → ℕ} {φ : BivariatePolynomial p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem C_mul_isWeightedHomogeneous {w : Fin 2 → ℕ} {φ : BivariatePolynomial p} {δ : ℕ} (c : ResidueFieldClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem directional_derivative_isWeightedHomogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (reducedDirectionalDerivative p l m Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w := by
  have h0 := pderiv_isWeightedHomogeneous (is_weighted_homogeneous_reduce_polynomial (p := p) hΦ) 0
  have h1 := pderiv_isWeightedHomogeneous (is_weighted_homogeneous_reduce_polynomial (p := p) hΦ) 1
  have e0 : ArithmeticCore.Roth2.wt a b 0 = a := rfl
  have e1 : ArithmeticCore.Roth2.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (C_mul_isWeightedHomogeneous _ h0).add (C_mul_isWeightedHomogeneous _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : reducedDirectionalDerivative p 0 m Φ = C (algebraMap (ZMod p) (ResidueFieldClosure p) m) *
          pderiv 1 (reducePolynomial p Φ) := by simp [reducedDirectionalDerivative]
      rw [this]
      exact C_mul_isWeightedHomogeneous _ h1
    · refine ⟨δ - a, ?_⟩
      have : reducedDirectionalDerivative p l 0 Φ = C (algebraMap (ZMod p) (ResidueFieldClosure p) l) *
          pderiv 0 (reducePolynomial p Φ) := by simp [reducedDirectionalDerivative]
      rw [this]
      exact C_mul_isWeightedHomogeneous _ h0

private theorem directional_derivative_pow_char (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    reducedDirectionalDerivative p l m Φ ^ p = C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * pderiv 0 (reducePolynomial p Φ) ^ p +
      C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * pderiv 1 (reducePolynomial p Φ) ^ p := by
  haveI : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  haveI : CharP (BivariatePolynomial p) p := charP_of_injective_algebraMap (algebraMap (ResidueFieldClosure p)
      (BivariatePolynomial p)).injective p
  rw [reducedDirectionalDerivative, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p)
      (ResidueFieldClosure p)),
    ← map_pow (algebraMap (ZMod p) (ResidueFieldClosure p)), ZMod.pow_card, ZMod.pow_card]

private theorem coeff_relation_of {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Φ δ) :
    (a : BivariatePolynomial p) * X 0 ^ p * pderiv 0 (reducePolynomial p Φ) ^ p + (b : BivariatePolynomial p) *
        X 1 ^ p * pderiv 1 (reducePolynomial p Φ) ^ p =
      (δ : BivariatePolynomial p) * reducePolynomial p Φ ^ p := by
  haveI : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  haveI : CharP (BivariatePolynomial p) p := charP_of_injective_algebraMap (algebraMap (ResidueFieldClosure p)
      (BivariatePolynomial p)).injective p
  have h := (is_weighted_homogeneous_reduce_polynomial (p := p) hΦ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, ArithmeticCore.Roth2.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, natCast_pow_char] at h2
  linear_combination h2

private theorem directional_auxiliary_linear_eq (a b : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    directionalAuxiliaryLinear p a b l m Φ = Polynomial.C (reducedDirectionalDerivative p l m Φ ^ p) * Polynomial.X +
      Polynomial.C (C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * (C (b : ResidueFieldClosure p) *
          X 1 ^ p * reducedFrobeniusQuotient p Φ) -
        C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * (C (a : ResidueFieldClosure p) * X 0 ^ p *
            reducedFrobeniusQuotient p Φ)) := by
  rw [directional_derivative_pow_char, directionalAuxiliaryLinear, firstAuxiliaryLinear, secondAuxiliaryLinear]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

private theorem directional_auxiliary_cross_relation {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Φ δ) (l m l' m' : ZMod p) :
    Polynomial.C (reducedDirectionalDerivative p l m Φ ^ p) * directionalAuxiliaryLinear p a b l' m' Φ =
        Polynomial.C (reducedDirectionalDerivative p l' m' Φ ^ p) * directionalAuxiliaryLinear p a b l m Φ +
      Polynomial.C (reducePolynomial p Φ ^ p * (reducedFrobeniusQuotient p Φ * (C (algebraMap (ZMod p)
          (ResidueFieldClosure p) l') * C (algebraMap (ZMod p) (ResidueFieldClosure p) m) -
        C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * C (algebraMap (ZMod p) (ResidueFieldClosure p) m')) * (δ :
            BivariatePolynomial p))) := by
  have E := coeff_relation_of (p := p) hΦ
  have hR : reducedDirectionalDerivative p l m Φ ^ p * (C (algebraMap (ZMod p) (ResidueFieldClosure p) l') *
      (C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Φ) -
        C (algebraMap (ZMod p) (ResidueFieldClosure p) m') * (C (a : ResidueFieldClosure p) * X 0 ^ p * reducedFrobeniusQuotient p Φ)) =
      reducedDirectionalDerivative p l' m' Φ ^ p * (C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * (C (b :
          ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Φ) -
        C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * (C (a : ResidueFieldClosure p) * X 0 ^ p * reducedFrobeniusQuotient p Φ)) +
      reducePolynomial p Φ ^ p * (reducedFrobeniusQuotient p Φ * (C (algebraMap (ZMod p) (ResidueFieldClosure p) l') *
          C (algebraMap (ZMod p) (ResidueFieldClosure p) m) -
        C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * C (algebraMap (ZMod p) (ResidueFieldClosure p) m')) * (δ :
            BivariatePolynomial p)) := by
    rw [directional_derivative_pow_char, directional_derivative_pow_char]
    simp only [map_natCast]
    linear_combination (reducedFrobeniusQuotient p Φ * (C (algebraMap (ZMod p) (ResidueFieldClosure p) l') *
        C (algebraMap (ZMod p) (ResidueFieldClosure p) m) -
        C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * C (algebraMap (ZMod p) (ResidueFieldClosure p) m'))) * E
  rw [directional_auxiliary_linear_eq a b l m, directional_auxiliary_linear_eq a b l' m']
  have hC := congrArg (Polynomial.C : BivariatePolynomial p → AuxiliaryPolynomial2 p) hR
  simp only [map_mul, map_add, map_sub] at hC ⊢
  linear_combination hC

private theorem divisible_expansion_of_linear_relation {a b r w' : ℕ} {h u u' t : BivariatePolynomial p}
    {om omegaPrime Q : AuxiliaryPolynomial2 p}
    (hu' : u'.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w') (hrel : IsRelPrime u' h)
    (heq : Polynomial.C u * omegaPrime = Polynomial.C u' * om + Polynomial.C (h ^ p * t))
    (hQ : HasDivisibleExpansion p a b h om r Q) : HasDivisibleExpansion p a b h omegaPrime r Q := by
  haveI : DecompositionMonoid (BivariatePolynomial p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BivariatePolynomial p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BivariatePolynomial p); exact inferInstance)
  obtain ⟨s, w, n, c, hs, hFormula, hdvd, hsAux4⟩ := hQ
  obtain ⟨y, hy⟩ : ∃ y : BivariatePolynomial p, y = -(h ^ p * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → BivariatePolynomial p, ∀ j i, d j i = u ^ i * y ^ (j - i) * (j.choose i : BivariatePolynomial p) :=
    ⟨_, fun _ _ => rfl⟩
  have hExp : ∀ j ∈ Finset.range (n + 1), (Polynomial.C u' * om) ^ j =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * omegaPrime ^ i := by
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.1 hj
    have e1 : Polynomial.C u' * om = Polynomial.C u * omegaPrime + Polynomial.C y := by
      rw [heq, hy, map_neg]
      ring
    rw [e1]
    calc (Polynomial.C u * omegaPrime + Polynomial.C y) ^ j
        = ∑ i ∈ Finset.range (j + 1), (Polynomial.C u * omegaPrime) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : AuxiliaryPolynomial2 p) := add_pow _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.C u * omegaPrime) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : AuxiliaryPolynomial2 p) := by
          apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
          intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      _ = ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * omegaPrime ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hd, map_mul, map_pow, map_natCast]
          ring
  refine ⟨u' ^ n * s, n • w' + w, n, fun i => ∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i,
    (hu'.pow n).mul hs, hrel.pow_left.mul_left hFormula, ?_, ?_⟩
  · intro i
    apply Finset.dvd_sum
    intro j _
    by_cases hij : i ≤ j
    · have hpy : y ^ (j - i) = h ^ (p * (j - i)) * (-t) ^ (j - i) := by
        rw [hy, ← mul_neg, mul_pow, pow_mul]
      have hle : r - p * i ≤ (r - p * j) + p * (j - i) := by
        have e : p * (j - i) + p * i = p * j := by rw [← mul_add, Nat.sub_add_cancel hij]
        omega
      refine (pow_dvd_pow h hle).trans ?_
      rw [pow_add]
      have e2 : c j * u' ^ (n - j) * d j i =
          c j * h ^ (p * (j - i)) * (u' ^ (n - j) * u ^ i * (-t) ^ (j - i) * (j.choose i : BivariatePolynomial p)) := by
        rw [hd, hpy]
        ring
      rw [e2]
      exact (mul_dvd_mul (hdvd j) (dvd_refl _)).mul_right _
    · have e3 : (j.choose i : BivariatePolynomial p) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hd, e3, mul_zero, mul_zero]
      exact dvd_zero _
  · calc Polynomial.C (u' ^ n * s) * Q = Polynomial.C (u' ^ n) * (Polynomial.C s * Q) := by
          rw [map_mul]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j * u' ^ (n - j)) * (Polynomial.C u' * om) ^ j := by
          rw [hsAux4, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hEstimate12 : u' ^ n = u' ^ (n - j) * u' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
          rw [hEstimate12]
          simp only [map_mul, map_pow, mul_pow]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (c j * u' ^ (n - j) * d j i) * omegaPrime ^ i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hExp j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul Polynomial.C (c j * u' ^ (n - j)) (d j i)]
          ring
      _ = ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i) * omegaPrime ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]

theorem divisible_expansion_direction_independent : DivisibleExpansionChangeDirection := by
  intro p _ a b δ r Φ l m l' m' Q hD _ _ _ _ hSumZero3 hab' hQ
  obtain ⟨w', hw'⟩ := directional_derivative_isWeightedHomogeneous (p := p) hD.iso hab'
  exact divisible_expansion_of_linear_relation (hw'.pow p) hSumZero3.pow_left (directional_auxiliary_cross_relation hD.iso l m l' m') hQ

end ArithmeticCore.Roth2.MonicPolynomialData
