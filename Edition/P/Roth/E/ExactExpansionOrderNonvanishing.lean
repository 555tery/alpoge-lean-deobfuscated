/- Reading edition
Combines weighted binomial divisibility, iterated twisted differentiation and Witt
coordinate evaluation to prove nonvanishing of the derivative corresponding to the exact
expansion order.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

private theorem is_weighted_homogeneous_of_degree_eq {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

private theorem is_weighted_homogeneous_of_eq_zero {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

private theorem is_weighted_homogeneous_sum {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k)
    {n : ℕ} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
private theorem is_weighted_homogeneous_sub {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) :
    (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
private theorem is_weighted_homogeneous_neg2 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
private theorem is_weighted_homogeneous_const_mul {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
private theorem is_weighted_homogeneous_map {k' : Type*} [CommRing k'] (f : k →+* k')
    {φ : MvPolynomial (Fin 2) k} {n : ℕ} (h : φ.IsWeightedHomogeneous w n) :
    (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
private theorem is_weighted_homogeneous_pderiv2 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
private theorem is_weighted_homogeneous_expand (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine is_weighted_homogeneous_sum _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights
private theorem weight_fin_two2 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (ArithmeticCore.Roth2.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, ArithmeticCore.Roth2.wt]
private theorem frobenius_quotient_is_weighted_homogeneous (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (frobeniusDifferenceQuotient p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    is_weighted_homogeneous_sub (is_weighted_homogeneous_expand p h) (by simpa using h.pow p)
  unfold frobeniusDifferenceQuotient
  exact is_weighted_homogeneous_sum _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
private theorem point_binomial_homogeneous (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (weightedBinomial a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (ArithmeticCore.Roth2.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (ArithmeticCore.Roth2.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [ArithmeticCore.Roth2.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (ArithmeticCore.Roth2.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (ArithmeticCore.Roth2.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [ArithmeticCore.Roth2.wt]
  rw [weightedBinomial]
  exact is_weighted_homogeneous_sub h1 h2
private theorem point_binomial_weight_identity (p a b : ℕ) (hb : 0 < b) :
    p • b + p * (a * b) = p • ((b - 1) • a) + p * (a + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  ring
private theorem equal_weight_exponent_normalization {a b m0 m1 n0 n1 : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (e : m0 * a + m1 * b = n0 * a + n1 * b) :
    m0 % b = n0 % b ∧ m1 + a * (m0 / b) = n1 + a * (n0 / b) := by
  have hCongr3 : m0 % b = n0 % b := by
    have h1 : a * m0 % b = a * n0 % b := by
      have : (m0 * a + m1 * b) % b = (n0 * a + n1 * b) % b := by rw [e]
      rwa [mul_comm m0, mul_comm n0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hab) h1
  refine ⟨hCongr3, Nat.eq_of_mul_eq_mul_left hb ?_⟩
  have h1 := Nat.mod_add_div m0 b
  have h2 := Nat.mod_add_div n0 b
  rw [← h1, ← h2, hCongr3] at e
  nlinarith [e]
private theorem monomial_fin_two_eq_mul_pow {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ) (c : R) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
private theorem point_binomial_dvd_of_eval_eq_zero {K : Type*} [Field K] {a b N : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (z : Fin 2 → K) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) N) (hz : eval z f = 0) :
    C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a ∣ f := by
  set lam : K := z 0 ^ b / z 1 ^ a with hLamLowerBound
  have hza : z 1 ^ a ≠ 0 := pow_ne_zero _ h1
  have hl : C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a =
      C (z 1 ^ a) * (X 0 ^ b - C lam * X 1 ^ a : MvPolynomial (Fin 2) K) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, hLamLowerBound, mul_div_cancel₀ _ hza]
  rw [hl, (IsUnit.map C (Ne.isUnit hza)).mul_left_dvd]
  set h' : MvPolynomial (Fin 2) K := X 0 ^ b - C lam * X 1 ^ a with hh'
  by_cases hfNeZero2 : f = 0
  · rw [hfNeZero2]; exact dvd_zero _
  obtain ⟨m₀, hm₀⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hfNeZero2 (support_eq_empty.1 h)
  let T : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    C (f.coeff m * lam ^ (m 0 / b)) * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b)))
  have hw : ∀ m ∈ f.support, m 0 * a + m 1 * b = m₀ 0 * a + m₀ 1 * b := fun m hm => by
    rw [← weight_fin_two2, ← weight_fin_two2, hf (mem_support_iff.1 hm), hf (mem_support_iff.1 hm₀)]
  have hStep17 : ∀ m ∈ f.support, h' ∣ monomial m (f.coeff m) - T m := by
    intro m hm
    obtain ⟨e1, e2⟩ := equal_weight_exponent_normalization hb hab (hw m hm)
    have e : (X 0 ^ m 0 : MvPolynomial (Fin 2) K) = X 0 ^ (m 0 % b) * (X 0 ^ b) ^ (m 0 / b) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have key : monomial m (f.coeff m) - T m = C (f.coeff m) * X 0 ^ (m 0 % b) * X 1 ^ m 1 *
        ((X 0 ^ b) ^ (m 0 / b) - (C lam * X 1 ^ a) ^ (m 0 / b)) := by
      simp only [T, ← e1, ← e2]
      rw [monomial_fin_two_eq_mul_pow, e, map_mul, map_pow]
      ring
    rw [key]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  set κ : K := ∑ m ∈ f.support, f.coeff m * lam ^ (m 0 / b)
  have hsum : h' ∣ f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) := by
    have hT : C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) = ∑ m ∈ f.support, T m := by
      simp only [T, κ, map_sum, Finset.sum_mul]
    rw [show f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) =
        ∑ m ∈ f.support, (monomial m (f.coeff m) - T m) by
      rw [hT, Finset.sum_sub_distrib, support_sum_monomial_coeff]]
    exact Finset.dvd_sum hStep17
  have hEvalZero5 : eval z h' = 0 := by
    simp only [hh', map_sub, map_mul, map_pow, eval_X, eval_C, hLamLowerBound, div_mul_cancel₀ _ hza, sub_self]
  obtain ⟨t, ht⟩ := hsum
  have hRealization := congrArg (eval z) ht
  simp only [map_sub, map_mul, map_pow, hz, hEvalZero5, zero_mul, zero_sub, neg_eq_zero, eval_C, eval_X] at hRealization
  have hκ : κ = 0 := by
    rcases mul_eq_zero.1 hRealization with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 h0
      · exact absurd (pow_eq_zero_iff'.1 h).1 h1
  rw [hκ, C_0, zero_mul, sub_zero] at ht
  exact ⟨t, ht⟩
private theorem dvd_of_dvd_X_zero_pow_mul {K : Type*} [Field K] {h y : MvPolynomial (Fin 2) K}
    (hX : ¬ X 0 ∣ h) : ∀ e : ℕ, h ∣ X 0 ^ e * y → h ∣ y
  | 0, hd => by simpa using hd
  | e + 1, ⟨t, ht⟩ => by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      have hq := Polynomial.prime_X (R := MvPolynomial (Fin 1) K)
      rw [← finSuccEquiv_X_zero (R := K) (n := 1)] at hq
      exact (MulEquiv.prime_iff (finSuccEquiv K 1).toMulEquiv).mp hq
    have hWeightEq : X 0 ∣ h * t := ⟨X 0 ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hp.dvd_or_dvd hWeightEq).resolve_left hX
    refine dvd_of_dvd_X_zero_pow_mul hX e ⟨t', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination ht

private theorem scaled_affine_constant_coeff {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (F : Polynomial R) (n : ℕ) (c : ℕ → R)
    (hF : F = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j) :
    u ^ F.natDegree * c 0 =
      ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * (-v) ^ k * u ^ (F.natDegree - k) := by
  have hφ : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  set φ := algebraMap R (FractionRing R)
  have hu' : φ u ≠ 0 := (map_ne_zero_iff _ hφ).2 hu
  set t : FractionRing R := -(φ v) / φ u with htDef2
  have ht : t * φ u = -(φ v) := div_mul_cancel₀ _ hu'
  have hom : Polynomial.eval₂ φ t (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0 := by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_comm, ht]; ring
  have h1 : Polynomial.eval₂ φ t F = φ (c 0) := by
    rw [hF, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hom]
  have h2 : Polynomial.eval₂ φ t F = ∑ k ∈ Finset.range (F.natDegree + 1), φ (F.coeff k) * t ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  apply hφ
  rw [map_mul, map_pow, ← h1, h2, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ F.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hPowBound8 : φ u ^ F.natDegree = φ u ^ (F.natDegree - k) * φ u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [map_mul, map_pow, map_neg]
  rw [hPowBound8, ← ht]
  ring

section Auxiliary24
variable {p : ℕ} [Fact p.Prime]

private theorem scaled_eval_weighted_homogeneous {a b E N wt2 : ℕ} {u v : BivariatePolynomial p} {Q :
    AuxiliaryPolynomial2 p} (hQ : IsWeightedHomogeneousInAuxiliary p a b E Q)
    (hu : u.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wt2)
    (hWitness : v.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (wt2 + p * (a + b))) :
    (∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k)).IsWeightedHomogeneous
      (ArithmeticCore.Roth2.wt a b) (E + N * wt2) := by
  refine is_weighted_homogeneous_sum _ _ fun k hk => ?_
  have hkLe : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hE : p * (a + b) * k ≤ E
  swap
  · exact is_weighted_homogeneous_of_eq_zero (by rw [(hQ k).2 (not_le.mp hE)]; simp) _
  refine is_weighted_homogeneous_of_degree_eq
    (((hQ k).1.mul ((is_weighted_homogeneous_neg2 hWitness).pow k)).mul (hu.pow (N - k))) ?_
  simp only [smul_eq_mul]
  have h1 : k * wt2 ≤ N * wt2 := Nat.mul_le_mul_right wt2 hkLe
  zify [hE, hkLe, h1]
  ring
private theorem iterate_pderiv_homogeneous {w : Fin 2 → ℕ} (n : ℕ) :
    ∀ {φ : BivariatePolynomial p} {e : ℕ}, φ.IsWeightedHomogeneous w e →
      ∃ e', ((⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p)
          (BivariatePolynomial p)))^[n] φ).IsWeightedHomogeneous w e' := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih =>
    intro φ e h
    rw [Function.iterate_succ_apply]
    exact ih (is_weighted_homogeneous_pderiv2 h 0)
private theorem dvd_iterate_pderiv_sub_factorial (h : BivariatePolynomial p) : ∀ (m : ℕ) (F : BivariatePolynomial p),
    h ∣ (⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[m] (h ^ m * F) -
      (m.factorial : BivariatePolynomial p) * pderiv 0 h ^ m * F
  | 0, F => by simp
  | m + 1, F => by
    have key : pderiv 0 (h ^ (m + 1) * F) =
        h ^ m * (((m + 1 : ℕ) : BivariatePolynomial p) * pderiv 0 h * F + h * pderiv 0 F) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, key]
    have ih := dvd_iterate_pderiv_sub_factorial h m (((m + 1 : ℕ) : BivariatePolynomial p) * pderiv 0 h * F + h * pderiv 0 F)
    have e : (⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : BivariatePolynomial p) * pderiv 0 h * F + h * pderiv 0 F)) -
        ((m + 1).factorial : BivariatePolynomial p) * pderiv 0 h ^ (m + 1) * F =
        ((⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : BivariatePolynomial p) * pderiv 0 h * F + h * pderiv 0 F)) -
          (m.factorial : BivariatePolynomial p) * pderiv 0 h ^ m * (((m + 1 : ℕ) : BivariatePolynomial p) *
              pderiv 0 h * F + h * pderiv 0 F)) +
        h * ((m.factorial : BivariatePolynomial p) * pderiv 0 h ^ m * pderiv 0 F) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem twisted_derivative_C (b : ℕ) (f : BivariatePolynomial p) : twistedDerivative p b (Polynomial.C f) =
    Polynomial.C (pderiv 0 f) := by
  rw [twistedDerivative, Polynomial.sum_C_index (by simp), Polynomial.derivative_C, mul_zero, sub_zero,
    Polynomial.monomial_zero_left]
private theorem iterate_twisted_derivative_C2 (b n : ℕ) (f : BivariatePolynomial p) :
    (twistedDerivative p b)^[n] (Polynomial.C f) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, twisted_derivative_C, ih]
private theorem iterate_twisted_derivative_add (hReduction29 : TwistedDerivativeLaws) (b n : ℕ) (f g : AuxiliaryPolynomial2 p) :
    (twistedDerivative p b)^[n] (f + g) = (twistedDerivative p b)^[n] f + (twistedDerivative p b)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      (hReduction29 p 0 b 0 f g).2.2.2, ih]
private theorem twisted_derivative_lowers_ideal_power (hReduction29 : TwistedDerivativeLaws) (b m : ℕ) (h r :
    BivariatePolynomial p) (om : AuxiliaryPolynomial2 p)
    (hom : twistedDerivative p b om = Polynomial.C (h ^ (p - 1) * r)) (hm : m + 1 ≤ p) (f : AuxiliaryPolynomial2 p)
    (hf : ∃ A B : AuxiliaryPolynomial2 p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) :
    ∃ A B : AuxiliaryPolynomial2 p, twistedDerivative p b f = Polynomial.C (h ^ m) * A + om * B := by
  obtain ⟨A, B, rfl⟩ := hf
  have hmul : ∀ f g : AuxiliaryPolynomial2 p, twistedDerivative p b (f * g) = twistedDerivative p b f * g + f * twistedDerivative p b g :=
    fun f g => (hReduction29 p 0 b 0 f g).2.2.1
  have hAdd2 : ∀ f g : AuxiliaryPolynomial2 p, twistedDerivative p b (f + g) = twistedDerivative p b f + twistedDerivative p b g :=
    fun f g => (hReduction29 p 0 b 0 f g).2.2.2
  obtain ⟨t, ht⟩ : ∃ t, p - 1 = m + t := ⟨p - 1 - m, by omega⟩
  refine ⟨Polynomial.C (((m + 1 : ℕ) : BivariatePolynomial p) * pderiv 0 h) * A + Polynomial.C h * twistedDerivative p b A +
      Polynomial.C (h ^ t * r) * B, twistedDerivative p b B, ?_⟩
  rw [hAdd2, hmul, hmul, twisted_derivative_C, hom, ht, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast, pow_add]
  ring
private theorem iterate_twisted_lowers_ideal_power (hReduction29 : TwistedDerivativeLaws) (b : ℕ) (h r :
    BivariatePolynomial p) (om : AuxiliaryPolynomial2 p)
    (hom : twistedDerivative p b om = Polynomial.C (h ^ (p - 1) * r)) (n : ℕ) :
    ∀ (m : ℕ), m + n ≤ p → ∀ f : AuxiliaryPolynomial2 p, (∃ A B : AuxiliaryPolynomial2 p, f = Polynomial.C (h ^ (m + n)) * A + om * B) →
      ∃ A B : AuxiliaryPolynomial2 p, (twistedDerivative p b)^[n] f = Polynomial.C (h ^ m) * A + om * B := by
  induction n with
  | zero => exact fun m _ f hf => hf
  | succ n ih =>
    intro m hmn f hf
    rw [Function.iterate_succ_apply]
    refine ih m (by omega) _ (twisted_derivative_lowers_ideal_power hReduction29 b (m + n) h r om hom (by omega) f ?_)
    rwa [show m + n + 1 = m + (n + 1) by omega]
private theorem eval_zero_of_power_ideal_mem (ε : AuxiliaryPolynomial2 p →+* ResidueFieldClosure p) (z : Fin 2 →
    ResidueFieldClosure p) (h : BivariatePolynomial p) (om : AuxiliaryPolynomial2 p)
    (hEvalC : ∀ f, ε (Polynomial.C f) = eval z f) (hh : eval z h = 0) (hom : ε om = 0) (m : ℕ) (f : AuxiliaryPolynomial2 p)
    (hf : ∃ A B : AuxiliaryPolynomial2 p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) : ε f = 0 := by
  obtain ⟨A, B, rfl⟩ := hf
  rw [map_add, map_mul, map_mul, hEvalC, hom, map_pow, hh]
  simp
private theorem eval_iterate_twisted_C_mul (hReduction29 : TwistedDerivativeLaws) (b : ℕ) (ε :
    AuxiliaryPolynomial2 p →+* ResidueFieldClosure p) (z : Fin 2 → ResidueFieldClosure p)
    (hEvalC : ∀ f, ε (Polynomial.C f) = eval z f) :
    ∀ (m : ℕ) (c : BivariatePolynomial p) (Q : AuxiliaryPolynomial2 p), (∀ j < m, ε ((twistedDerivative p b)^[j] Q) = 0) →
      ε ((twistedDerivative p b)^[m] (Polynomial.C c * Q)) = eval z c * ε ((twistedDerivative p b)^[m] Q)
  | 0, c, Q, _ => by simp [hEvalC]
  | m + 1, c, Q, hQ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (hReduction29 p 0 b 0 _ _).2.2.1, twisted_derivative_C,
      iterate_twisted_derivative_add hReduction29, map_add,
      eval_iterate_twisted_C_mul hReduction29 b ε z hEvalC m _ Q (fun j hj => hQ j (by omega)),
      eval_iterate_twisted_C_mul hReduction29 b ε z hEvalC m c (twistedDerivative p b Q)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hQ (j + 1) (by omega)),
      hQ m (by omega), mul_zero, zero_add]

private theorem map_aeval_int10 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : Fin 2 → A)
    (Ψ : MvPolynomial (Fin 2) ℤ) : f (aeval g Ψ) = aeval (fun i => f (g i)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem intCast_eval_eq_aeval {B : Type*} [CommRing B] (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ((eval x Ψ : ℤ) : B) = aeval (fun i => (x i : B)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem eval_witt_lift_coeff_lt_two (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) (hj : j < 2) :
    ev (ResidueFieldClosure p) binaryDepthTwo (integerWittPoint p (ResidueFieldClosure p) x) ((wittLiftOfForm p Ψ).coeff j) =
      ((eval x Ψ : ℤ) : WittVector p (ResidueFieldClosure p)).coeff j := by
  have h1 : ev (ResidueFieldClosure p) binaryDepthTwo (integerWittPoint p (ResidueFieldClosure p) x) ((wittLiftOfForm p Ψ).coeff j) =
      (WittVector.map (ev (ResidueFieldClosure p) binaryDepthTwo (integerWittPoint p (ResidueFieldClosure p) x) :
          CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo →+* ResidueFieldClosure p)
          (wittLiftOfForm p Ψ)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  have h2 : WittVector.truncate 2
      (WittVector.map (ev (ResidueFieldClosure p) binaryDepthTwo (integerWittPoint p (ResidueFieldClosure p) x) :
          CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo →+* ResidueFieldClosure p) (wittLiftOfForm p Ψ)) =
      WittVector.truncate 2 ((eval x Ψ : ℤ) : WittVector p (ResidueFieldClosure p)) := by
    rw [wittLiftOfForm, map_aeval_int10, intCast_eval_eq_aeval, map_aeval_int10, map_aeval_int10]
    congr 2
    funext i
    exact truncate_map_ev_genericWitt (K := ResidueFieldClosure p) (dep := binaryDepthTwo) (integerWittPoint p
        (ResidueFieldClosure p) x) i
  rw [h1, ← WittVector.coeff_truncate _ (⟨j, hj⟩ : Fin 2), h2, WittVector.coeff_truncate]

end Auxiliary24

theorem eval_ne_zero_of_exact_expansion_order (hDeriv13 : CertificateEvaluationOnConstants) (hRelationInput2 :
    AuxiliaryLinearWittIdentities) (hInitial16 : FirstWittCoordinateFormula) (hReduction29 : TwistedDerivativeLaws)
    (hSource5 : AuxiliaryLinearDerivativeIdentities)
    (hInput16 : DivisibleExpansionDerivativeStep) : ExactExpansionOrderNonvanishing := by
  intro p _ a b E i x Q ha hb hab habLtP hx hQ hip hind hnot
  have : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  have hp : p.Prime := Fact.out
  have hKAux : (b : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueFieldClosure p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have hx0Ne3 : ((x 0 : ℤ) : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (ResidueFieldClosure p) p]
    exact fun h => hx (h.mul_right (x 1))
  have hx1Ne : ((x 1 : ℤ) : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (ResidueFieldClosure p) p]
    exact fun h => hx (h.mul_left (x 0))
  have hReduceLogDeriv : reducePolynomial p (weightedBinomial a b x) =
      C (((x 1 : ℤ) : ResidueFieldClosure p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : ResidueFieldClosure p) ^ b) * X 1 ^ a := by
    simp [reducePolynomial, weightedBinomial]
  have hpd : pderiv 0 (reducePolynomial p (weightedBinomial a b x)) = C ((b : ResidueFieldClosure p) * ((x 1 :
      ℤ) : ResidueFieldClosure p) ^ a) * X 0 ^ (b - 1) := by
    rw [hReduceLogDeriv, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : ResidueFieldClosure p) * ((x 1 : ℤ) : ResidueFieldClosure p) ^ a ≠ 0 := mul_ne_zero hKAux (pow_ne_zero _ hx1Ne)
  have hX : ¬ (X 0 : BivariatePolynomial p) ∣ reducePolynomial p (weightedBinomial a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → ResidueFieldClosure p)) he
    rw [hReduceLogDeriv] at h
    simp [zero_pow hb.ne', hx0Ne3] at h
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → ResidueFieldClosure p, z = fun j => ((x j : ℤ) : ResidueFieldClosure p) := ⟨_, rfl⟩
  have hReduceLogDerivZ : reducePolynomial p (weightedBinomial a b x) = C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a := by
    rw [hReduceLogDeriv, hz]
  obtain ⟨ε, hε⟩ : ∃ ε : AuxiliaryPolynomial2 p →+* ResidueFieldClosure p, ∀ f, evalAuxiliaryAtIntegerWittPoint p a b x f = ε f :=
    ⟨(ev (ResidueFieldClosure p) binaryDepthTwo (integerWittPoint p (ResidueFieldClosure p) x) :
        CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo →+* ResidueFieldClosure p).comp
        (copyIndex p a b), fun _ => rfl⟩
  have hEvalC : ∀ f, ε (Polynomial.C f) = eval z f := fun f => by
    rw [← hε, hz]; exact hDeriv13 p a b x f
  have hEvalZero5 : eval z (reducePolynomial p (weightedBinomial a b x)) = 0 := by
    rw [hReduceLogDerivZ]; simp only [map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have hLogNonneg2 := point_binomial_homogeneous a b x
  have hEvalLogDeriv : eval x (weightedBinomial a b x) = 0 := by
    simp only [weightedBinomial, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have hEpsZero2 : ε (firstAuxiliaryLinear p b (weightedBinomial a b x)) = 0 := by
    rw [← hε]
    show ev (ResidueFieldClosure p) binaryDepthTwo (integerWittPoint p (ResidueFieldClosure p) x)
        (copyIndex p a b (firstAuxiliaryLinear p b (weightedBinomial a b x))) = 0
    rw [(hRelationInput2 p a b (a * b) (weightedBinomial a b x) hLogNonneg2).1]
    simp only [map_sub, map_mul, map_pow]
    rw [eval_witt_lift_coeff_lt_two x _ 1 (by norm_num), eval_witt_lift_coeff_lt_two x _ 0 (by norm_num), hEvalLogDeriv]
    simp [hp.ne_zero]
  have hFrobForm : twistedDerivative p b (firstAuxiliaryLinear p b (weightedBinomial a b x)) =
      Polynomial.C (reducePolynomial p (weightedBinomial a b x) ^ (p - 1) *
      -(C (b : ResidueFieldClosure p) * X 1 ^ p * pderiv 0 (reducePolynomial p (weightedBinomial a b x)))) := by
    rw [(hSource5 p a b 0 (weightedBinomial a b x)).1, ← map_neg]
    congr 1
    ring
  obtain ⟨s, w, n, c, hs, hrel, hDivEq2, heq⟩ := hind
  obtain ⟨g, hg⟩ := hDivEq2 0
  have hg' : c 0 = reducePolynomial p (weightedBinomial a b x) ^ i * g := by simpa using hg
  have hsplit : Polynomial.C s * Q = Polynomial.C (reducePolynomial p (weightedBinomial a b x) ^ i * g) +
      firstAuxiliaryLinear p b (weightedBinomial a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) *
          firstAuxiliaryLinear p b (weightedBinomial a b x) ^ j := by
    rw [heq, Finset.sum_range_succ', hg', Finset.mul_sum, add_comm, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have hAtomCount2 : eval z s ≠ 0 := by
    intro h0
    have hdvd : reducePolynomial p (weightedBinomial a b x) ∣ s := by
      rw [hReduceLogDerivZ]
      exact point_binomial_dvd_of_eval_eq_zero hb hab z (by rw [hz]; exact hx0Ne3) (by rw [hz]; exact hx1Ne) hs h0
    have hu := (hrel hdvd dvd_rfl).map (eval z)
    rw [hEvalZero5] at hu
    exact not_isUnit_zero hu
  have hEvalZero : ∀ m < i, ε ((twistedDerivative p b)^[m] (Polynomial.C s * Q)) = 0 := by
    intro m hm
    obtain ⟨A, B', hAB⟩ := iterate_twisted_lowers_ideal_power hReduction29 b (reducePolynomial p
        (weightedBinomial a b x)) _ _ hFrobForm m (i - m)
      (by omega) (Polynomial.C s * Q)
      ⟨Polynomial.C g, _, by rw [hsplit, show i - m + m = i by omega, map_mul]⟩
    refine eval_zero_of_power_ideal_mem ε z _ _ hEvalC hEvalZero5 hEpsZero2 (i - m - 1) _ ⟨A, B', ?_⟩
    rw [hAB, show i - m - 1 + 1 = i - m by omega]
  have hLow4 : ∀ m < i, ε ((twistedDerivative p b)^[m] Q) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m hStep41 =>
      intro hm
      have h1 := eval_iterate_twisted_C_mul hReduction29 b ε z hEvalC m s Q (fun j hj => hStep41 j hj (by omega))
      rw [hEvalZero m hm] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hAtomCount2
  have hVal2 : ε ((twistedDerivative p b)^[i] (Polynomial.C s * Q)) =
      eval z ((i.factorial : BivariatePolynomial p) * pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ i * g) := by
    rw [hsplit, iterate_twisted_derivative_add hReduction29, map_add, iterate_twisted_derivative_C2, hEvalC]
    have hB0 : ε ((twistedDerivative p b)^[i] (firstAuxiliaryLinear p b (weightedBinomial a b x) *
        ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * firstAuxiliaryLinear p b (weightedBinomial a b x) ^ j)) = 0 := by
      obtain ⟨A, B', hAB⟩ := iterate_twisted_lowers_ideal_power hReduction29 b (reducePolynomial p
          (weightedBinomial a b x)) _ _ hFrobForm i
        (p - i - 1 + 1) (by omega)
        (firstAuxiliaryLinear p b (weightedBinomial a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) *
            firstAuxiliaryLinear p b (weightedBinomial a b x) ^ j)
        ⟨0, _, by rw [mul_zero, zero_add]⟩
      exact eval_zero_of_power_ideal_mem ε z _ _ hEvalC hEvalZero5 hEpsZero2 _ _ ⟨A, B', hAB⟩
    rw [hB0, add_zero]
    obtain ⟨t, ht⟩ := dvd_iterate_pderiv_sub_factorial (reducePolynomial p (weightedBinomial a b x)) i g
    rw [eq_add_of_sub_eq ht, map_add, map_mul, hEvalZero5, zero_mul, zero_add]
  have htop := eval_iterate_twisted_C_mul hReduction29 b ε z hEvalC i s Q hLow4
  rw [hε]
  intro h0
  rw [h0, mul_zero, hVal2] at htop
  obtain ⟨u, hu⟩ : ∃ u : BivariatePolynomial p, u = pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ p := ⟨_, rfl⟩
  obtain ⟨v, hWitness⟩ : ∃ v : BivariatePolynomial p, v = C (b : ResidueFieldClosure p) * X 1 ^ p *
      reducedFrobeniusQuotient p (weightedBinomial a b x) := ⟨_, rfl⟩
  have hLinearForm : firstAuxiliaryLinear p b (weightedBinomial a b x) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    rw [hu, hWitness]; rfl
  have hu0 : u ≠ 0 := by
    rw [hu, hpd]
    exact pow_ne_zero _ (mul_ne_zero (fun h0 => hc (C_eq_zero.1 h0)) (pow_ne_zero _ (X_ne_zero _)))
  have huw : u.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (p • ((b - 1) • ArithmeticCore.Roth2.wt a b 0)) := by
    rw [hu, hpd]
    exact (is_weighted_homogeneous_const_mul
      ((isWeightedHomogeneous_X (ResidueFieldClosure p) (ArithmeticCore.Roth2.wt a b) 0).pow (b - 1)) _).pow p
  have hvw : v.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (p • ((b - 1) • ArithmeticCore.Roth2.wt a b 0) + p * (a + b)) := by
    rw [hWitness]
    refine is_weighted_homogeneous_of_degree_eq ((is_weighted_homogeneous_const_mul
      ((isWeightedHomogeneous_X (ResidueFieldClosure p) (ArithmeticCore.Roth2.wt a b) 1).pow p) _).mul
      (is_weighted_homogeneous_map _ (frobenius_quotient_is_weighted_homogeneous p hLogNonneg2))) ?_
    exact point_binomial_weight_identity p a b hb
  obtain ⟨N, hN⟩ : ∃ N, N = (Polynomial.C s * Q).natDegree := ⟨_, rfl⟩
  have hExp := scaled_affine_constant_coeff u v hu0 (Polynomial.C s * Q) n c (by rw [heq, hLinearForm])
  rw [← hN] at hExp
  have hG : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
      reducePolynomial p (weightedBinomial a b x) ^ i * (u ^ N * g) := by
    have e1 : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C s * Q).coeff k * (-v) ^ k * u ^ (N - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
    rw [e1, ← hExp, hg']
    ring
  have hEvalZero2 := hs.mul (scaled_eval_weighted_homogeneous (N := N) hQ huw hvw)
  rw [hG] at hEvalZero2
  obtain ⟨e', hComm⟩ := iterate_pderiv_homogeneous i hEvalZero2
  obtain ⟨t, ht⟩ := dvd_iterate_pderiv_sub_factorial (reducePolynomial p (weightedBinomial a b x)) i (u ^ N * g)
  have hFAux4 : eval z ((⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[i]
      (reducePolynomial p (weightedBinomial a b x) ^ i * (u ^ N * g))) = 0 := by
    rw [eq_add_of_sub_eq ht, map_add, map_mul, hEvalZero5, zero_mul, zero_add,
      show (i.factorial : BivariatePolynomial p) * pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ i * (u ^ N * g) =
        (i.factorial : BivariatePolynomial p) * pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ i * g * u ^ N by ring,
      map_mul, htop, zero_mul]
  have hF : reducePolynomial p (weightedBinomial a b x) ∣ (⇑(pderiv 0 : Derivation (ResidueFieldClosure p)
      (BivariatePolynomial p) (BivariatePolynomial p)))^[i]
      (reducePolynomial p (weightedBinomial a b x) ^ i * (u ^ N * g)) := by
    rw [hReduceLogDerivZ]
    rw [hReduceLogDerivZ] at hFAux4 hComm
    exact point_binomial_dvd_of_eval_eq_zero hb hab z (by rw [hz]; exact hx0Ne3) (by rw [hz]; exact hx1Ne) hComm hFAux4
  have hMainBound : reducePolynomial p (weightedBinomial a b x) ∣ (i.factorial : BivariatePolynomial p) *
      pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ i * (u ^ N * g) := by
    have := dvd_sub hF ⟨t, ht⟩
    rwa [sub_sub_cancel] at this
  have hKey6 : (i.factorial : BivariatePolynomial p) * pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ i * (u ^ N * g) =
      X 0 ^ ((b - 1) * (i + p * N)) *
        (C ((i.factorial : ResidueFieldClosure p) * ((b : ResidueFieldClosure p) * ((x 1 : ℤ) :
            ResidueFieldClosure p) ^ a) ^ (i + p * N)) * g) := by
    obtain ⟨k, hk⟩ : ∃ k, k = i + p * N := ⟨_, rfl⟩
    have e1 : pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ i * u ^ N =
        (C ((b : ResidueFieldClosure p) * ((x 1 : ℤ) : ResidueFieldClosure p) ^ a) * X 0 ^ (b - 1)) ^ k := by
      rw [hu, hpd, ← pow_mul, ← pow_add, hk]
    have e2 : (C ((b : ResidueFieldClosure p) * ((x 1 : ℤ) : ResidueFieldClosure p) ^ a) * X 0 ^ (b - 1) : BivariatePolynomial p) ^ k =
        C (((b : ResidueFieldClosure p) * ((x 1 : ℤ) : ResidueFieldClosure p) ^ a) ^ k) * X 0 ^ ((b - 1) * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [← hk, map_mul, map_natCast]
    calc (i.factorial : BivariatePolynomial p) * pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ i * (u ^ N * g)
        = (i.factorial : BivariatePolynomial p) * (pderiv 0 (reducePolynomial p (weightedBinomial a b x)) ^ i * u ^ N) * g := by ring
      _ = (i.factorial : BivariatePolynomial p) * (C (((b : ResidueFieldClosure p) * ((x 1 : ℤ) :
          ResidueFieldClosure p) ^ a) ^ k) * X 0 ^ ((b - 1) * k)) * g := by
        rw [e1, e2]
      _ = _ := by ring
  rw [hKey6] at hMainBound
  have hfac : (i.factorial : ResidueFieldClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueFieldClosure p) p, hp.dvd_factorial]
    omega
  have hDvdG : reducePolynomial p (weightedBinomial a b x) ∣ g := by
    have h1 := dvd_of_dvd_X_zero_pow_mul hX _ hMainBound
    exact (IsUnit.dvd_mul_left ((Ne.isUnit (mul_ne_zero hfac (pow_ne_zero _ hc))).map C)).1 h1
  apply hnot
  refine ⟨s, w, n, c, hs, hrel, fun j => ?_, heq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.mul_zero, Nat.sub_zero, pow_succ, hg']
    exact mul_dvd_mul_left _ hDvdG
  · have hpj : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    rw [show i + 1 - p * j = 0 by omega, pow_zero]
    exact one_dvd _

end ArithmeticCore.Roth2.MonicPolynomialData
