/- Reading edition
Combines weighted monomial counts, affine expansion formulas and a linear kernel argument
to construct a nonzero auxiliary polynomial satisfying prescribed divisibility and degree
bounds.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

theorem weighted_homogeneous_of_degree_eq {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

theorem weighted_homogeneous_of_eq_zero {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

theorem is_weighted_homogeneous_sum2 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k) {n : ℕ}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))

theorem weighted_homogeneous_sub {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) : (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))

theorem weighted_homogeneous_neg {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1 (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))

theorem weighted_homogeneous_C_mul {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

theorem weighted_homogeneous_map2 {k' : Type*} [CommRing k'] (f : k →+* k') {φ : MvPolynomial (Fin 2) k}
    {n : ℕ} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])

theorem weighted_homogeneous_pderiv {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem weighted_homogeneous_expand (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine is_weighted_homogeneous_sum2 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights

theorem weight_two_variables (a b : ℕ) (d : Fin 2 →₀ ℕ) : Finsupp.weight (ArithmeticCore.Roth2.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, ArithmeticCore.Roth2.wt]

theorem frobenius_quotient_homogeneous (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (frobeniusDifferenceQuotient p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    weighted_homogeneous_sub (weighted_homogeneous_expand p h) (by simpa using h.pow p)
  unfold frobeniusDifferenceQuotient
  exact is_weighted_homogeneous_sum2 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))

section Expansion
variable {R : Type*} [CommRing R]

def affineExpansionCoeff (T : ℕ) (u v : R) (Q : Polynomial R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (T + 1), Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)

theorem affine_coeff_zero_of_gt {T j : ℕ} (hj : T < j) (u v : R) (Q : Polynomial R) : affineExpansionCoeff T u v Q j = 0 := by
  unfold affineExpansionCoeff
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp

theorem scaled_eq_affine_expansion {T : ℕ} (u v : R) {Q : Polynomial R} (hQ : Q.natDegree ≤ T) :
    Polynomial.C (u ^ T) * Q = ∑ j ∈ Finset.range (T + 1),
      Polynomial.C (affineExpansionCoeff T u v Q j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  set om := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hQ' : Q = ∑ i ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range' (T + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hX : Polynomial.C u * Polynomial.X = om + Polynomial.C (-v) := by
    rw [hom, map_neg]
    ring
  have key : ∀ i ∈ Finset.range (T + 1), Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)) *
        om ^ j := by
    intro i hi
    have hiAux2 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : u ^ T = u ^ (T - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel hiAux2]
    have h1 : Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        Polynomial.C (Q.coeff i * u ^ (T - i)) * (Polynomial.C u * Polynomial.X) ^ i := by
      rw [hu, mul_pow]
      simp only [map_mul, map_pow]
      ring
    rw [h1, hX, add_pow, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ T + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [hQ']
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [affineExpansionCoeff, map_sum, Finset.sum_mul]

def affineExpansionCoeffLinear (T : ℕ) (u v : R) (j : ℕ) : Polynomial R →ₗ[R] R where
  toFun Q := affineExpansionCoeff T u v Q j
  map_add' Q₁ Q₂ := by simp only [affineExpansionCoeff, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [affineExpansionCoeff, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end Expansion

section Auxiliary24
variable (p : ℕ) [Fact p.Prime]

theorem directional_derivative_pow_p (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    reducedDirectionalDerivative p l m Ψ ^ p = C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * pderiv 0 (reducePolynomial p Ψ) ^ p +
      C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * pderiv 1 (reducePolynomial p Ψ) ^ p := by
  have : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  have hc : ∀ t : ZMod p, (C (algebraMap (ZMod p) (ResidueFieldClosure p) t) : BivariatePolynomial p) ^ p =
      C (algebraMap (ZMod p) (ResidueFieldClosure p) t) := by
    intro t
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  rw [reducedDirectionalDerivative, add_pow_char, mul_pow, mul_pow, hc, hc]

theorem directional_auxiliary_linear_eq (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    directionalAuxiliaryLinear p a b l m Ψ = Polynomial.C (reducedDirectionalDerivative p l m Ψ ^ p) * Polynomial.X + Polynomial.C
      (C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * (C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Ψ) -
        C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * (C (a : ResidueFieldClosure p) * X 0 ^ p *
            reducedFrobeniusQuotient p Ψ)) := by
  rw [directional_derivative_pow_p]
  simp only [directionalAuxiliaryLinear, firstAuxiliaryLinear, secondAuxiliaryLinear, map_add, map_sub, map_mul]
  ring

theorem directional_coefficient_weights {a b δ : ℕ} (l m : ZMod p) {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : Φ.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) δ) (ha : a ≤ δ) (hb : b ≤ δ) (hCases : a = b ∨ l * m = 0) :
    ∃ g : ℕ, (reducedDirectionalDerivative p l m Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) g ∧
      (C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * (C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Φ) -
        C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * (C (a : ResidueFieldClosure p) * X 0 ^ p *
            reducedFrobeniusQuotient p Φ)).IsWeightedHomogeneous
          (ArithmeticCore.Roth2.wt a b) (p * g + p * (a + b)) := by
  have hP : (reducePolynomial p Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) δ := weighted_homogeneous_map2 _ hΦ
  have hX : (pderiv 0 (reducePolynomial p Φ)).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (δ - a) := by
    simpa [ArithmeticCore.Roth2.wt] using weighted_homogeneous_pderiv hP 0
  have hY : (pderiv 1 (reducePolynomial p Φ)).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (δ - b) := by
    simpa [ArithmeticCore.Roth2.wt] using weighted_homogeneous_pderiv hP 1
  have hc : (reducedFrobeniusQuotient p Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (p * δ) :=
    weighted_homogeneous_map2 _ (frobenius_quotient_homogeneous p hΦ)
  have hA : (C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Φ).IsWeightedHomogeneous
      (ArithmeticCore.Roth2.wt a b) (p * b + p * δ) :=
    weighted_homogeneous_of_degree_eq
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (ResidueFieldClosure p)
          (ArithmeticCore.Roth2.wt a b) 1).pow p)).mul hc)
      (by simp [ArithmeticCore.Roth2.wt])
  have hB : (C (a : ResidueFieldClosure p) * X 0 ^ p * reducedFrobeniusQuotient p Φ).IsWeightedHomogeneous
      (ArithmeticCore.Roth2.wt a b) (p * a + p * δ) :=
    weighted_homogeneous_of_degree_eq
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (ResidueFieldClosure p)
          (ArithmeticCore.Roth2.wt a b) 0).pow p)).mul hc)
      (by simp [ArithmeticCore.Roth2.wt])
  rcases hCases with hab | hlm
  · refine ⟨δ - a, ?_, ?_⟩
    · rw [reducedDirectionalDerivative]
      exact (weighted_homogeneous_C_mul hX _).add
        (weighted_homogeneous_C_mul (weighted_homogeneous_of_degree_eq hY (by rw [hab])) _)
    · refine weighted_homogeneous_sub
        (weighted_homogeneous_C_mul (weighted_homogeneous_of_degree_eq hA ?_) _)
        (weighted_homogeneous_C_mul (weighted_homogeneous_of_degree_eq hB ?_) _)
      · zify [ha]
        ring
      · subst hab
        zify [ha]
        ring
  · rcases mul_eq_zero.1 hlm with hl | hm
    · refine ⟨δ - b, ?_, ?_⟩
      · rw [reducedDirectionalDerivative]
        simp only [hl, map_zero, zero_mul, zero_add]
        exact weighted_homogeneous_C_mul hY _
      · simp only [hl, map_zero, zero_mul, zero_sub]
        exact weighted_homogeneous_neg (weighted_homogeneous_C_mul
          (weighted_homogeneous_of_degree_eq hB (by zify [hb]; ring)) _)
    · refine ⟨δ - a, ?_, ?_⟩
      · rw [reducedDirectionalDerivative]
        simp only [hm, map_zero, zero_mul, add_zero]
        exact weighted_homogeneous_C_mul hX _
      · simp only [hm, map_zero, zero_mul, sub_zero]
        exact weighted_homogeneous_C_mul (weighted_homogeneous_of_degree_eq hA (by zify [ha]; ring)) _

theorem isUnit_of_weight_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h : BivariatePolynomial p}
    (hh : h.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) 0) (hNonzero : h ≠ 0) : IsUnit h := by
  have hC : h = C (h.coeff 0) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · by_contra hcd
      have hw := hh hcd
      rw [weight_two_variables] at hw
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.1 hw
      refine hd (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp [(Nat.mul_eq_zero.1 h0).resolve_right ha.ne']
      · simp [(Nat.mul_eq_zero.1 h1).resolve_right hb.ne']
  rw [hC]
  exact (isUnit_iff_ne_zero.2 fun h0 => hNonzero (by rw [hC, h0, map_zero])).map C

def to_exp_poly (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2

theorem toFinsupp_injective2 : Function.Injective to_exp_poly := by
  intro q q' h
  have h0 := congrArg (fun d => d 0) h
  have h1 := congrArg (fun d => d 1) h
  simp [to_exp_poly] at h0 h1
  exact Prod.ext h0 h1

def auxiliaryCoeffExponents (a b E j : ℕ) : Finset (ℕ × ℕ) :=
  if p * (a + b) * j ≤ E then
    (Finset.range (E - p * (a + b) * j + 1) ×ˢ Finset.range (E - p * (a + b) * j + 1)).filter
      fun q => a * q.1 + b * q.2 = E - p * (a + b) * j
  else ∅

abbrev AuxiliaryCoordinates (a b E T : ℕ) : Type := (j : Fin (T + 1)) → auxiliaryCoeffExponents p a b E j → ResidueFieldClosure p

def auxiliaryCoeffOfCoords (a b E T : ℕ) (f : AuxiliaryCoordinates p a b E T) (j : Fin (T + 1)) : BivariatePolynomial p :=
  ∑ q : auxiliaryCoeffExponents p a b E j, monomial (to_exp_poly q.1) (f j q)

def auxiliaryPolynomialOfCoords (a b E T : ℕ) : AuxiliaryCoordinates p a b E T →ₗ[ResidueFieldClosure p] AuxiliaryPolynomial2 p where
  toFun f := ∑ j : Fin (T + 1), Polynomial.monomial (j : ℕ) (auxiliaryCoeffOfCoords p a b E T f j)
  map_add' f g := by simp [auxiliaryCoeffOfCoords, Finset.sum_add_distrib]
  map_smul' c f := by simp [auxiliaryCoeffOfCoords, Finset.smul_sum, Polynomial.smul_monomial, MvPolynomial.smul_monomial]

variable {p}

theorem power_coordinate_map_coeff {a b E T : ℕ} (f : AuxiliaryCoordinates p a b E T) (j : Fin (T + 1)) :
    (auxiliaryPolynomialOfCoords p a b E T f).coeff j = auxiliaryCoeffOfCoords p a b E T f j := by
  simp only [auxiliaryPolynomialOfCoords, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg fun h => hij (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem power_coordinate_map_coeff_of_gt {a b E T : ℕ} (f : AuxiliaryCoordinates p a b E T) {j : ℕ} (hj : T < j) :
    (auxiliaryPolynomialOfCoords p a b E T f).coeff j = 0 := by
  simp only [auxiliaryPolynomialOfCoords, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

theorem power_coordinate_map_homogeneous {a b E T : ℕ} (f : AuxiliaryCoordinates p a b E T) :
    IsWeightedHomogeneousInAuxiliary p a b E (auxiliaryPolynomialOfCoords p a b E T f) := by
  intro j
  by_cases hjT : j < T + 1
  · have hc : (auxiliaryPolynomialOfCoords p a b E T f).coeff j = auxiliaryCoeffOfCoords p a b E T f ⟨j, hjT⟩ :=
      power_coordinate_map_coeff f ⟨j, hjT⟩
    rw [hc]
    constructor
    · refine is_weighted_homogeneous_sum2 _ _ fun q _ => isWeightedHomogeneous_monomial _ _ _ ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold auxiliaryCoeffExponents at hq
      split_ifs at hq with hE
      · rw [Finset.mem_filter] at hq
        rw [weight_two_variables, ← hq.2]
        simp [to_exp_poly, mul_comm]
      · simp at hq
    · intro hE
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold auxiliaryCoeffExponents at hq
      rw [if_neg (by omega)] at hq
      simp at hq
  · rw [power_coordinate_map_coeff_of_gt f (by omega)]
    exact ⟨weighted_homogeneous_of_eq_zero rfl _, fun _ => rfl⟩

theorem power_coordinate_map_degree_le {a b E T : ℕ} (f : AuxiliaryCoordinates p a b E T) :
    (auxiliaryPolynomialOfCoords p a b E T f).natDegree ≤ T :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hj => power_coordinate_map_coeff_of_gt f (by exact_mod_cast hj)

theorem power_coordinate_map_ne_zero {a b E T : ℕ} {f : AuxiliaryCoordinates p a b E T} (hf : f ≠ 0) :
    auxiliaryPolynomialOfCoords p a b E T f ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hj
  intro h0
  apply hq
  have hc := congrArg (fun P : AuxiliaryPolynomial2 p => (P.coeff j).coeff (to_exp_poly q.1)) h0
  simp only [power_coordinate_map_coeff, Polynomial.coeff_zero, MvPolynomial.coeff_zero, auxiliaryCoeffOfCoords, coeff_sum,
    coeff_monomial] at hc
  rw [Finset.sum_eq_single q] at hc
  · simpa using hc
  · intro q' _ hq'
    rw [if_neg fun he => hq' (Subtype.ext (toFinsupp_injective2 he))]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem auxiliary_coordinates_finrank (a b E T : ℕ) : Module.finrank (ResidueFieldClosure p) (AuxiliaryCoordinates p a b E T) =
    ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then weightedExponentPairCount a b (E - p * (a + b) * j) else 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (auxiliaryCoeffExponents p a b E j).card) (T + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold auxiliaryCoeffExponents weightedExponentPairCount
  split_ifs <;> simp

theorem affine_coeff_weighted_homogeneous {a b E T wt2 j : ℕ} {u v : BivariatePolynomial p} {Q :
    AuxiliaryPolynomial2 p} (hQ : IsWeightedHomogeneousInAuxiliary p a b E Q)
    (hu : u.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) wt2)
    (hWitness : v.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (wt2 + p * (a + b))) (hj : j ≤ T) :
    (affineExpansionCoeff T u v Q j).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (E + T * wt2 - j * (wt2 + p * (a + b))) := by
  unfold affineExpansionCoeff
  refine is_weighted_homogeneous_sum2 _ _ fun i hi => ?_
  have hiAux2 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hji : j ≤ i
  swap
  · exact weighted_homogeneous_of_eq_zero (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) _
  by_cases hE : p * (a + b) * i ≤ E
  swap
  · exact weighted_homogeneous_of_eq_zero (by rw [(hQ i).2 (by omega)]; simp) _
  have hc : ((i.choose j : ℕ) : BivariatePolynomial p).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) 0 := by
    rw [← map_natCast (C : ResidueFieldClosure p →+* BivariatePolynomial p)]
    exact isWeightedHomogeneous_C _ _
  refine weighted_homogeneous_of_degree_eq ((((hQ i).1.mul (hu.pow (T - i))).mul hc).mul
    ((weighted_homogeneous_neg hWitness).pow (i - j))) ?_
  simp only [smul_eq_mul, add_zero]
  have h1 : j * wt2 ≤ T * wt2 := Nat.mul_le_mul_right wt2 hj
  have h2 : p * (a + b) * j ≤ p * (a + b) * i := Nat.mul_le_mul_left _ hji
  have h3 : j * (wt2 + p * (a + b)) ≤ E + T * wt2 := by nlinarith
  zify [hE, hiAux2, hji, h3]
  ring

end Auxiliary24

theorem exists_ne_zero_in_ker_of_finrank_lt {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : V →ₗ[k] W)
    (h : Module.finrank k W < Module.finrank k V) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range F).finrank_le
  have hk : 0 < Module.finrank k (LinearMap.ker F) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨x, fun h0 => hx ((Submodule.coe_eq_zero).1 h0), LinearMap.mem_ker.1 x.2⟩

theorem exists_divisible_auxiliary_polynomial (hConstruction10 : LinearDivisibilityCriterion) (hDegreeInput8 :
    WeightedAffineExpansion) (hIndependenceInput : AffineCoefficientDivisibility) : DivisibleAuxiliaryExistence := by
  intro p _ a b δ E T n l m Φ ha hb hab hdvd _ hΦ hNonzero hrel hCases hCount
  have hh : (reducePolynomial p Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) δ := weighted_homogeneous_map2 _ hΦ
  have hlt : Module.finrank (ResidueFieldClosure p) ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → ResidueFieldClosure p) <
      Module.finrank (ResidueFieldClosure p) (AuxiliaryCoordinates p a b E T) := by
    rw [auxiliary_coordinates_finrank, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (n - j) * (δ / (a * b))) (T + 1)]
    exact hCount
  by_cases hu : IsUnit (reducePolynomial p Φ)
  · obtain ⟨f, hf, -⟩ := exists_ne_zero_in_ker_of_finrank_lt
      (0 : AuxiliaryCoordinates p a b E T →ₗ[ResidueFieldClosure p] ((j : Fin (T + 1)) →
          Fin (p * (n - j) * (δ / (a * b))) → ResidueFieldClosure p)) hlt
    exact ⟨auxiliaryPolynomialOfCoords p a b E T f, power_coordinate_map_ne_zero hf, power_coordinate_map_homogeneous f,
        power_coordinate_map_degree_le f,
      0, 0, 0, fun _ => 0, weighted_homogeneous_of_eq_zero rfl 0, isRelPrime_zero_left.2 hu,
      fun _ => dvd_zero _, by simp⟩
  have hδ : δ ≠ 0 := fun h0 => hu (isUnit_of_weight_zero p ha hb (h0 ▸ hh) hNonzero)
  have hab' : a * b ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have hDeltaA : a ≤ δ := le_trans (Nat.le_mul_of_pos_right a hb) hab'
  have hDeltaAux19 : b ≤ δ := le_trans (Nat.le_mul_of_pos_left b ha) hab'
  obtain ⟨g, hg, hWitness⟩ := directional_coefficient_weights p l m hΦ hDeltaA hDeltaAux19 hCases
  rw [directional_auxiliary_linear_eq]
  have hHom2 : (reducedDirectionalDerivative p l m Φ ^ p).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (p * g) := by
    simpa using hg.pow p
  have hSumZero3 : IsRelPrime (reducedDirectionalDerivative p l m Φ ^ p) (reducePolynomial p Φ) := hrel.pow_left
  generalize reducedDirectionalDerivative p l m Φ ^ p = u at hHom2 hSumZero3 ⊢
  generalize (C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * (C (b : ResidueFieldClosure p) * X 1 ^ p *
      reducedFrobeniusQuotient p Φ) -
    C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * (C (a : ResidueFieldClosure p) * X 0 ^ p *
        reducedFrobeniusQuotient p Φ)) = v at hWitness ⊢
  choose L hL using fun j : Fin (T + 1) => hConstruction10 p a b δ (p * (n - j))
    (E + T * (p * g) - j * (p * g + p * (a + b))) (reducePolynomial p Φ) ha hb hab hdvd hNonzero hh
  let F := LinearMap.pi fun j : Fin (T + 1) => (L j).comp
    (((affineExpansionCoeffLinear T u v j).restrictScalars (ResidueFieldClosure p)).comp (auxiliaryPolynomialOfCoords p a b E T))
  obtain ⟨f, hf, hF⟩ := exists_ne_zero_in_ker_of_finrank_lt F hlt
  refine ⟨auxiliaryPolynomialOfCoords p a b E T f, power_coordinate_map_ne_zero hf, power_coordinate_map_homogeneous f,
      power_coordinate_map_degree_le f,
    u ^ T, T * (p * g), T, fun j => affineExpansionCoeff T u v (auxiliaryPolynomialOfCoords p a b E T f) j,
    by simpa using hHom2.pow T, hSumZero3.pow_left, fun j => ?_,
    scaled_eq_affine_expansion u v (power_coordinate_map_degree_le f)⟩
  beta_reduce
  by_cases hjT : j ≤ T
  · have hz := congrFun hF ⟨j, by omega⟩
    have := hL ⟨j, by omega⟩ _ (affine_coeff_weighted_homogeneous (power_coordinate_map_homogeneous f) hHom2 hWitness hjT) hz
    rw [← mul_tsub]
    exact this
  · rw [affine_coeff_zero_of_gt (by omega)]
    exact dvd_zero _

end ArithmeticCore.Roth2.MonicPolynomialData
