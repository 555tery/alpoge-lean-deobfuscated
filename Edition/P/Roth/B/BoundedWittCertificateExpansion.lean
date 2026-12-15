/- Reading edition
Combines exact coordinate weights, directional expansions and relatively prime derivative
identities to express a scaled certificate in the first two Witt coordinates with bounded
coefficient weights.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
public import P.CoordinateModels.W.WeightSubmoduleMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

theorem coord_weight_zero (i : Fin 2) : coordWeight p (depthTwoCoordIdx i 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1 / p
  rw [Fin.val_zero, zero_add, pow_one, pow_two, div_mul_eq_div_div, div_self hp]

theorem coord_weight_one (i : Fin 2) : coordWeight p (depthTwoCoordIdx i 1) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1
  rw [Fin.val_one]
  exact div_self (pow_ne_zero _ hp)

theorem lower_coord_pow_mem_exact_weight (a b : ℕ) (i : Fin 2) (k : ℕ) :
    (X (depthTwoCoordIdx i 0) ^ k : CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo) ∈
        exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) (k * (realWeights a b i / p)) := by
  have h := weightedHomog_pow_mem (WeightBounds.X_mem_exactWeight (p := p) (K := ResidueFieldClosure p)
      (realWeights a b) (depthTwoCoordIdx i 0)) k
  rw [coord_weight_zero, mul_one_div] at h
  exact h

theorem upper_coord_mem_exact_weight (a b : ℕ) (i : Fin 2) :
    (X (depthTwoCoordIdx i 1) : CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo) ∈ exactWeight p binaryDepthTwo
        (ResidueFieldClosure p) (realWeights a b) (realWeights a b i) := by
  have h := WeightBounds.X_mem_exactWeight (p := p) (K := ResidueFieldClosure p) (realWeights a b) (depthTwoCoordIdx i 1)
  rw [coord_weight_one, mul_one] at h
  exact h

theorem lo_mem_exact_weight {a b w : ℕ} {f : BivariatePolynomial p} (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w) :
    lo p f ∈ exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) ((w : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight (ArithmeticCore.Roth2.wt a b) m = w := hf (mem_support_iff.1 hm)
  have hw' : ((m 0 * a + m 1 * b : ℕ) : ℝ) = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [ArithmeticCore.Roth2.wt]
  have hMon : lo p (monomial m (f.coeff m)) = f.coeff m • (X (depthTwoCoordIdx 0 0) ^ m 0 * X (depthTwoCoordIdx 1 0) ^ m 1) := by
    rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [lo]
  rw [hMon]
  refine Submodule.smul_mem _ _ ?_
  have h := weightedHomog_mul_mem (lower_coord_pow_mem_exact_weight p a b 0 (m 0)) (lower_coord_pow_mem_exact_weight p a b 1 (m 1))
  have e0 : realWeights a b 0 = (a : ℝ) := rfl
  have e1 : realWeights a b 1 = (b : ℝ) := rfl
  have hd : (w : ℝ) / p = (m 0 : ℝ) * (realWeights a b 0 / p) + (m 1 : ℝ) * (realWeights a b 1 / p) := by
    rw [← hw', e0, e1]
    push_cast
    ring
  rw [hd]
  exact h

theorem shifted_mem_exact_weight (a b : ℕ) : weightedWittMinor p a b ∈ exactWeight p binaryDepthTwo
    (ResidueFieldClosure p) (realWeights a b) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hx : ∀ i j : Fin 2, (X (depthTwoCoordIdx i 0) ^ p * X (depthTwoCoordIdx j 1) : CoordPolynomial
      (ResidueFieldClosure p) binaryDepthTwo) ∈
      exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) (realWeights a b i + realWeights a b j) := by
    intro i j
    have h := weightedHomog_mul_mem (lower_coord_pow_mem_exact_weight p a b i p) (upper_coord_mem_exact_weight p a b j)
    have hd : realWeights a b i + realWeights a b j = (p : ℝ) * (realWeights a b i / p) + realWeights a b j := by
      rw [mul_div_cancel₀ _ hp]
    rw [hd]
    exact h
  have e : ((a : ℝ) + b) = realWeights a b 1 + realWeights a b 0 := by
    show (a : ℝ) + b = b + a
    ring
  have e' : ((a : ℝ) + b) = realWeights a b 0 + realWeights a b 1 := rfl
  unfold weightedWittMinor
  refine Submodule.sub_mem _ ?_ ?_
  · rw [mul_assoc, C_mul', e]
    exact Submodule.smul_mem _ _ (hx 1 0)
  · rw [mul_assoc, C_mul', e']
    exact Submodule.smul_mem _ _ (hx 0 1)

theorem certificate_C (a b : ℕ) (f : BivariatePolynomial p) : copyIndex p a b (Polynomial.C f) = lo p f := by
  show Polynomial.eval₂ (lo p).toRingHom (weightedWittMinor p a b) (Polynomial.C f) = lo p f
  rw [Polynomial.eval₂_C]
  rfl

theorem copy_index_mem_exact_weight {a b E : ℕ} {Q : AuxiliaryPolynomial2 p} (hQ : IsWeightedHomogeneousInAuxiliary p a b E Q) :
    copyIndex p a b Q ∈ exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show Polynomial.eval₂ (lo p).toRingHom (weightedWittMinor p a b) Q ∈ _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : Q.coeff i = 0
  · rw [h0, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle : p * (a + b) * i ≤ E := by
      by_contra hlt
      exact h0 ((hQ i).2 (lt_of_not_ge hlt))
    have h1 := weightedHomog_mul_mem (lo_mem_exact_weight p (hQ i).1) (weightedHomog_pow_mem (shifted_mem_exact_weight p a b) i)
    have hd : (E : ℝ) / p = ((E - p * (a + b) * i : ℕ) : ℝ) / p + i * ((a : ℝ) + b) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h1

end

theorem weighted_homogeneous_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro m hm
  rw [coeff_map] at hm
  exact h fun h0 => hm (by rw [h0, map_zero])

theorem is_weighted_homogeneous_pderiv3 {R : Type} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem is_weighted_homogeneous_expand2 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (expand p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hmem : expand p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    rw [φ.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [expand_monomial, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, h (mem_support_iff.1 hm), smul_eq_mul])
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

private theorem frobenius_quotient_is_weighted_homogeneous2 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (frobeniusDifferenceQuotient p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hS : (expand p φ - φ ^ p).IsWeightedHomogeneous w (p * n) := by
    have h1 := is_weighted_homogeneous_expand2 p h
    have h2 := h.pow p
    rw [smul_eq_mul] at h2
    have hmem : expand p φ - φ ^ p ∈ weightedHomogeneousSubmodule ℤ w (p * n) :=
      Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
  have hmem : frobeniusDifferenceQuotient p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    unfold frobeniusDifferenceQuotient
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (hS (mem_support_iff.1 hm))
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

section
variable (p : ℕ) [Fact p.Prime]

theorem witt_coeff_zero_mem_exact_weight (hInitial16 : FirstWittCoordinateFormula) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Φ δ) :
    (wittLiftOfForm p Φ).coeff 0 ∈ exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) ((δ : ℝ) / p) := by
  rw [hInitial16 p Φ]
  exact lo_mem_exact_weight p (weighted_homogeneous_map _ hΦ)

theorem witt_coeff_one_mem_exact_weight (hModel7 : SecondWittCoordinateFormula) {a b δ : ℕ} {Φ :
    MvPolynomial (Fin 2) ℤ} (ha : a ≤ δ) (hb : b ≤ δ)
    (hΦ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Φ δ) :
    (wittLiftOfForm p Φ).coeff 1 ∈ exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) (δ : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hImageSpec4 : (reducePolynomial p Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) δ := weighted_homogeneous_map _ hΦ
  have hPointwise : ∀ i : Fin 2, ArithmeticCore.Roth2.wt a b i ≤ δ →
      lo p (pderiv i (reducePolynomial p Φ)) ^ p * X (depthTwoCoordIdx i 1) ∈ exactWeight p binaryDepthTwo
          (ResidueFieldClosure p) (realWeights a b) (δ : ℝ) := by
    intro i hi
    have h := weightedHomog_mul_mem (weightedHomog_pow_mem (lo_mem_exact_weight p (is_weighted_homogeneous_pderiv3 hImageSpec4 i)) p)
      (upper_coord_mem_exact_weight p a b i)
    have hwi : realWeights a b i = (ArithmeticCore.Roth2.wt a b i : ℝ) := by
      fin_cases i <;> rfl
    have hd : (δ : ℝ) = (p : ℝ) * (((δ - ArithmeticCore.Roth2.wt a b i : ℕ) : ℝ) / p) + realWeights a b i := by
      rw [mul_div_cancel₀ _ hp, hwi, Nat.cast_sub hi]
      ring
    rw [hd]
    exact h
  have hc : lo p (reducedFrobeniusQuotient p Φ) ∈ exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) (δ : ℝ) := by
    have h := lo_mem_exact_weight p (weighted_homogeneous_map (Int.castRingHom (ResidueFieldClosure p))
        (frobenius_quotient_is_weighted_homogeneous2 p hΦ))
    have hd : (δ : ℝ) = ((p * δ : ℕ) : ℝ) / p := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  rw [hModel7 p Φ]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hPointwise 0 ha) (hPointwise 1 hb)) hc

theorem exists_directional_linear_constant (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ∃ v : BivariatePolynomial p, directionalAuxiliaryLinear p a b l m Ψ =
        Polynomial.C (reducedDirectionalDerivative p l m Ψ ^ p) * Polynomial.X + Polynomial.C v := by
  haveI : CharP (ResidueFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueFieldClosure p)).injective p
  haveI : CharP (BivariatePolynomial p) p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) (ResidueFieldClosure p)) p
  refine ⟨C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * (C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Ψ) -
    C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * (C (a : ResidueFieldClosure p) * X 0 ^ p * reducedFrobeniusQuotient p Ψ), ?_⟩
  have hc : ∀ c : ZMod p, (C (algebraMap (ZMod p) (ResidueFieldClosure p) c) : BivariatePolynomial p) ^ p =
      C (algebraMap (ZMod p) (ResidueFieldClosure p) c) := by
    intro c
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have hfr : reducedDirectionalDerivative p l m Ψ ^ p = C (algebraMap (ZMod p) (ResidueFieldClosure p) l) *
      pderiv 0 (reducePolynomial p Ψ) ^ p +
      C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * pderiv 1 (reducePolynomial p Ψ) ^ p := by
    unfold reducedDirectionalDerivative
    rw [add_pow_char, mul_pow, mul_pow, hc, hc]
  rw [hfr]
  simp only [directionalAuxiliaryLinear, firstAuxiliaryLinear, secondAuxiliaryLinear, map_add, map_sub, map_mul, map_neg]
  ring

theorem frobenius_lift_x (i : Fin 2) : wittFrobeniusSubstitution p binaryDepthTwo (ResidueFieldClosure p) (X i) =
    X (depthTwoCoordIdx i 0) ^ p := by
  rw [wittFrobeniusSubstitution, aeval_X]
  show (wittVariables p binaryDepthTwo (ResidueFieldClosure p) i).coeff 0 ^ p ^ 1 = X (depthTwoCoordIdx i 0) ^ p
  rw [pow_one]
  rfl

private theorem lo_X (i : Fin 2) : lo p (X i) = X (depthTwoCoordIdx i 0) := rename_X _ _

theorem scaled_certificate_witt_expansion (hDegreeInput8 : WeightedAffineExpansion) (hIndependenceInput :
    AffineCoefficientDivisibility) (hParameterInput2 : MixedPowerExpansion) (hRelationInput2 :
    AuxiliaryLinearWittIdentities)
    (hInitial16 : FirstWittCoordinateFormula) {a b δ ν T : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {Q : AuxiliaryPolynomial2 p} (l m : ZMod p)
    (hΦ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Φ δ) (hT : Q.natDegree ≤ T)
    (hr : IsRelPrime (reducedDirectionalDerivative p l m Φ) (reducePolynomial p Φ)) (hI :
        HasDivisibleExpansion p a b (reducePolynomial p Φ) (directionalAuxiliaryLinear p a b l m Φ) (p * ν) Q) :
    ∃ A' : ℕ → CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo,
        lo p ((reducedDirectionalDerivative p l m Φ ^ p) ^ T) * copyIndex p a b Q =
      ∑ j ∈ Finset.range (ν + 1), ((wittLiftOfForm p Φ).coeff 0 ^ p) ^ (ν - j) * (wittLiftOfForm p Φ).coeff 1 ^ j * A' j := by
  obtain ⟨v, hWitness⟩ := exists_directional_linear_constant p a b l m Φ
  rw [hWitness] at hI
  obtain ⟨c, hc, -⟩ := hDegreeInput8 p a b 0 T 0 (reducedDirectionalDerivative p l m Φ ^ p) v Q hT
  have hDivEq2 := hIndependenceInput p a b (p * ν) T (reducePolynomial p Φ) (reducedDirectionalDerivative p l
      m Φ ^ p) v c Q (hr.pow_left) hI hT hc
  have hex : ∀ j, ∃ e : BivariatePolynomial p, j ≤ T → c j = reducePolynomial p Φ ^ (p * ν - p * j) * e := by
    intro j
    by_cases hj : j ≤ T
    · obtain ⟨e, he⟩ := hDivEq2 j hj
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  obtain ⟨hX, hY⟩ := hRelationInput2 p a b δ Φ hΦ
  have hom : copyIndex p a b (Polynomial.C (reducedDirectionalDerivative p l m Φ ^ p) * Polynomial.X + Polynomial.C v) =
      (C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * C (b : ResidueFieldClosure p) * X (depthTwoCoordIdx 1 0) ^ p -
          C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * C (a : ResidueFieldClosure p) *
              X (depthTwoCoordIdx 0 0) ^ p) * (wittLiftOfForm p Φ).coeff 1 +
        (C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * C (δ : ResidueFieldClosure p) * X (depthTwoCoordIdx 0 1) -
          C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * C (δ : ResidueFieldClosure p) * X (depthTwoCoordIdx 1 1)) *
              (wittLiftOfForm p Φ).coeff 0 ^ p := by
    rw [← hWitness, directionalAuxiliaryLinear, map_sub, map_mul, map_mul, hX, hY, certificate_C, certificate_C]
    simp only [lo, rename_C]
    ring
  obtain ⟨A', hA'⟩ := hParameterInput2 (CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo)
      ((wittLiftOfForm p Φ).coeff 0 ^ p) ((wittLiftOfForm p Φ).coeff 1)
    (C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * C (b : ResidueFieldClosure p) * X (depthTwoCoordIdx 1 0) ^ p -
      C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * C (a : ResidueFieldClosure p) * X (depthTwoCoordIdx 0 0) ^ p)
    (C (algebraMap (ZMod p) (ResidueFieldClosure p) m) * C (δ : ResidueFieldClosure p) * X (depthTwoCoordIdx 0 1) -
      C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * C (δ : ResidueFieldClosure p) * X (depthTwoCoordIdx 1 1)) ν T
          (fun j => lo p (e j))
  refine ⟨A', ?_⟩
  rw [← hA', ← certificate_C p a b ((reducedDirectionalDerivative p l m Φ ^ p) ^ T), ← map_mul (copyIndex p a b), hc, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjT : j ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcj : lo p (c j) = ((wittLiftOfForm p Φ).coeff 0 ^ p) ^ (ν - j) * lo p (e j) := by
    rw [he j hjT, map_mul, map_pow, ← hInitial16 p Φ, ← pow_mul, mul_tsub]
  rw [map_mul, map_pow, certificate_C, hom, hcj]

end

theorem bounded_witt_certificate_expansion (hHypothesis : WeightProductDividesDegree) (hDegreeInput8 :
    WeightedAffineExpansion) (hIndependenceInput : AffineCoefficientDivisibility) (hParameterInput2 :
    MixedPowerExpansion) (hAuxiliaryInput3 : VariablePowerBezoutIdentity) (hPolynomialInput :
    CoprimeDirectionalPairExistence) (hRelationInput2 : AuxiliaryLinearWittIdentities) (hInitial16 :
    FirstWittCoordinateFormula) (hModel7 : SecondWittCoordinateFormula) (hMatrixConstruction :
    BoundedWeightCoefficientSelection) (hModelAux9 : CertificateWeightBound) (hDirectionCriterion :
    DirectionalLinearAdmissibility) : BoundedWittCertificateExpansion := by
  intro p _ a b δ ν E T Φ Q hΦ hGood hν hSizeBound42 hT hBoundAux4 hiso hind i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hDeltaLtP : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have ha := hΦ.pos
  have hab := hΦ.le
  have hPowLe := hΦ.hundred_le_lam
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, hw₁, hw₂, hr₁, hd₁, hG₁, hr₂, hd₂, hG₂, hr₁₂⟩ :=
    hPolynomialInput p a b δ Φ hΦ hGood hDeltaLtP
  obtain ⟨A₁, h₁⟩ := scaled_certificate_witt_expansion p hDegreeInput8 hIndependenceInput hParameterInput2
      hRelationInput2 hInitial16 l₁ m₁ hΦ.iso hT hr₁ (hind l₁ m₁ hr₁ hd₁)
  obtain ⟨A₂, h₂⟩ := scaled_certificate_witt_expansion p hDegreeInput8 hIndependenceInput hParameterInput2
      hRelationInput2 hInitial16 l₂ m₂ hΦ.iso hT hr₂ (hind l₂ m₂ hr₂ hd₂)
  have hwi : 1 ≤ ArithmeticCore.Roth2.wt a b i := by
    fin_cases i
    · show 1 ≤ a
      omega
    · show 1 ≤ b
      omega
  have hf₁ := (hG₁.pow p).pow T
  have hf₂ := (hG₂.pow p).pow T
  have hlt : T • p • w₁ + T • p • w₂ < ArithmeticCore.Roth2.wt a b i * (p * (2 * δ * T)) + a + b := by
    simp only [smul_eq_mul]
    have e1 : T * (p * w₁) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₁.le)
    have e2 : T * (p * w₂) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₂.le)
    have e3 : p * (2 * δ * T) ≤ ArithmeticCore.Roth2.wt a b i * (p * (2 * δ * T)) := Nat.le_mul_of_pos_left _ hwi
    have hEstimate12 : p * (2 * δ * T) = T * (p * δ) + T * (p * δ) := by ring
    omega
  obtain ⟨A, B, hAB⟩ := hAuxiliaryInput3 p a b _ _ (p * (2 * δ * T)) _ _ i ha (by omega) hΦ.wittAdditionPullback hf₁ hf₂
    hr₁₂.pow_left.pow_left.pow_right.pow_right hlt
  have hF : wittFrobeniusSubstitution p binaryDepthTwo (ResidueFieldClosure p) (X i) ^ (2 * δ * T) * copyIndex p a b Q =
      ∑ j ∈ Finset.range (ν + 1),
      ((wittLiftOfForm p Φ).coeff 0 ^ (p * (ν - j)) * (wittLiftOfForm p Φ).coeff 1 ^ j) * (lo p A * A₁ j + lo p B * A₂ j) := by
    rw [frobenius_lift_x, ← pow_mul, ← lo_X p i, ← map_pow, hAB, map_add, map_mul, map_mul, add_mul, mul_assoc,
      mul_assoc, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  have hPhi := witt_coeff_zero_mem_exact_weight p hInitial16 hΦ.iso
  have hPhiSpec2 := witt_coeff_one_mem_exact_weight p hModel7 (by omega : a ≤ δ) (by omega : b ≤ δ) hΦ.iso
  have hDiff : wittFrobeniusSubstitution p binaryDepthTwo (ResidueFieldClosure p) (X i) ^ (2 * δ * T) * copyIndex p a b Q ∈
      exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) (((2 * δ * T : ℕ) :
          ℝ) * realWeights a b i + (E : ℝ) / p) := by
    refine weightedHomog_mul_mem ?_ (copy_index_mem_exact_weight p hiso)
    rw [frobenius_lift_x, ← pow_mul]
    have h := lower_coord_pow_mem_exact_weight p a b i (p * (2 * δ * T))
    have hd : ((2 * δ * T : ℕ) : ℝ) * realWeights a b i = ((p * (2 * δ * T) : ℕ) : ℝ) * (realWeights a b i / p) := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  have hG : ∀ j, (wittLiftOfForm p Φ).coeff 0 ^ (p * (ν - j)) * (wittLiftOfForm p Φ).coeff 1 ^ j ∈
      exactWeight p binaryDepthTwo (ResidueFieldClosure p) (realWeights a b) (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) :=
    fun j => weightedHomog_mul_mem (weightedHomog_pow_mem hPhi _) (weightedHomog_pow_mem hPhiSpec2 _)
  obtain ⟨A', hAPrimeSpec5, hA'⟩ := hMatrixConstruction p (realWeights a b) ν _
    (fun j => (wittLiftOfForm p Φ).coeff 0 ^ (p * (ν - j)) * (wittLiftOfForm p Φ).coeff 1 ^ j)
    (fun j => lo p A * A₁ j + lo p B * A₂ j) (((2 * δ * T : ℕ) : ℝ) * realWeights a b i + (E : ℝ) / p)
    (fun j => ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) hDiff hG hF
  refine ⟨2 * δ * T, A', hBoundAux4, fun j => ?_, hA'⟩
  refine WeightBounds.relax_weight_bound (fun _ => le_rfl) ?_ (hAPrimeSpec5 j)
  show ((2 * δ * T : ℕ) : ℝ) * realWeights a b i + (E : ℝ) / p - (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) ≤
    (E : ℝ) / p + realWeights a b i * ((2 * δ * T : ℕ) : ℝ) - δ * ν
  have h1 : ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) = ((ν - j : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul]
    field_simp
    try ring
  have h2 : (ν : ℝ) ≤ ((ν - j : ℕ) : ℝ) + j := by exact_mod_cast (by omega : ν ≤ ν - j + j)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
  rw [h1]
  nlinarith [h4]

end ArithmeticCore.Roth2.MonicPolynomialData
