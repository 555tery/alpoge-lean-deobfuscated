/- Reading edition
Relates valuations of a number field to an extended complex valuation, shows Fricke
function values are integral, and deduces that a reduction-preserving automorphism acts
modulo p as a conjugate of a CM stabilizer element.
-/

module
public import P.Consequences.F.FrickeCongruenceFromOrbitPolynomials
public import P.Consequences.A.AlgebraicValuesAtCMPoints
public import P.Consequences.E.EllipticFrickeOrbitSeparation
public import P.Consequences.E.EllipticReferencePointStabilizers
import P.Consequences.T.TorsionWeierstrassModularTransformation
import P.Consequences.F.FrickeCyclotomicSeriesAction
import P.Consequences.W.WpDifferenceUnitsFromOrbitProducts
import P.Consequences.O.OrbitPolynomialQExpansionIntegrality
import P.Consequences.S.SmallFamilyMatrixAgreementRigidity
import P.Consequences.M.ModularInvariantPolynomialWrappers
import P.Consequences.J.JInvariantCorePropertiesBundle
import P.Consequences.M.ModularJSurjectivityAndOrbits
import P.Consequences.M.ModularJAtEllipticFixedPoints
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section DistanceBounds

private theorem orbitPolynomialIntegral_holds : orbitPolynomialIntegral :=
  orbit_polynomial_integral exists_polynomial_in_j

private theorem latticeJ_eq_j : latticeJEqJ := j_invariant_core_properties.2.2.2

private lemma sl_two_reduction_mul3 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma sl_two_reduction_mul_inv {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← sl_two_reduction_mul3, mul_inv_cancel]
  simp

private lemma sl_two_reduction_inv_mul {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← sl_two_reduction_mul3, inv_mul_cancel]
  simp

private lemma sl_two_reduction_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ b ≠ 0 := by
  intro h
  apply hb
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, sl_two_reduction_inv_mul, one_mulVec, mulVec_zero] using this

private lemma fricke_function_sl_two_smul (k : Fin 3) {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 2 → ZMod p) (τ : ℍ) :
    frickeFunction k p b (g • τ) = frickeFunction k p ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ := by
  have h := fricke_invariance k p g ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ
  rwa [mulVec_mulVec, sl_two_reduction_mul_inv, one_mulVec] at h

end DistanceBounds

section NumberFieldBounds5

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma order_nonneg_iff_valuation_le_one (x : L) : 0 ≤ projectiveVanishingOrder w x ↔ w.valuation L x ≤ 1 := by
  unfold projectiveVanishingOrder
  by_cases hx : w.valuation L x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma order_pos_iff_valuation_lt_one2 {x : L} (hx : x ≠ 0) : 0 < projectiveVanishingOrder w x ↔ w.valuation L x < 1 := by
  have hNonzero : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold projectiveVanishingOrder
  rw [neg_pos, WithZero.log_lt_iff_lt_exp hNonzero, WithZero.exp_zero]

private lemma eq_one_of_mul_eq_one_of_le_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_nat_cast_le_one (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (n : 𝓞 L)

theorem valuations_eq_one_of_order_six_mul_eq_zero {p : ℕ} (hp : p ≠ 0) (hOrderWSixP : projectiveVanishingOrder w (6 * p : L) = 0) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have hNonzero : w.valuation L (6 * p : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp))
  have h6 : w.valuation L (6 * p : L) = 1 := by
    unfold projectiveVanishingOrder at hOrderWSixP
    rw [← WithZero.exp_log hNonzero, neg_eq_zero.1 hOrderWSixP, WithZero.exp_zero]
  have h2 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast valuation_nat_cast_le_one w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast valuation_nat_cast_le_one w 3
  have hThreePLeOne : w.valuation L (3 * p : L) ≤ 1 := by exact_mod_cast valuation_nat_cast_le_one w (3 * p)
  have h2' : w.valuation L (2 : L) = 1 :=
    eq_one_of_mul_eq_one_of_le_one h2 hThreePLeOne (by rw [← map_mul, show (2 : L) * (3 * p) = 6 * p by ring, h6])
  have hValThreeP : w.valuation L (3 * p : L) = 1 :=
    eq_one_of_mul_eq_one_of_le_one hThreePLeOne h2 (by rw [← map_mul, show (3 * p : L) * 2 = 6 * p by ring, h6])
  rw [map_mul] at hValThreeP
  exact ⟨h2', eq_one_of_mul_eq_one_of_le_one h3 (valuation_nat_cast_le_one w p) hValThreeP,
    eq_one_of_mul_eq_one_of_le_one (valuation_nat_cast_le_one w p) h3 (by rw [mul_comm]; exact hValThreeP)⟩

end NumberFieldBounds5

theorem cyclotomic_le_integer_map {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ}
    {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    cyclotomicIntegers p ≤ (w.valuation L).integer.map ι := by
  unfold cyclotomicIntegers
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hι := hζ.map_of_injective ι.injective
  have hPowBound8 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one hPowBound8
  refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
  change w.valuation L (ζ ^ i) ≤ 1
  rw [map_pow]
  refine pow_le_one' (not_lt.1 fun h => ?_) _
  have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
  rw [← map_pow, hζ.pow_eq_one, map_one] at h1
  exact lt_irrefl _ h1

section ExtendsTensorValuation

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v' : Valuation K ℝ≥0}

private lemma ext_valuation_le_one_iff (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [hLimit4 x hx, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos, order_nonneg_iff_valuation_le_one]

private lemma ext_valuation_lt_one_iff (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ < 1 ↔ w.valuation L x < 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [hLimit4 x hx, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos, order_pos_iff_valuation_lt_one2 w hx]

private lemma ext_valuation_eq_one (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v') {x : L} (hx : w.valuation L x = 1) :
    v' ⟨ι x, hK x⟩ = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [hLimit4 x hx0]
  simp [projectiveVanishingOrder, hx]

private lemma cyclotomic_integers_mem_and_valuation_le_one (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v') {p : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∀ z ∈ cyclotomicIntegers p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (cyclotomic_le_integer_map (ι := ι) (w := w) hζ hz)
  exact ⟨hK y, (ext_valuation_le_one_iff hLimit4 y).2 hy⟩

private lemma frickeScale_valuation_eq_one (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v') {p : ℕ} [Fact p.Prime]
    (hOrderWSixP : projectiveVanishingOrder w (6 * p : L) = 0) (k : Fin 3) : v' (frickeScale k p : K) = 1 := by
  obtain ⟨h2, h3, hp⟩ := valuations_eq_one_of_order_six_mul_eq_zero w (Fact.out : p.Prime).ne_zero hOrderWSixP
  have h12 : w.valuation L (12 : L) = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, h2, h3]
    simp
  have hm : w.valuation L (frickeScale k p : L) = 1 := by
    simp [frickeScale, h12, hp]
  have e : (frickeScale k p : K) = ⟨ι (frickeScale k p : L), hK _⟩ :=
    Subtype.ext (by simp)
  rw [e]
  exact ext_valuation_eq_one hLimit4 hm

end ExtendsTensorValuation

variable {L : Type} [Field L] [NumberField L]

theorem exists_ext_valuation_with_cm_data (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), ValuationExtendsPrimeOrder ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → ContainsEllipticModularValues K p c := by
  have hScale := wp_difference_units_of_orbits orbitPolynomialIntegral_holds j_surjective_and_orbits
  obtain ⟨S₀, hSZero, hSZeroBound5, hS0Spec2⟩ := cm_values_finite_algebraic fricke_invariance
    fricke_integral_expansion hScale orbitPolynomialIntegral_holds exists_esymm_polynomial_in_j2 latticeJ_eq_j p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, hSOneBound3, hSetAux4⟩ := cm_values_finite_algebraic fricke_invariance
    fricke_integral_expansion hScale orbitPolynomialIntegral_holds exists_esymm_polynomial_in_j2 latticeJ_eq_j p (c := 1728)
    (Or.inr rfl)
  have hSBound3 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [hSZeroBound5 s hs, hSOneBound3 s hs]
  obtain ⟨K, hK, v', hSK, hLimit4⟩ := exists_subfield_extending_valuation ι w (S₀ ∪ S₁) (hSZero.union hS₁) hSBound3
  refine ⟨K, hK, v', hLimit4, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (hS0Spec2 γ k a b).1), hSK (Set.mem_union_left _ (hS0Spec2 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (hSetAux4 γ k a b).1),
      hSK (Set.mem_union_right _ (hSetAux4 γ k a b).2)⟩

variable {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {isAction_right : L}
  {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

theorem frickeValue_integral (hζ : IsPrimitiveRoot ζ p) (hOrderWSixP : projectiveVanishingOrder w (6 * p : L) = 0)
    (hTauIdent : ι isAction_right = modularJ τ) (hValAux3 : w.valuation L isAction_right ≤ 1) (hξ : ∀ k b, ι (ξ k b) = frickeFunction k p b τ)
    (k : Fin 3) {b : Fin 2 → ZMod p} (hb : b ≠ 0) : w.valuation L (ξ k b) ≤ 1 := by
  obtain ⟨K, hK, v', hLimit4, -⟩ := exists_ext_valuation_with_cm_data ι w p
  have h₁ : ∀ b, frickeFunction k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, frickeFunction k p b (g • τ) ∈ K := fun g b => by
    rw [fricke_function_sl_two_smul]
    exact h₁ _
  have hj : modularJ τ ∈ K := by
    rw [← hTauIdent]
    exact hK _
  have hWitness : v' ⟨_, hj⟩ ≤ 1 := by
    have e : (⟨_, hj⟩ : K) = ⟨ι isAction_right, hK isAction_right⟩ := Subtype.ext hTauIdent.symm
    rw [e]
    exact (ext_valuation_le_one_iff hLimit4 isAction_right).2 hValAux3
  obtain ⟨g, hg⟩ := exists_sl_fricke_congr_of_j_congr fricke_invariance fricke_integral_expansion orbitPolynomialIntegral_holds k K v'
    (cyclotomic_integers_mem_and_valuation_le_one hLimit4 hζ) (frickeScale_valuation_eq_one hLimit4 hOrderWSixP k) h₁ h₀ hj hj hWitness hWitness (by simp)
  have h := (hg _ (sl_two_reduction_mul_vec_ne_zero g hb)).1
  have e : (⟨_, h₀ g _⟩ : K) = ⟨ι (ξ k b), hK _⟩ :=
    Subtype.ext (by
      change frickeFunction k p _ (g • τ) = ι (ξ k b)
      rw [hξ]
      exact fricke_invariance k p g b τ)
  rw [e] at h
  exact (ext_valuation_le_one_iff hLimit4 _).1 h

private lemma modular_j_special_point {c : ℕ} (hc : c = 0 ∨ c = 1728) : modularJ (ellipticReferencePoint c) = c := by
  rcases hc with rfl | rfl
  · rw [elliptic_reference_zero_eq_rho, modular_j_rho_eq_zero, Nat.cast_zero]
  · have e : ellipticReferencePoint 1728 = UpperHalfPlane.I := by simp [ellipticReferencePoint]
    rw [e, modular_j_I_eq_1728, Nat.cast_ofNat]

private lemma valuation_le_one_of_is_integral7 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, hQ2, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, hQ2.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

theorem frobenius_conj_stabilizer_at_cm (hp : 7 ≤ p) (hζ : IsPrimitiveRoot ζ p)
    (hOrderWSixP : projectiveVanishingOrder w (6 * p : L) = 0) (hTauIdent : ι isAction_right = modularJ τ) (hξ : ∀ k b, ι (ξ k b) = frickeFunction k p b τ)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (isAction_right - c) < 1) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hSigma13 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) :
    ∃ g U : SL(2, ℤ), U ∈ ellipticStabilizer c ∧ M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨K, hK, v', hLimit4, hValuedFieldSpec⟩ := exists_ext_valuation_with_cm_data ι w p
  have hSpecialJSpec := hValuedFieldSpec c hc
  set k := ellipticFrickeIndex c with hk
  set τ₀ := ellipticReferencePoint c with hTauHalf
  have hJAtTau : modularJ τ₀ = c := modular_j_special_point hc
  have h₁ : ∀ b, frickeFunction k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, frickeFunction k p b (g • τ₀) ∈ K := fun g b => (hSpecialJSpec g k b b).1
  have hj₁ : modularJ τ ∈ K := by
    rw [← hTauIdent]
    exact hK _
  have hjZero : modularJ τ₀ ∈ K := by
    rw [hJAtTau, ← map_natCast ι c]
    exact hK _
  have hWeightLeFour : w.valuation L (c : L) ≤ 1 := valuation_nat_cast_le_one w c
  have hValAux3 : w.valuation L isAction_right ≤ 1 := by
    have e : isAction_right = (isAction_right - c) + c := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hjc.le hWeightLeFour)
  have hv₁ : v' ⟨_, hj₁⟩ ≤ 1 := by
    have e : (⟨_, hj₁⟩ : K) = ⟨ι isAction_right, hK isAction_right⟩ := Subtype.ext hTauIdent.symm
    rw [e]
    exact (ext_valuation_le_one_iff hLimit4 _).2 hValAux3
  have hv₀ : v' ⟨_, hjZero⟩ ≤ 1 := by
    have e : (⟨_, hjZero⟩ : K) = ⟨ι (c : L), hK _⟩ := Subtype.ext (by simp [hJAtTau])
    rw [e]
    exact (ext_valuation_le_one_iff hLimit4 _).2 hWeightLeFour
  have hd : v' (⟨_, hj₁⟩ - ⟨_, hjZero⟩) < 1 := by
    have e : (⟨_, hj₁⟩ - ⟨_, hjZero⟩ : K) = ⟨ι (isAction_right - c), hK _⟩ :=
      Subtype.ext (by simp [hTauIdent, hJAtTau])
    rw [e]
    exact (ext_valuation_lt_one_iff hLimit4 _).2 hjc
  obtain ⟨g, hg⟩ := exists_sl_fricke_congr_of_j_congr fricke_invariance fricke_integral_expansion orbitPolynomialIntegral_holds k K v'
    (cyclotomic_integers_mem_and_valuation_le_one hLimit4 hζ) (frickeScale_valuation_eq_one hLimit4 hOrderWSixP k) h₁ h₀ hj₁ hjZero hv₁ hv₀ hd
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set ParameterInputIndex : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with hIntegrable
  have hMulInv6 : G * ParameterInputIndex = 1 := sl_two_reduction_mul_inv g
  have hInvMulVecNeZero : ∀ b, b ≠ 0 → ParameterInputIndex *ᵥ b ≠ 0 := fun b hb => sl_two_reduction_mul_vec_ne_zero g⁻¹ hb
  have hDistEq : ∀ b, frickeFunction k p b (g • τ₀) = frickeFunction k p (ParameterInputIndex *ᵥ b) τ₀ :=
    fun b => fricke_function_sl_two_smul k g b τ₀
  have hint : ∀ b, b ≠ 0 → w.valuation L (ξ k b) ≤ 1 := by
    intro b hb
    obtain ⟨hle, hlt⟩ := hg b hb
    have e : (⟨ι (ξ k b), hK _⟩ : K) = (⟨_, h₁ b⟩ - ⟨_, h₀ g b⟩) + ⟨_, h₀ g b⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hξ k b)
    have h1 : v' ⟨ι (ξ k b), hK _⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    exact (ext_valuation_le_one_iff hLimit4 _).1 h1
  have hApprox2 : ∀ a, a ≠ 0 → v' (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) < 1 := by
    intro a ha
    have e : (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩ : K) = ⟨ι (ξ k (M *ᵥ a) - ξ k a), hK _⟩ :=
      Subtype.ext (by simp [hξ])
    rw [e, ext_valuation_lt_one_iff hLimit4]
    have := hσ _ (hint a ha)
    rwa [hSigma13] at this
  have hSixP : v' ((6 * p : ℕ) : K) = 1 := by
    obtain ⟨h2, h3, hAux3⟩ := valuations_eq_one_of_order_six_mul_eq_zero w hp0 hOrderWSixP
    have hw : w.valuation L ((6 * p : ℕ) : L) = 1 := by
      push_cast
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, h2, h3, hAux3]
      simp
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    rw [e]
    exact ext_valuation_eq_one hLimit4 hw
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ ellipticStabilizer c,
      ParameterInputIndex *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (ParameterInputIndex *ᵥ a) := by
    intro a ha
    by_contra hNonzero
    push Not at hNonzero
    obtain ⟨hne', m, hy⟩ := elliptic_fricke_orbit_separation exists_polynomial_in_j
      (hInvMulVecNeZero a ha) (hInvMulVecNeZero _ (hM a ha)) hNonzero
    obtain ⟨-, hValA2⟩ := hg a ha
    obtain ⟨-, hValBound6⟩ := hg (M *ᵥ a) (hM a ha)
    rw [← hDistEq, ← hDistEq] at hne' hy
    set D : K := ⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₀ g a⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have hDLt : v' D < 1 := by
      have e : D = (⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₁ (M *ᵥ a)⟩) +
          ((⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) + (⟨_, h₁ a⟩ - ⟨_, h₀ g a⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (hApprox2 a ha) hValA2)
      rw [Valuation.map_sub_swap]
      exact hValBound6
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have hYProperty : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (frickeFunction k p (M *ᵥ a) (g • τ₀) - frickeFunction k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have hYBound11 : v' Y ≤ 1 :=
      valuation_le_one_of_is_integral7 v' (cyclotomic_integers_mem_and_valuation_le_one hLimit4 hζ) Y.2 (by rw [hYProperty]; exact hy)
    have hDegreeAux2 : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have hVal2 := congrArg v' hDegreeAux2
    rw [map_mul, map_pow, hSixP, one_pow] at hVal2
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left hYBound11 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne hVal2
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * ParameterInputIndex := by
    intro U
    rw [sl_two_reduction_mul3, sl_two_reduction_mul3]
  set μ := (ellipticStabilizer c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (elliptic_stabilizer_card_le_six c)
  obtain ⟨U', hUPrime2, hMU⟩ := matrix_agreement_rigidity p μ M 1 hp hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (one_mem_elliptic_stabilizer c), by simp [ha]⟩
    · obtain ⟨U, hU, hGramZero⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← hGramZero, mulVec_mulVec, hMulInv6,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hUPrime2
  exact ⟨g, U, hU, by rw [hMU, Matrix.mul_one]⟩

end ArithmeticResults.DegreeTheory
