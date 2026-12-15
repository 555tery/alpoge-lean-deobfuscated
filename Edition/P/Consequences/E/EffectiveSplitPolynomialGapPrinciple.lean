/- Reading edition
Derives a gap estimate for products of distinct rational linear factors from an abc height
estimate, with primitive recursive bounds on the required precision and additive error.
-/

module

public import P.Consequences.B.BoundedExponentsForEqualDegreeProducts
public import P.Consequences.R.RationalPolynomialRootHeightBound
public import P.Consequences.P.PrimitiveRecursivePolynomialQuotientBound
public import P.Consequences.I.IntegralPolynomialHeightArithmetic
public import P.Consequences.F.FinitePlaceSupportsAndRootHeights
import P.Consequences.F.FinitePrimeSupportHeightBound
import P.Consequences.I.IntegerSupportLogBoundProof
import P.Consequences.N.NumberFieldAbcConstantLowerBound

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def splitAuxDegreeBound (e H : ℕ) : ℕ := e * (linearFactorExponentBound e H + 1)

def splitAuxCoefficientBound (e H : ℕ) : ℕ := 2 * (((linearFactorExponentBound e H + 1) * (2 *
    H) ^ linearFactorExponentBound e H) ^ e) ^ 2

def splitAbcPrecisionIndex (e H n : ℕ) : ℕ := (n + 1) * (splitAuxDegreeBound e H + 1)

def splitGapErrorBound (e H _n : ℕ) : ℕ :=
  (e + 2) * rationalHeightErrorBound (splitAuxDegreeBound e H) (splitAuxCoefficientBound e H) +
      splitAuxCoefficientBound e H * (H * polynomialQuotientSizeBound e H) ^ e + 1

private theorem primrec_nat_pow2 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_split_aux_degree_bound : Primrec₂ splitAuxDegreeBound :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (primrec_linearFactorExponentBound.comp Primrec.fst Primrec.snd)) :)

private theorem primrec_split_aux_coefficient_bound : Primrec₂ splitAuxCoefficientBound := by
  have hS : Primrec fun p : ℕ × ℕ => linearFactorExponentBound p.1 p.2 := primrec_linearFactorExponentBound.comp Primrec.fst Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => (linearFactorExponentBound p.1 p.2 + 1) * (2 * p.2) ^ linearFactorExponentBound p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.succ.comp hS)
      (primrec_nat_pow2.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hS)
  exact Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_nat_pow2.comp (primrec_nat_pow2.comp hb Primrec.fst) (Primrec.const 2))

theorem primrec_split_abc_precision_index : Primrec (fun t : ℕ × ℕ × ℕ => splitAbcPrecisionIndex t.1 t.2.1 t.2.2) := by
  have hD : Primrec fun t : ℕ × ℕ × ℕ => splitAuxDegreeBound t.1 t.2.1 :=
    primrec_split_aux_degree_bound.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.succ.comp hD)

theorem primrec_split_gap_error_bound : Primrec (fun t : ℕ × ℕ × ℕ => splitGapErrorBound t.1 t.2.1 t.2.2) := by
  have hH : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hK : Primrec fun t : ℕ × ℕ × ℕ => splitAuxCoefficientBound t.1 t.2.1 := primrec_split_aux_coefficient_bound.comp Primrec.fst hH
  have hC : Primrec fun t : ℕ × ℕ × ℕ => rationalHeightErrorBound (splitAuxDegreeBound t.1 t.2.1) (splitAuxCoefficientBound t.1 t.2.1) :=
    primrec_rational_height_error_bound.comp (primrec_split_aux_degree_bound.comp Primrec.fst hH) hK
  have hQ : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 * polynomialQuotientSizeBound t.1 t.2.1 :=
    Primrec.nat_mul.comp hH (primrec_polynomial_quotient_bound.comp Primrec.fst hH)
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) hC)
    (Primrec.nat_mul.comp hK (primrec_nat_pow2.comp hQ Primrec.fst)))

private theorem trunc_count_nonneg {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ truncCount2 f x := by
  unfold truncCount2
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem rational_size_one : RationalPolynomialSize (1 : ℚ[X]) 0 1 := by
  refine ⟨1, one_pos, le_rfl, by simp, fun i => ⟨if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · split_ifs <;> simp
  · split_ifs with h <;> simp [h, Polynomial.coeff_one]

private theorem RationalPolynomialSize.mul' {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : RationalPolynomialSize P e H)
    (hQ : RationalPolynomialSize Q e' H') :
    RationalPolynomialSize (P * Q) (e + e') ((e + 1) * H * H') := by
  obtain ⟨m, hm, hHAux10, hz⟩ := hP
  obtain ⟨m', hm', hmPrimeBound2, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', ?_, ?_⟩
  · calc m * m' ≤ H * H' := Nat.mul_le_mul hHAux10 hmPrimeBound2
      _ ≤ (e + 1) * H * H' := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  · convert hz.mul hz' using 1
    rw [Nat.cast_mul, map_mul]
    ring

private theorem RationalPolynomialSize.pow' {P : ℚ[X]} {e H : ℕ} (hP : RationalPolynomialSize P e H) (k : ℕ) :
    RationalPolynomialSize (P ^ k) (e * k) (((e + 1) * H) ^ k) := by
  obtain ⟨m, hm, hHAux10, hz⟩ := hP
  refine ⟨m ^ k, pow_pos hm k,
    Nat.pow_le_pow_left (hHAux10.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))) k, ?_⟩
  convert hz.pow k using 1
  rw [Nat.cast_pow, map_pow, mul_pow]

private theorem RationalPolynomialSize.sub' {P Q : ℚ[X]} {e H H' : ℕ} (hP : RationalPolynomialSize P e H) (hQ :
    RationalPolynomialSize Q e H') :
    RationalPolynomialSize (P - Q) e (2 * H * H') := by
  obtain ⟨m, hm, hHAux10, hz⟩ := hP
  obtain ⟨m', hm', hmPrimeBound2, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', by nlinarith, ?_⟩
  have h := (hz.mul_int_constant (m' : ℤ)).sub2 (hz'.mul_int_constant (m : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  convert h.mono (e' := e) (H' := 2 * H * H') le_rfl (by nlinarith) using 1
  simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
  ring

private theorem RationalPolynomialSize.finset_prod4 {s : Finset ℚ} {P : ℚ → ℚ[X]} {D K : ℕ} (h : ∀ i ∈ s,
    RationalPolynomialSize (P i) D K) :
    RationalPolynomialSize (∏ i ∈ s, P i) (s.card * D) (((D + 1) * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using rational_size_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self j s)).mul' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (le_of_eq (by ring)) (le_of_eq (by ring))

private theorem rearrange_split_gap_inequality {r e m ε δ h c₀ c₁ K T B : ℝ} (he : e + m = r + 1) (hδ : δ * (r + 1) = ε)
    (hDeltaNonneg : 0 < δ) (hε : 0 < ε) (hh : 0 ≤ h) (hc₀ : 0 ≤ c₀)
    (hMainBound : r * h - c₀ ≤ (1 + δ) * (T + e * h + c₁ + K + B)) :
    (m - 1 - ε) * h ≤ T + B + c₀ + c₁ + K := by
  have auxiliaryBlockCompatibility : (1 + δ) * ((m - 1 - ε) * h) + (δ + δ * ε) * h = r * h - (1 + δ) * (e * h) := by
    have heBound2 : e = r + 1 - m := by linarith
    subst heBound2
    rw [← hδ]
    ring
  have hpos : 0 ≤ (δ + δ * ε) * h := by positivity
  have key : (1 + δ) * ((m - 1 - ε) * h) ≤ (1 + δ) * (T + B + c₀ + c₁ + K) := by
    nlinarith [mul_nonneg hDeltaNonneg.le hc₀]
  exact le_of_mul_le_mul_left key (by linarith)

theorem split_gap_principle_of_abc_height {c : ℚ} {l : Finset ℚ} {e H : ℕ} (hc : c ≠ 0) (hle : l.card ≤ e)
    (hs : ∀ i ∈ l, RationalPolynomialSize (X - Polynomial.C i) 1 H)
    (hcs : RationalPolynomialSize (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) e H) (n : ℕ)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : AbcHeightAt F (1 / ((splitAbcPrecisionIndex e H n : ℝ) + 1)) B) :
    PolynomialHeightBound2 F (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) (1 / ((n : ℝ) + 1)) (B + splitGapErrorBound e H n) := by
  set f := Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) with hfDef
  have hdeg : f.natDegree = l.card := by
    rw [hfDef, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hsEq2
  have hε : 0 < ε := by positivity
  have hDeltaNonneg : (0 : ℝ) ≤ 1 / ((splitAbcPrecisionIndex e H n : ℝ) + 1) := by positivity
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Dg := splitAuxDegreeBound e H with hKey
  set S := linearFactorExponentBound e H with hS
  set levelSet2 := ((S + 1) * (2 * H) ^ S) ^ e with hKA
  set CoordStepRel := rationalHeightErrorBound Dg (splitAuxCoefficientBound e H) with hCAux2
  set Q := polynomialQuotientSizeBound e H with hQ
  have hK2 : splitAuxCoefficientBound e H = 2 * levelSet2 * levelSet2 := by rw [hKA, hS]; unfold splitAuxCoefficientBound; ring
  have hsC : (splitGapErrorBound e H n : ℝ) = ((e : ℝ) + 2) * CoordStepRel + (splitAuxCoefficientBound e H :
      ℝ) * ((H : ℝ) * Q) ^ e + 1 := by
    unfold splitGapErrorBound
    push_cast
    ring
  have hCSign : (0 : ℝ) ≤ CoordStepRel := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l.card 2 with hn2 | hn2
  · intro x _
    have hB' := abc_constant_lower_bound F _ B hDeltaNonneg hB
    have hm : (l.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn2
    have h1 : ((l.card : ℝ) - 1 - ε) * ht x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (ht_nonneg x)
    have h2 : (0 : ℝ) ≤ ((e : ℝ) + 2) * CoordStepRel + (splitAuxCoefficientBound e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
    rw [hdeg, hsC]
    linarith [trunc_count_nonneg f x]
  · have hOneLeH : 1 ≤ H := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
      obtain ⟨m, hm, hHAux10, -⟩ := hs i hi
      omega
    have he1 : 1 ≤ e := by omega
    have hfNeZero2 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg; omega
    obtain ⟨a, d, hdisj, hDegR, hNonzero, hWeightEq11, hExp⟩ := exists_bounded_equal_degree_products hn2 hle hs
    have hOneLe37 : 1 ≤ levelSet2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hfac : ∀ k : ℚ → ℕ, (∀ i ∈ l, k i ≤ S) →
        RationalPolynomialSize (∏ i ∈ l, (X - Polynomial.C i) ^ k i) Dg levelSet2 := by
      intro k hk
      have hProdBound := RationalPolynomialSize.finset_prod4 (s := l) (D := S) (K := (2 * H) ^ S) fun i hi =>
        ((hs i hi).pow' (k i)).mono (by rw [one_mul]; exact hk i hi)
          (by rw [show (1 + 1) * H = 2 * H by ring]; exact Nat.pow_le_pow_right (by omega) (hk i hi))
      refine hProdBound.mono ?_ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle)
      calc l.card * S ≤ e * S := Nat.mul_le_mul_right _ hle
        _ ≤ Dg := by rw [hKey]; unfold splitAuxDegreeBound; rw [← hS]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    set A := ∏ i ∈ l, (X - Polynomial.C i) ^ a i with hA
    set D := ∏ i ∈ l, (X - Polynomial.C i) ^ d i with hD
    set E := A - D with hE
    have hNonneg := hfac a fun i hi => by have := hExp i hi; omega
    have hD0 := hfac d fun i hi => by have := hExp i hi; omega
    have hSpecialized : RationalPolynomialSize E Dg (splitAuxCoefficientBound e H) := by rw [hK2]; exact hNonneg.sub' hD0
    have hKUpper : levelSet2 ≤ splitAuxCoefficientBound e H := by rw [hK2]; nlinarith
    have hAs := hNonneg.mono le_rfl hKUpper
    have hDs := hD0.mono le_rfl hKUpper
    have hAux10 : RationalPolynomialSize (1 : ℚ[X]) Dg (splitAuxCoefficientBound e H) := rational_size_one.mono (Nat.zero_le _) (by omega)
    have hRBound3 : A.natDegree ≤ Dg := by
      obtain ⟨m, hm, -, hz⟩ := hNonneg
      have := hz.1
      rwa [natDegree_C_mul (Nat.cast_ne_zero.mpr hm.ne')] at this
    have hcop : IsCoprime A D := by
      refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rcases hdisj i hi with h0 | h0
        · rw [h0, pow_zero]
          exact isCoprime_one_left
        · rw [h0, pow_zero]
          exact isCoprime_one_right
      · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    have hNonemptyAux : E ≠ 0 := sub_ne_zero.mpr hNonzero
    obtain ⟨NE, hNENeZero, hNEBound, hNoCurve⟩ := hSpecialized.exists_common_eval_denominator
    let g : ℚ → ℚ[X] := fun i => Polynomial.C c * ∏ j ∈ l.erase i, (X - Polynomial.C j)
    have hfg : ∀ i ∈ l, f = (X - Polynomial.C i) * g i := by
      intro i hi
      have := Finset.mul_prod_erase l (fun j => X - Polynomial.C j) hi
      rw [hfDef, ← this]
      ring
    have hgs : ∀ i ∈ l, RationalPolynomialSize (g i) e Q := fun i hi =>
      rational_polynomial_size_quotient hfNeZero2 ((hs i hi).mono he1 le_rfl) hcs (hfg i hi).symm
    choose! denFactor hFirstPos hFirstLeH hNX using fun i (hi : i ∈ l) => (hs i hi).exists_common_eval_denominator
    choose! DominatesLocalSections hSecondPos hSecondLeQ hNLe3 using fun i (hi : i ∈ l) => (hgs i hi).exists_common_eval_denominator
    set n₀ : ℕ := NE * ∏ i ∈ l, (denFactor i * DominatesLocalSections i) with hnZeroDef
    have hn₀ : n₀ ≠ 0 := mul_ne_zero hNENeZero.ne'
      (Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (hFirstPos i hi).ne' (hSecondPos i hi).ne')
    have hnZeroBound : n₀ ≤ splitAuxCoefficientBound e H * (H * Q) ^ e := by
      have hFactorLower : 1 ≤ H * Q := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
        exact (Nat.mul_le_mul (hFirstPos i hi) (hSecondPos i hi)).trans (Nat.mul_le_mul (hFirstLeH i hi) (hSecondLeQ i hi))
      refine Nat.mul_le_mul hNEBound ((Finset.prod_le_pow_card _ _ _ fun i hi =>
        Nat.mul_le_mul (hFirstLeH i hi) (hSecondLeQ i hi)).trans (Nat.pow_le_pow_right hFactorLower hle))
    have hHalfBound : (2 : ℝ) ≤ l.card := by exact_mod_cast hn2
    have hle' : (l.card : ℝ) ≤ e := by exact_mod_cast hle
    have heR : (E.natDegree : ℝ) + l.card = A.natDegree + 1 := by exact_mod_cast hWeightEq11
    have hR1 : (0 : ℝ) < A.natDegree + 1 := by positivity
    have hPowerAux2 : AbcHeightAt F (ε / (A.natDegree + 1)) B := by
      refine abc_height_at_mono_delta hDeltaNonneg ?_ hB
      rw [hsEq2, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hR : (A.natDegree : ℝ) ≤ Dg := by exact_mod_cast hRBound3
      have hD3 : (splitAbcPrecisionIndex e H n : ℝ) = ((n : ℝ) + 1) * ((Dg : ℝ) + 1) := by
        unfold splitAbcPrecisionIndex
        push_cast
        ring
      rw [hD3]
      nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hLogN2 : Real.log n₀ ≤ splitAuxCoefficientBound e H * (H * Q) ^ e := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n₀)
      have h2 : (n₀ : ℝ) ≤ ((splitAuxCoefficientBound e H * (H * Q) ^ e : ℕ) : ℝ) := by exact_mod_cast hnZeroBound
      push_cast at h2
      linarith
    have hCe : ((l.card : ℝ) - 1) * CoordStepRel ≤ e * CoordStepRel := mul_le_mul_of_nonneg_right (by linarith) hCSign
    have hFactorSum : (e : ℝ) * CoordStepRel + 2 * CoordStepRel = ((e : ℝ) + 2) * CoordStepRel := by ring
    intro x hfx
    rw [hdeg, hsC]
    have hh := ht_nonneg x
    have hT := trunc_count_nonneg f x
    have hHeightAux : 0 ≤ ε * ht x := mul_nonneg hε.le hh
    by_cases hExistsE : aeval x E = 0
    ·
      have hxH := height_root_le_rational_size_bound hNonemptyAux hSpecialized F x hExistsE
      have hB' := abc_constant_lower_bound F _ B (div_nonneg hε.le hR1.le) hPowerAux2
      have h1 : ((l.card : ℝ) - 1) * ht x ≤ ((l.card : ℝ) - 1) * CoordStepRel :=
        mul_le_mul_of_nonneg_left hxH (by linarith)
      have h3 : (0 : ℝ) ≤ (splitAuxCoefficientBound e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
      have hNotDvd3 : ((l.card : ℝ) - 1 - ε) * ht x = ((l.card : ℝ) - 1) * ht x - ε * ht x := by ring
      rw [hNotDvd3]
      linarith
    ·
      have hLin2 : ∀ i ∈ l, aeval x f = aeval x (X - Polynomial.C i) * aeval x (g i) := by
        intro i hi
        rw [← map_mul, ← hfg i hi]
      have hLinearEval : ∀ i ∈ l, aeval x (X - Polynomial.C i) ≠ 0 := fun i hi =>
        left_ne_zero_of_mul (hLin2 i hi ▸ hfx)
      have hAx : aeval x A ≠ 0 := by
        rw [hA, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hLinearEval i hi)
      have hCoeff2 : aeval x D ≠ 0 := by
        rw [hD, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hLinearEval i hi)
      set y := aeval x A / aeval x D with hy
      have hy0 : y ≠ 0 := div_ne_zero hAx hCoeff2
      have hy1 : y ≠ 1 := by
        intro h
        apply hExistsE
        rw [hE, map_sub, sub_eq_zero]
        exact (div_eq_one_iff_eq hCoeff2).mp h
      have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
          (v.valuation F y ≠ 1 ∨ v.valuation F (y - 1) ≠ 1) →
            (1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) ∨
              (v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal) := by
        intro v hWitness
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨⟨hx1, hf1⟩, hEBound, hn1⟩ := hcon
        have hdvd : ∀ k : ℕ, k ∣ n₀ → (k : 𝓞 F) ∉ v.asIdeal := by
          rintro k ⟨m, hm⟩ hk
          apply hn1
          rw [hm, Nat.cast_mul]
          exact Ideal.mul_mem_right _ _ hk
        have hBase4 : ∀ i ∈ l, v.valuation F (aeval x (X - Polynomial.C i)) = 1 := by
          intro i hi
          have hdi : denFactor i * DominatesLocalSections i ∣ n₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
          have hle := hNX i hi F x v (hdvd _ (dvd_of_mul_right_dvd hdi)) hx1
          have hPointwiseLe := hNLe3 i hi F x v (hdvd _ (dvd_of_mul_left_dvd hdi)) hx1
          refine le_antisymm hle (hf1.trans ?_)
          rw [hLin2 i hi, map_mul]
          exact mul_le_of_le_one_right' hPointwiseLe
        have hvAux7 : v.valuation F (aeval x A) = 1 := by
          rw [hA, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, hBase4 i hi, one_pow]
        have hValEq3 : v.valuation F (aeval x D) = 1 := by
          rw [hD, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, hBase4 i hi, one_pow]
        have hvBound : v.valuation F (aeval x E) = 1 :=
          le_antisymm (hNoCurve F x v (hdvd _ (dvd_mul_right _ _)) hx1) hEBound
        have hvy : v.valuation F y = 1 := by rw [hy, map_div₀, hvAux7, hValEq3, div_one]
        have hValuationRel : v.valuation F (y - 1) = 1 := by
          rw [hy, div_sub_one hCoeff2, ← map_sub, ← hE, map_div₀, hvBound, hValEq3, div_one]
        rcases hWitness with hWitness | hWitness
        · exact hWitness hvy
        · exact hWitness hValuationRel
      have hStep13 : {v : HeightOneSpectrum (𝓞 F) |
          1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1}.Finite :=
        (finite_valuation_gt_one x).union (finite_valuation_lt_one hfx)
      have hErrorBound5 : {v : HeightOneSpectrum (𝓞 F) |
          v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal}.Finite :=
        (finite_valuation_lt_one hExistsE).union (finite_primes_containing_nat hn₀)
      have pathRayCut := log_norm_sum_le_of_cover hStep13 hErrorBound5 hsub
      have hEstimate21 := log_norm_sum_le_of_cover (finite_valuation_lt_one hExistsE)
        (finite_primes_containing_nat hn₀) (fun v h => h)
      have hPrimePowLe := integer_support_log_bound F n₀ hn₀
      have hRadicalLe2 : logarithmicRadical2 y ≤ truncCount2 f x + logNumeratorSupport (aeval x E) + Real.log n₀ := by
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        have := div_le_div_of_nonneg_right (pathRayCut.trans (add_le_add le_rfl hEstimate21)) hd
        unfold logarithmicRadical2 truncCount2 logNumeratorSupport
        simp only [add_div] at this
        linarith
      have hXPowLeZ := finite_prime_contribution_le_height F (aeval x E) hExistsE
      have hApprox3 := rational_function_height_error isCoprime_one_right hSpecialized hAux10 F x
      rw [map_one, div_one, natDegree_one, Nat.max_zero] at hApprox3
      have hyh := rational_function_height_error hcop hAs hDs F x
      rw [← hDegR, max_self] at hyh
      have hPrelim4 := hPowerAux2 y hy0 hy1
      have hMainBound : (A.natDegree : ℝ) * ht x - CoordStepRel ≤ (1 + ε / (A.natDegree + 1)) *
          (truncCount2 f x + (E.natDegree : ℝ) * ht x + CoordStepRel + Real.log n₀ + B) := by
        have h1 := (abs_le.mp hyh).1
        have h2 := (abs_le.mp hApprox3).2
        calc (A.natDegree : ℝ) * ht x - CoordStepRel ≤ ht y := by linarith
          _ ≤ (1 + ε / (A.natDegree + 1)) * (logarithmicRadical2 y + B)   := hPrelim4
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)    (by positivity)
      have := rearrange_split_gap_inequality heR (div_mul_cancel₀ ε hR1.ne') (by positivity) hε hh hCSign hMainBound
      have heC : (0 : ℝ) ≤ (e : ℝ) * CoordStepRel := by positivity
      linarith

end ArithmeticResults
