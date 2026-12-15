/- Reading edition
Encodes bounded monomial exponents as base digits, proves coefficient recovery under
univariate substitution and obtains bounded integral representatives of rational
polynomial factors.
-/

module
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.NormalizationToSpecialisation
open MvPolynomial ArithmeticCore.V.Vojta

theorem sum_digits_mul_pow_lt_pow2 {B : ℕ} : ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < B) → ∑ j, f j * B ^ (j : ℕ) < B ^ s
  | 0, f, _ => by simp
  | s + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := sum_digits_mul_pow_lt_pow2 (fun j : Fin s => f j.succ) fun j => hf j.succ
    have htail : ∑ j : Fin s, f j.succ * B ^ ((j.succ : Fin (s + 1)) : ℕ) =
        B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail, Fin.val_zero, pow_zero, mul_one]
    calc f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) < B + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
          Nat.add_lt_add_right (hf 0) _
      _ = B * (∑ j : Fin s, f j.succ * B ^ (j : ℕ) + 1) := by ring
      _ ≤ B * B ^ s := Nat.mul_le_mul_left _ ih
      _ = B ^ (s + 1) := by ring

theorem base_digit_sum_injective2 {B : ℕ} (hB : 0 < B) : ∀ {s : ℕ} (f f' : Fin s → ℕ), (∀ j, f j < B) → (∀ j, f' j < B) →
    ∑ j, f j * B ^ (j : ℕ) = ∑ j, f' j * B ^ (j : ℕ) → f = f'
  | 0, f, f', _, _, _ => funext fun j => j.elim0
  | s + 1, f, f', hf, hf', h => by
    have htail : ∀ f : Fin (s + 1) → ℕ, ∑ j, f j * B ^ (j : ℕ) = f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
      fun f => by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail f, htail f'] at h
    have h0 : f 0 = f' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hf' 0)] using this
    rw [h0] at h
    have hRest := base_digit_sum_injective2 hB (fun j : Fin s => f j.succ) (fun j : Fin s => f' j.succ) (fun j => hf j.succ)
      (fun j => hf' j.succ) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext j
    exact Fin.cases h0 (fun j => congrFun hRest j) j

variable {σ : Type} [Fintype σ]

def encodedExponent (B : ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i, m i * B ^ (Fintype.equivFin σ i : ℕ)

def kroneckerSubstitution2 (A : Type) [CommRing A] (B : ℕ) : MvPolynomial σ A →ₐ[A] Polynomial A :=
  aeval fun i => Polynomial.X ^ B ^ (Fintype.equivFin σ i : ℕ)

theorem kroneckerSubstitution_monomial {A : Type} [CommRing A] (B : ℕ) (m : σ →₀ ℕ) (a : A) :
    kroneckerSubstitution2 A B (monomial m a) = Polynomial.C a * Polynomial.X ^ encodedExponent B m := by
  rw [kroneckerSubstitution2, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, encodedExponent]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem encodedExponent_eq_fin_sum (B : ℕ) (m : σ →₀ ℕ) :
    encodedExponent B m = ∑ j, m ((Fintype.equivFin σ).symm j) * B ^ (j : ℕ) :=
  Fintype.sum_equiv (Fintype.equivFin σ) _ _ fun i => by simp

theorem encodedExponent_injective_of_lt {B : ℕ} (hB : 0 < B) {m m' : σ →₀ ℕ} (hm : ∀ i, m i < B) (hm' : ∀ i, m' i < B)
    (h : encodedExponent B m = encodedExponent B m') : m = m' := by
  rw [encodedExponent_eq_fin_sum, encodedExponent_eq_fin_sum] at h
  have := base_digit_sum_injective2 hB _ _ (fun j => hm _) (fun j => hm' _) h
  ext i
  simpa using congrFun this (Fintype.equivFin σ i)

theorem encodedExponent_lt_pow {B : ℕ} {m : σ →₀ ℕ} (hm : ∀ i, m i < B) : encodedExponent B m < B ^ Fintype.card σ := by
  rw [encodedExponent_eq_fin_sum]
  exact sum_digits_mul_pow_lt_pow2 _ fun j => hm _

theorem coeff_kroneckerSubstitution {A : Type} [CommRing A] {B : ℕ} (hB : 0 < B) (p : MvPolynomial σ A)
    (hp : ∀ m ∈ p.support, ∀ i, m i < B) {m0 : σ →₀ ℕ} (hm0 : ∀ i, m0 i < B) :
    (kroneckerSubstitution2 A B p).coeff (encodedExponent B m0) = p.coeff m0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [kroneckerSubstitution_monomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m0]
  · simp
  · intro m hm hNonzero
    exact if_neg fun h => hNonzero (encodedExponent_injective_of_lt hB hm0 (hp m hm) h).symm
  · intro h
    simp [notMem_support_iff.mp h]

theorem coeff_kroneckerSubstitution_eq_zero {A : Type} [CommRing A] (B : ℕ) (p : MvPolynomial σ A) {n : ℕ}
    (hn : ∀ m ∈ p.support, encodedExponent B m ≠ n) : (kroneckerSubstitution2 A B p).coeff n = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [kroneckerSubstitution_monomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun m hm => if_neg fun h => hn m hm h.symm

theorem kroneckerSubstitution_map_intCast {A : Type} [CommRing A] (B : ℕ) (R : MvPolynomial σ ℤ) :
    kroneckerSubstitution2 A B (R.map (Int.castRingHom A)) = (kroneckerSubstitution2 ℤ B R).map (Int.castRingHom A) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [kroneckerSubstitution2]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, Polynomial.map_mul]
    simp [kroneckerSubstitution2]

theorem exists_bounded_integral_factor {b : ℕ} {R : MvPolynomial σ ℤ} (hR : Bounded2 b R)
    (hRBound : R ≠ 0) {P : MvPolynomial σ ℚ} (hP : P ∣ R.map (Int.castRingHom ℚ)) :
    ∃ (P' : MvPolynomial σ ℤ) (c : ℚ), c ≠ 0 ∧ P'.map (Int.castRingHom ℚ) = C c * P ∧
      Bounded2 ((b + 2) ^ (Fintype.card σ + 2)) P' := by
  classical
  set s := Fintype.card σ with hs
  set B := b + 1 with hBDef
  have hB : 0 < B := Nat.succ_pos b
  have hRNonneg2 : R.map (Int.castRingHom ℚ) ≠ 0 := fun h =>
    hRBound (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using h))
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact hRNonneg2 hQ
  have hQNeZero : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hRNonneg2 hQ
  have hPdeg : P.totalDegree ≤ b := by
    have h1 := totalDegree_mul_of_isDomain hP0 hQNeZero
    rw [← hQ] at h1
    have h2 : (R.map (Int.castRingHom ℚ)).totalDegree ≤ b := (Finset.sup_mono (support_map_subset _ _)).trans hR.1
    omega
  have hPExponents : ∀ m ∈ P.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hPdeg))
  have hRExponents : ∀ m ∈ R.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree R i).trans hR.1))
  set encodedP := kroneckerSubstitution2 ℚ B P with hKappaBound6
  set encodedR := kroneckerSubstitution2 ℤ B R with hFinrankPos5
  have hEncodedDvd : encodedP ∣ encodedR.map (Int.castRingHom ℚ) := by
    rw [hFinrankPos5, ← kroneckerSubstitution_map_intCast, hQ, map_mul]
    exact dvd_mul_right _ _
  have hNonzero : ∀ {A : Type} [CommRing A] (p : MvPolynomial σ A), p ≠ 0 → (∀ m ∈ p.support, ∀ i, m i < B) →
      kroneckerSubstitution2 A B p ≠ 0 := fun p hp hExponentBound10 h => by
    obtain ⟨m, hm⟩ : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
    have hc := coeff_kroneckerSubstitution hB p hExponentBound10 (hExponentBound10 m hm)
    rw [h, Polynomial.coeff_zero] at hc
    exact mem_support_iff.mp hm hc.symm
  have hEncodedPNe : encodedP ≠ 0 := hNonzero P hP0 hPExponents
  have hEncodedRNe : encodedR ≠ 0 := hNonzero R hRBound hRExponents
  obtain ⟨β, hLeM2, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) encodedP
  set q0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) encodedP with hQ0Def
  have hBeta : (β : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hLeM2
  have hqZero2 : q0 ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hβ
    exact hEncodedPNe ((smul_eq_zero.mp hβ.symm).resolve_left hBeta)
  set q := q0.primPart with hqDef2
  have hqPrimitive : q.IsPrimitive := Polynomial.isPrimitive_primPart q0
  have hcont : q0.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hqZero2
  have hqFactor : q0 = Polynomial.C q0.content * q := Polynomial.eq_C_content_mul_primPart q0
  set lam : ℚ := (β : ℚ) / (q0.content : ℚ) with hLamDef
  have hCont6 : (q0.content : ℚ) ≠ 0 := by exact_mod_cast hcont
  have hLamBound : lam ≠ 0 := div_ne_zero (by exact_mod_cast hBeta) hCont6
  have hqCoeff2 : ∀ k, (q.coeff k : ℚ) = lam * encodedP.coeff k := fun k => by
    have h2 := congrArg (fun p => Polynomial.coeff p k) hβ
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at h2
    rw [hqFactor, Polynomial.coeff_C_mul, algebraMap_int_eq, eq_intCast, Int.cast_mul, zsmul_eq_mul] at h2
    rw [hLamDef, div_mul_eq_mul_div, eq_div_iff hCont6]
    linear_combination h2
  have hMapEq36 : q.map (Int.castRingHom ℚ) = Polynomial.C lam * encodedP := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast, hqCoeff2]
  have hDvd14 : q.map (Int.castRingHom ℚ) ∣ encodedR.map (Int.castRingHom ℚ) := by
    rw [hMapEq36]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hLamBound)).mul_left_dvd.mpr hEncodedDvd
  obtain ⟨S, hS⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q encodedR hqPrimitive).mpr hDvd14
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact hEncodedRNe hS
  set D := q.natDegree with hD
  have hDLt : D < B ^ s := by
    have h1 : D ≤ encodedR.natDegree := Polynomial.natDegree_le_of_dvd ⟨S, hS⟩ hEncodedRNe
    have h2 : encodedR.natDegree < B ^ s := by
      by_contra! hControl4
      apply Polynomial.leadingCoeff_ne_zero.mpr hEncodedRNe
      refine coeff_kroneckerSubstitution_eq_zero B R fun m hm heq => ?_
      have := encodedExponent_lt_pow (hRExponents m hm)
      rw [← hs] at this
      omega
    omega
  set fiberTranslationCentralizer : Polynomial ℂ := encodedR.map (Int.castRingHom ℂ) with hCBound2
  have hSupportImage : fiberTranslationCentralizer.support ⊆ R.support.image (encodedExponent B) := fun n hn => by
    by_contra hni
    apply Polynomial.mem_support_iff.mp hn
    rw [hCBound2, Polynomial.coeff_map, coeff_kroneckerSubstitution_eq_zero B R fun m hm heq => hni (Finset.mem_image.mpr ⟨m, hm, heq⟩),
      map_zero]
  have hCoeffSumBound : (∑ m ∈ R.support, |(R.coeff m : ℝ)|) ≤ 2 ^ b := by
    have := hR.2
    have hcast : ((∑ m ∈ R.support, (R.coeff m).natAbs : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast this
    simpa [Nat.cast_sum, Nat.cast_natAbs] using hcast
  have hM : fiberTranslationCentralizer.mahlerMeasure ≤ 2 ^ b := by
    refine (Polynomial.mahlerMeasure_le_sum_norm_coeff fiberTranslationCentralizer).trans ?_
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hSupportImage fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_image fun m hm m' hm' h => encodedExponent_injective_of_lt hB (hRExponents m hm) (hRExponents m' hm') h]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) hCoeffSumBound
    rw [hCBound2, Polynomial.coeff_map, hFinrankPos5, coeff_kroneckerSubstitution hB R hRExponents (hRExponents m hm),
        eq_intCast, Complex.norm_intCast]
  have hSumLe25 : (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ 2 ^ D * 2 ^ b := by
    calc (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ ∑ k ∈ Finset.range (D + 1), (D.choose k : ℝ) * 2 ^ b :=
          Finset.sum_le_sum fun k _ => by
            have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
              (q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) (Polynomial.one_le_mahlerMeasure_of_ne_zero hS0)
            rw [← Polynomial.map_mul, ← hS, ← hCBound2,
              Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Polynomial.coeff_map, eq_intCast,
              Complex.norm_intCast] at h
            exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = 2 ^ D * 2 ^ b := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose D
  obtain ⟨P', hPPrimeDef⟩ : ∃ P' : MvPolynomial σ ℤ, P' = ∑ m ∈ P.support, monomial m (q.coeff (encodedExponent B m)) :=
    ⟨_, rfl⟩
  have hPPrimeCoeff : ∀ m, P'.coeff m = if m ∈ P.support then q.coeff (encodedExponent B m) else 0 := fun m => by
    simp only [hPPrimeDef, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have hPPrimeSupport : P'.support ⊆ P.support := fun m hm => by
    by_contra h
    exact mem_support_iff.mp hm (by rw [hPPrimeCoeff, if_neg h])
  refine ⟨P', lam, hLamBound, ?_, ⟨?_, ?_⟩⟩
  · ext m
    rw [coeff_map, hPPrimeCoeff, coeff_C_mul]
    split_ifs with hm
    · rw [eq_intCast, hqCoeff2, hKappaBound6, coeff_kroneckerSubstitution hB P hPExponents (hPExponents m hm)]
    · rw [map_zero, notMem_support_iff.mp hm, mul_zero]
  · refine (Finset.sup_mono hPPrimeSupport).trans (hPdeg.trans ?_)
    exact (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
  ·
    have hinj : Set.InjOn (encodedExponent B) P'.support := fun m hm m' hm' h =>
      encodedExponent_injective_of_lt hB (hPExponents m (hPPrimeSupport hm)) (hPExponents m' (hPPrimeSupport hm')) h
    have hCompat : P'.support.image (encodedExponent B) ⊆ Finset.range (D + 1) := fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hc : q.coeff (encodedExponent B m) ≠ 0 := by
        have := mem_support_iff.mp hm
        rwa [hPPrimeCoeff, if_pos (hPPrimeSupport hm)] at this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc))
    have hEstimate20 : ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs := by
      calc ∑ m ∈ P'.support, (P'.coeff m).natAbs = ∑ m ∈ P'.support, (q.coeff (encodedExponent B m)).natAbs :=
            Finset.sum_congr rfl fun m hm => by rw [hPPrimeCoeff, if_pos (hPPrimeSupport hm)]
        _ = ∑ k ∈ P'.support.image (encodedExponent B), (q.coeff k).natAbs := (Finset.sum_image (f := fun k =>
            (q.coeff k).natAbs) (s := P'.support) (g := encodedExponent B) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hCompat fun _ _ _ => Nat.zero_le _
    have hTotalBound9 : ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs ≤ 2 ^ D * 2 ^ b := by
      have h1 : ((∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs : ℕ) : ℝ) ≤ ((2 ^ D * 2 ^ b : ℕ) : ℝ) := by
        push_cast
        simpa [Nat.cast_natAbs] using hSumLe25
      exact Nat.cast_le.mp h1
    have hExp : D + b ≤ (b + 2) ^ (s + 2) := by
      have h3 : B ^ s ≤ (b + 2) ^ s := Nat.pow_le_pow_left (by omega) s
      have h4 : 1 ≤ (b + 2) ^ s := Nat.one_le_pow _ _ (by omega)
      have h5 : (b + 2) ^ (s + 2) = (b + 2) ^ s * (b + 2) ^ 2 := by ring
      rw [h5]
      have h6 : D + b ≤ (b + 2) ^ s + b := by omega
      refine h6.trans ?_
      have h7 : b ≤ (b + 2) ^ s * b := Nat.le_mul_of_pos_left b h4
      nlinarith [h7, h4]
    calc ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ 2 ^ D * 2 ^ b := hEstimate20.trans hTotalBound9
      _ = 2 ^ (D + b) := (pow_add 2 D b).symm
      _ ≤ 2 ^ ((b + 2) ^ (s + 2)) := Nat.pow_le_pow_right (by norm_num) hExp

end ArithmeticResults.LogCotangent2.NormalizationToSpecialisation
