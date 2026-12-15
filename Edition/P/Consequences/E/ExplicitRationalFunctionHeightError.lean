/- Reading edition
Uses homogenization and Bézout bounds to control the difference between the height of a
rational function value and its degree times the input height.
-/

module
public import P.Consequences.E.EffectivePolynomialBezoutBounds
public import P.Consequences.E.ExplicitPolynomialFamilyHeightBound

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def rationalHeightErrorBound (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (polynomialCountBound e (H * H) * 2) ^ 4 + 1

theorem rational_height_error_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    rationalHeightErrorBound e H ≤ rationalHeightErrorBound e' H' := by
  have hb := bezout_constant_mono he (Nat.mul_le_mul hH hH)
  unfold rationalHeightErrorBound
  gcongr

theorem primrec_rational_height_error_bound : Primrec₂ rationalHeightErrorBound := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hIterAux3 : Primrec fun p : ℕ × ℕ => p.2 * p.2 := Primrec.nat_mul.comp Primrec.snd Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => polynomialCountBound p.1 (p.2 * p.2) :=
    primrec_bezout_constant.comp Primrec.fst hIterAux3
  have ha : Primrec fun p : ℕ × ℕ => (2 * (p.1 + 1)) ^ 2 * (p.2 * p.2) :=
    Primrec.nat_mul.comp (hPowPrimrec.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) (Primrec.const 2)) hIterAux3
  have hc : Primrec fun p : ℕ × ℕ => (4 * (p.1 + 1)) ^ 2 * (polynomialCountBound p.1 (p.2 * p.2) * 2) ^ 4 :=
    Primrec.nat_mul.comp (hPowPrimrec.comp (Primrec.nat_mul.comp (Primrec.const 4) hE) (Primrec.const 2))
      (hPowPrimrec.comp (Primrec.nat_mul.comp hb (Primrec.const 2)) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp ha hc) (Primrec.const 1)

private def homogenize3 (n : ℕ) (f : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

private lemma homogenization_isHomogeneous (n : ℕ) (f : ℚ[X]) : (homogenize3 n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  convert h using 1
  omega

private lemma eval_homogenization_at_one {F : Type} [Field F] [CharZero F] {n : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ n)
    (x : F) : MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (homogenize3 n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), homogenize3]
  simp [Algebra.smul_def]

private lemma homogenization_eq_sum_monomials (n : ℕ) (f : ℚ[X]) :
    homogenize3 n f = ∑ i ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i)) (f.coeff i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]

private lemma homogenization_support_card_le2 (n : ℕ) (f : ℚ[X]) : (homogenize3 n f).support.card ≤ n + 1 := by
  classical
  have hsub : (homogenize3 n f).support ⊆ (Finset.range (n + 1)).image
      fun i => Finsupp.single 0 i + Finsupp.single 1 (n - i) := by
    rw [homogenization_eq_sum_monomials]
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsi)
    exact Finset.mem_image.mpr ⟨i, hi, this.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma homogenization_scaled_coeff_bound {f : ℚ[X]} {D Hc : ℕ}
    (h : ∀ i, ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * f.coeff i) (n : ℕ) (s : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * (homogenize3 n f).coeff s := by
  rw [homogenization_eq_sum_monomials, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : ∃ i ∈ Finset.range (n + 1), Finsupp.single 0 i + Finsupp.single 1 (n - i) = s
  · obtain ⟨i, hi, his⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hjs => hji (by
      simpa using congrArg (fun t : Fin 2 →₀ ℕ => t 0) (hjs.trans his.symm))) (absurd hi), ite_eq_left his]
    exact h i
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun his => hs ⟨i, hi, his⟩]
    exact ⟨0, by simp, by simp⟩

private lemma exists_bounded_int_scaled_coeff {c : ℚ[X]} {m k D B K Hc : ℕ}
    (hc : ∀ i, ∃ z : ℤ, |z| ≤ (B : ℤ) ∧ (z : ℚ) = (Polynomial.C (m : ℚ) * c).coeff i) (hk : k ≤ K)
    (hPreliminary : K * B ≤ Hc) (hD : D = k * m) (i : ℕ) :
    ∃ z : ℤ, |z| ≤ (Hc : ℤ) ∧ (z : ℚ) = D * c.coeff i := by
  obtain ⟨z, hz, hInput5⟩ := hc i
  refine ⟨k * z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (k : ℤ) * |z| ≤ K * B := mul_le_mul (by exact_mod_cast hk) hz (abs_nonneg _) (by positivity)
      _ ≤ Hc := by exact_mod_cast hPreliminary
  · push_cast
    rw [hInput5, coeff_C_mul, hD]
    push_cast
    ring

private lemma integral_size_X_pow {n k : ℕ} (hn : n ≤ k) : IntegralPolynomialSize ((X : ℚ[X]) ^ n) k 1 := by
  refine ⟨by simpa using hn, fun i => ⟨if i = n then 1 else 0, by split_ifs <;> simp, ?_⟩⟩
  rw [coeff_X_pow]
  split_ifs <;> simp

private lemma eval_homogenized_pair_at_one {F : Type} [Field F] [CharZero F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (x : F) :
    (fun j => MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (![homogenize3 N p, homogenize3 N q] j))) =
      ![aeval x p, aeval x q] := by
  funext j
  fin_cases j <;> simp [eval_homogenization_at_one hp, eval_homogenization_at_one hq]

private lemma abs_normalized_sub_le_max {H h d K L N : ℝ} (hd : 0 < d) (hInd2 : H ≤ K * d + N * h)
    (hlo : N * h - L * d ≤ H) : |H / d - N * (h / d)| ≤ max K L := by
  have e : H / d - N * (h / d) = (H - N * h) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have hK := mul_le_mul_of_nonneg_right (le_max_left K L) hd.le
  have hL := mul_le_mul_of_nonneg_right (le_max_right K L) hd.le
  constructor <;> linarith

private lemma log_height_aeval_pair_le {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F)
      (![homogenize3 N p, homogenize3 N q] j))) 1) ≤ K * finrank ℚ F) (x : F) :
    Height.logHeight ![aeval x p, aeval x q] ≤ K * finrank ℚ F + N * Height.logHeight ![x, 1] := by
  have hom : ∀ j, (MvPolynomial.map (algebraMap ℚ F) (![homogenize3 N p, homogenize3 N q] j)).IsHomogeneous N := by
    intro j
    fin_cases j <;> exact (homogenization_isHomogeneous N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have hWitness := eval_homogenized_pair_at_one hp hq x
  rw [hWitness] at h
  linarith

private lemma le_log_height_aeval_pair {F : Type} [Field F] [NumberField F] {p q : ℚ[X]} {N M : ℕ}
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) {A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hA : ∀ a, (A a).IsHomogeneous M) {K : ℝ}
    (hK : log (max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1) ≤
      K * finrank ℚ F) {x : F}
    (hrel : ∀ k, ∑ j, MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (A (k, j))) *
      ![aeval x p, aeval x q] j = (![x, 1] k) ^ (M + N)) :
    N * Height.logHeight ![x, 1] - (log 2 + K) * finrank ℚ F ≤
      Height.logHeight ![aeval x p, aeval x q] := by
  have hom : ∀ a, (MvPolynomial.map (algebraMap ℚ F) (A a)).IsHomogeneous M := fun a => (hA a).map _
  have hWitness := eval_homogenized_pair_at_one hp hq x
  have hv' := congrFun hWitness
  have h := Height.logHeight_eval_ge hom
    (fun j => MvPolynomial.map (algebraMap ℚ F) (![homogenize3 N p, homogenize3 N q] j)) (x := ![x, 1]) (N := N)
    (fun k => by simpa only [hv'] using hrel k)
  rw [hWitness] at h
  have hB : 0 < max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow] at h
  rw [NumberField.totalWeight_eq_finrank] at h
  linarith

private lemma triple_product_le_cube {a b c B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) : a * b * c ≤ B ^ 3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (le_of_eq (by ring))

private lemma height_error_of_integral_pair {P Q : ℚ[X]} {e H₀ : ℕ} (hpq : IsCoprime P Q) (hP : IntegralPolynomialSize P e H₀)
    (hQ : IntegralPolynomialSize Q e H₀) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x P / aeval x Q) - ((max P.natDegree Q.natDegree : ℕ) : ℝ) * ht x| ≤
      (((2 * (e + 1)) ^ 2 * H₀ + (4 * (e + 1)) ^ 2 * (polynomialCountBound e H₀ * 2) ^ 4 + 1 : ℕ) : ℝ) := by
  set N := max P.natDegree Q.natDegree with hNSpec
  have hp : P.natDegree ≤ N := le_max_left _ _
  have hq : Q.natDegree ≤ N := le_max_right _ _
  have hNe : N ≤ e := max_le hP.1 hQ.1
  obtain ⟨B, hB⟩ : ∃ B, polynomialCountBound e H₀ * 2 = B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (2 * (e + 1)) ^ 2 * H₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (4 * (e + 1)) ^ 2 * B ^ 4 = b := ⟨_, rfl⟩
  rw [hB, ha, hb]
  have hCoeffBound : ∀ j s, ∃ z : ℤ, |z| ≤ (H₀ : ℤ) ∧
      (z : ℚ) = ((1 : ℕ) : ℚ) * (![homogenize3 N P, homogenize3 N Q] j).coeff s := by
    intro j s
    fin_cases j
    · exact homogenization_scaled_coeff_bound (fun i => by simpa using hP.2 i) N s
    · exact homogenization_scaled_coeff_bound (fun i => by simpa using hQ.2 i) N s
  have hsupp : ∀ j, (![homogenize3 N P, homogenize3 N Q] j).support.card ≤ e + 1 := by
    intro j
    fin_cases j <;> exact (homogenization_support_card_le2 N _).trans (by simp; omega)
  have hK₁ := log_height_bound_of_support_coeffs ![homogenize3 N P, homogenize3 N Q] one_pos hCoeffBound hsupp F
  rw [Fintype.card_fin, ha] at hK₁
  obtain ⟨L, hLUpper, hL⟩ : ∃ L : ℝ, L ≤ b + 1 ∧
      (N : ℝ) * Height.logHeight ![x, 1] - L * finrank ℚ F ≤ Height.logHeight ![aeval x P, aeval x Q] := by
    rcases Nat.eq_zero_or_pos N with hNBound | hNPos
    · refine ⟨0, by positivity, ?_⟩
      rw [hNBound]
      simpa using Height.logHeight_nonneg _
    obtain ⟨c₀, e₀, hc₀, he₀, h₀, ⟨m₀, hm₀, hmZeroSpec, hs₀⟩, ⟨m₁, hm₁, hmOneSpec2, hs₁⟩⟩ :=
      exists_bounded_bezout_representation hpq hP hQ hNPos (integral_size_X_pow le_rfl)
    obtain ⟨c₁, e₁, hc₁, he₁, h₁, ⟨m₂, hm₂, hmTwoSpec2, hs₂⟩, ⟨m₃, hmThreeBound, hmThreeSpec, hs₃⟩⟩ :=
      exists_bounded_bezout_representation hpq hP hQ hNPos (f := X ^ 0) (integral_size_X_pow (Nat.zero_le _))
    have hBLe2 : polynomialCountBound e H₀ * (1 + 1) = B := hB
    rw [hBLe2] at hmZeroSpec hs₀ hmOneSpec2 hs₁ hmTwoSpec2 hs₂ hmThreeSpec hs₃
    have hPreliminary : B ^ 3 * B ≤ B ^ 4 := le_of_eq (by ring)
    let A : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun a => homogenize3 (N - 1) (![![c₀, e₀], ![c₁, e₁]] a.1 a.2)
    have hExistsBoundedInt : ∀ j s, ∃ z : ℤ, |z| ≤ ((B ^ 4 : ℕ) : ℤ) ∧
        (z : ℚ) = ((m₀ * m₁ * m₂ * m₃ : ℕ) : ℚ) * (A j).coeff s := by
      rintro ⟨i, j⟩ s
      fin_cases i <;> fin_cases j
      · exact homogenization_scaled_coeff_bound (exists_bounded_int_scaled_coeff hs₀.2
          (triple_product_le_cube hmOneSpec2 hmTwoSpec2 hmThreeSpec) hPreliminary (by ring)) _ s
      · exact homogenization_scaled_coeff_bound (exists_bounded_int_scaled_coeff hs₁.2
          (triple_product_le_cube hmZeroSpec hmTwoSpec2 hmThreeSpec) hPreliminary (by ring)) _ s
      · exact homogenization_scaled_coeff_bound (exists_bounded_int_scaled_coeff hs₂.2
          (triple_product_le_cube hmZeroSpec hmOneSpec2 hmThreeSpec) hPreliminary (by ring)) _ s
      · exact homogenization_scaled_coeff_bound (exists_bounded_int_scaled_coeff hs₃.2
          (triple_product_le_cube hmZeroSpec hmOneSpec2 hmTwoSpec2) hPreliminary (by ring)) _ s
    have hSupportBound10 : ∀ j, (A j).support.card ≤ e + 1 := fun j => (homogenization_support_card_le2 _ _).trans (by omega)
    have hK₂ := log_height_bound_of_support_coeffs A (by positivity) hExistsBoundedInt hSupportBound10 F
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by simp, hb] at hK₂
    refine ⟨log 2 + log ((b : ℝ) + 1), ?_,
      le_log_height_aeval_pair hp hq (M := N - 1) (A := A) (fun a => homogenization_isHomogeneous _ _) hK₂ ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) + 1 by positivity)
      have h2 := Real.log_two_lt_d9
      norm_num at h2
      linarith
    rw [Fin.forall_fin_two]
    constructor
    · have h := congrArg (aeval x) h₀
      simp only [map_add, map_mul, map_pow, aeval_X] at h
      rw [show N - 1 + N = 2 * N - 1 by omega]
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eval_homogenization_at_one hc₀, eval_homogenization_at_one he₀, h]
    · have h := congrArg (aeval x) h₁
      simp only [map_add, map_mul, pow_zero] at h
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eval_homogenization_at_one hc₁, eval_homogenization_at_one he₁, h]
      simp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight₁_eq_logHeight]
  refine (abs_normalized_sub_le_max hd (log_height_aeval_pair_le hp hq hK₁ x) hL).trans (max_le ?_ ?_)
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) + 1 by positivity)
    have h3 : (0 : ℝ) ≤ b := b.cast_nonneg
    push_cast
    linarith
  · have h3 : (0 : ℝ) ≤ a := a.cast_nonneg
    push_cast
    linarith

theorem rational_function_height_error {p q : ℚ[X]} {e H : ℕ} (hpq : IsCoprime p q) (hp : RationalPolynomialSize p e H)
    (hq : RationalPolynomialSize q e H) (F : Type) [Field F] [NumberField F] (x : F) :
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤
      rationalHeightErrorBound e H := by
  obtain ⟨mp, hmp, hmpSpec, hZAux⟩ := hp
  obtain ⟨hqMem3, hRatioBound5, hmqSpec, hDivMul⟩ := hq
  have hc0 : ((mp * hqMem3 : ℕ) : ℚ) ≠ 0 := by positivity
  have hpd : (C ((mp : ℕ) : ℚ) * p).natDegree = p.natDegree := natDegree_C_mul (by positivity)
  have hqBound : (C ((hqMem3 : ℕ) : ℚ) * q).natDegree = q.natDegree := natDegree_C_mul (by positivity)
  have hPCast : IntegralPolynomialSize (C ((mp * hqMem3 : ℕ) : ℚ) * p) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hpd ▸ hZAux.1), fun i => ?_⟩
    obtain ⟨z, hz, hInput5⟩ := exists_bounded_int_scaled_coeff (D := mp * hqMem3) hZAux.2 hmqSpec le_rfl (by ring) i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact hInput5⟩
  have hQMem2 : IntegralPolynomialSize (C ((mp * hqMem3 : ℕ) : ℚ) * q) e (H * H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hqBound ▸ hDivMul.1), fun i => ?_⟩
    obtain ⟨z, hz, hInput5⟩ := exists_bounded_int_scaled_coeff (D := mp * hqMem3) hDivMul.2 hmpSpec le_rfl rfl i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact hInput5⟩
  have hu : IsUnit (C ((mp * hqMem3 : ℕ) : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcF : algebraMap ℚ F ((mp * hqMem3 : ℕ) : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr hc0
  have h := height_error_of_integral_pair ((isCoprime_mul_unit_left hu p q).mpr hpq) hPCast hQMem2 F x
  simp only [map_mul, aeval_C] at h
  rw [mul_div_mul_left _ _ hcF, natDegree_C_mul hc0, natDegree_C_mul hc0] at h
  exact h

end ArithmeticResults
