/- Reading edition
Defines the sum of coefficient houses, proves its subadditivity and submultiplicativity,
and bounds coefficients after scaling and translating homogeneous binary forms.
-/

import P.Arithmetic.S.ShearScaleTransformAndHomogeneousDehomog
import P.Arithmetic.H.HeightFromNormAndFinitePlaces
import P.Arithmetic.N.NumberFieldHeightBasicInequalities
import P.Arithmetic.L.LogHouseClosureProperties

noncomputable section
namespace ArithmeticCore.D.TranscendenceBasisAlgSize
open NumberField Polynomial ArithmeticCore.D.WittFiltrationCriterion

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]
open Module

theorem height_nonneg4 (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem exists_denominator_and_house_bound (x : F) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 F, (y : F) = n * x) ∧ Real.log n ≤ finrank ℚ F * StatementData.ht x ∧
      Real.log (max 1 (house x)) ≤ finrank ℚ F * StatementData.ht x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hbNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hbNeZero
  have hxe : algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b = (a : F) / (b : F) := rfl
  rw [hxe]
  have hF := ArithmeticCore.F.height_norm_formula F a b hbNeZero
  set I : Ideal (𝓞 F) := Ideal.span {a, b} with hI3
  have hbI : b ∈ I := Ideal.subset_span (by simp)
  have haI : a ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hbI)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hbNeZero hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mem_bot] at hbI
    exact hbNeZero hbI
  have hLogEq : ArithmeticCore.F.logNorm2 b = Real.log (Ideal.absNorm I : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [ArithmeticCore.F.logNorm2, ← Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0)]
    congr 1
    rw [← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hLogNonneg : 0 ≤ Real.log (Ideal.absNorm B : ℝ) := Real.log_natCast_nonneg _
  have hbound : ∀ w : InfinitePlace F, Real.log (max 1 (w ((a : F) / b))) ≤
      finrank ℚ F * StatementData.ht ((a : F) / b) := by
    intro w
    have h1 : (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max 1 (v ((a : F) / b))) :=
      Finset.single_le_sum (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.log (max 1 (v ((a : F) / b))))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w ((a : F) / b))) ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / b))) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) (by exact_mod_cast w.mult_pos)
    linarith
  have hQuotBound := height_nonneg4 ((a : F) / b)
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 F) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) haI
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 F) F) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : F) * (b : F) = (Ideal.absNorm B : F) * (a : F) at e
    field_simp
    linear_combination e
  · have hB' : 0 ≤ finrank ℚ F * StatementData.ht ((a : F) / b) := mul_nonneg hd hQuotBound
    have hh : house ((a : F) / b) ≤ Real.exp (finrank ℚ F * StatementData.ht ((a : F) / b)) := by
      refine ArithmeticCore.F.LogHouse.house_le_of_embeddings_le _ (Real.exp_pos _).le fun φ => ?_
      have hw := hbound (InfinitePlace.mk φ)
      rw [InfinitePlace.apply] at hw
      have := (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 hw
      exact (le_max_right _ _).trans this
    have hm : max 1 (house ((a : F) / b)) ≤ Real.exp (finrank ℚ F * StatementData.ht ((a : F) / b)) :=
      max_le (Real.one_le_exp hB') hh
    exact (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).2 hm

theorem exists_common_denominator_log_le2 {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ∈ s, ∃ y : 𝓞 F, (y : F) = n * x i) ∧
      Real.log n ≤ ∑ i ∈ s, finrank ℚ F * StatementData.ht (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, hy, hl⟩ := ih
    obtain ⟨k, hk, ⟨z, hz⟩, hlk, -⟩ := exists_denominator_and_house_bound (x i)
    refine ⟨k * n, Nat.mul_pos hk hn, fun l hl' => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl' with rfl | hl'
      · refine ⟨z * n, ?_⟩
        rw [show ((z * n : 𝓞 F) : F) = (z : F) * (n : F) by norm_cast, hz]
        push_cast
        ring
      · obtain ⟨y, hy'⟩ := hy l hl'
        refine ⟨k * y, ?_⟩
        rw [show ((k * y : 𝓞 F) : F) = (k : F) * (y : F) by norm_cast, hy']
        push_cast
        ring
    · rw [Finset.sum_insert hi, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith

theorem ht_add_nat_cast_le (y : F) (n : ℕ) : StatementData.ht (y + n) ≤ StatementData.ht y + n * Real.log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (ArithmeticCore.F.hA8 F (y + n)).1
    push_cast
    rw [← add_assoc]
    linarith

theorem ht_sub_nat_cast_le (y : F) (n : ℕ) : StatementData.ht (y - n) ≤ StatementData.ht y + n * Real.log 2 := by
  have h1 := (ArithmeticCore.F.hA8 F (y - n)).2.2.2.2
  have h2 := ht_add_nat_cast_le (-y) n
  have h3 := (ArithmeticCore.F.hA8 F y).2.2.2.2
  rw [show -(y - n) = -y + n by ring] at h1
  linarith

theorem ht_le_log_house_denominator_add_log_two {c y : 𝓞 F} (hc : c ≠ 0) {t : F} (hy : (y : F) = c * t)
    (hPlaceLeTwo : ∀ w : InfinitePlace F, w t ≤ 2) : StatementData.ht t ≤ ArithmeticCore.HeightElimination.logHouse c + Real.log 2 := by
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have hF := ArithmeticCore.F.height_norm_formula F y c hc
  have hyc : (y : F) / c = t := by rw [hy]; field_simp
  rw [hyc] at hF
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) ≤ finrank ℚ F * Real.log 2 := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by norm_num) (hPlaceLeTwo w)))
            (Nat.cast_nonneg _)
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {y, c}) : ℝ) := Real.log_natCast_nonneg _
  have hN := (ArithmeticCore.F.LogHouse.logNorm_nonneg_and_le c hc).2
  have key : (finrank ℚ F : ℝ) * StatementData.ht t ≤ finrank ℚ F * (ArithmeticCore.HeightElimination.logHouse c + Real.log 2) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left key hd

end EffectiveMixedShimuraModelForm

section Integral
variable {F : Type} [Field F] [NumberField F]

def coeffHouseSum2 (p : BinaryPolynomial F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem house_zero2 : house (0 : F) = 0 := by
  unfold house
  simp

theorem coeff_house_sum_nonneg (p : BinaryPolynomial F) : 0 ≤ coeffHouseSum2 p := Finset.sum_nonneg fun _ _ => house_nonneg _

theorem coeff_house_sum_eq_of_support_subset (p : BinaryPolynomial F) {s : Finset (Fin 2 →₀ ℕ)} (hs : p.support ⊆ s) :
    coeffHouseSum2 p = ∑ e ∈ s, house (p.coeff e) := by
  unfold coeffHouseSum2
  refine Finset.sum_subset hs (fun e _ he => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at he
  rw [he, house_zero2]

theorem house_coeff_le_coeff_house_sum (p : BinaryPolynomial F) (e : Fin 2 →₀ ℕ) : house (p.coeff e) ≤ coeffHouseSum2 p := by
  by_cases he : e ∈ p.support
  · exact Finset.single_le_sum (f := fun e => house (p.coeff e)) (fun _ _ => house_nonneg _) he
  · rw [MvPolynomial.mem_support_iff, not_not] at he
    rw [he, house_zero2]
    exact coeff_house_sum_nonneg p

theorem coeff_house_sum_monomial (e : Fin 2 →₀ ℕ) (c : F) : coeffHouseSum2 (MvPolynomial.monomial e c) = house c := by
  rw [coeff_house_sum_eq_of_support_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem coeff_house_sum_add_le2 (p q : BinaryPolynomial F) : coeffHouseSum2 (p + q) ≤ coeffHouseSum2 p + coeffHouseSum2 q := by
  rw [coeff_house_sum_eq_of_support_subset (p + q) MvPolynomial.support_add,
    coeff_house_sum_eq_of_support_subset p Finset.subset_union_left, coeff_house_sum_eq_of_support_subset q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by rw [MvPolynomial.coeff_add]; exact house_add_le _ _

theorem coeff_house_sum_zero : coeffHouseSum2 (0 : BinaryPolynomial F) = 0 := by simp [coeffHouseSum2]

theorem coeff_house_sum_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → BinaryPolynomial F) :
    coeffHouseSum2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffHouseSum2 (f i) :=
  Finset.le_sum_of_subadditive coeffHouseSum2 coeff_house_sum_zero.le coeff_house_sum_add_le2 s f

theorem coeff_house_sum_mul_le2 (p q : BinaryPolynomial F) : coeffHouseSum2 (p * q) ≤ coeffHouseSum2 p * coeffHouseSum2 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [e]
  calc coeffHouseSum2 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, coeffHouseSum2 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        coeff_house_sum_finset_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house (p.coeff a) * house (q.coeff b) := by
        refine Finset.sum_le_sum fun a _ => (coeff_house_sum_finset_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [coeff_house_sum_monomial]
        exact house_mul_le _ _
    _ = coeffHouseSum2 p * coeffHouseSum2 q := by
        unfold coeffHouseSum2
        rw [Finset.sum_mul_sum]

theorem house_one2 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1

theorem coeff_house_sum_one_le : coeffHouseSum2 (1 : BinaryPolynomial F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, coeff_house_sum_monomial, house_one2]

theorem coeff_house_sum_pow_le2 (p : BinaryPolynomial F) (k : ℕ) : coeffHouseSum2 (p ^ k) ≤ coeffHouseSum2 p ^ k := by
  induction k with
  | zero => simpa using coeff_house_sum_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_house_sum_mul_le2 _ _).trans (mul_le_mul_of_nonneg_right ih (coeff_house_sum_nonneg _))

theorem coeff_house_sum_C_mul_X (c : F) (i : Fin 2) : coeffHouseSum2 (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, coeff_house_sum_monomial]

theorem coeff_house_sum_X (i : Fin 2) : coeffHouseSum2 (MvPolynomial.X i : BinaryPolynomial F) = 1 := by
  rw [show (MvPolynomial.X i : BinaryPolynomial F) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
    coeff_house_sum_monomial, house_one2]

theorem coeff_house_sum_linear_shift_le (j : ℕ) :
    coeffHouseSum2 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (coeff_house_sum_add_le2 _ _).trans ?_
  rw [coeff_house_sum_X, coeff_house_sum_C_mul_X, show -(j : F) = ((-(j : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
  simp

theorem scaled_shear_scale_eq_sum (p : BinaryPolynomial F) (m j : F) (c : ℕ) :
    MvPolynomial.C (m ^ c) * shearScale m j p = ∑ e ∈ p.support,
      MvPolynomial.C (p.coeff e * m ^ (e 0 + e 1 + c)) *
        ((MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, shear_scale_C, shear_X_zero2, shear_X_one, mul_pow, pow_add]
  ring

theorem scaled_shear_scale_mem_integral_map_range (p : BinaryPolynomial F) (m j c : ℕ)
    (hint : ∀ e ∈ p.support, ∃ y : 𝓞 F, (y : F) = p.coeff e * (m : F) ^ (e 0 + e 1 + c)) :
    MvPolynomial.C ((m : F) ^ c) * shearScale (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [scaled_shear_scale_eq_sum]
  refine Subring.sum_mem _ fun e he => Subring.mul_mem _ ?_ (Subring.mul_mem _ (Subring.pow_mem _ ?_ _)
    (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := hint e he
    exact ⟨MvPolynomial.C y, by rw [MvPolynomial.map_C, ← hy]⟩
  · refine ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, ?_⟩
    simp
  · exact ⟨MvPolynomial.X 1, by simp⟩

theorem coeff_house_sum_scaled_shift_le (p : BinaryPolynomial F) (m j c : ℕ) :
    coeffHouseSum2 (MvPolynomial.C ((m : F) ^ c) * shearScale (m : F) (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [scaled_shear_scale_eq_sum]
  refine (coeff_house_sum_finset_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (coeff_house_sum_mul_le2 _ _).trans ?_
  rw [MvPolynomial.C_apply, coeff_house_sum_monomial]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
  refine (coeff_house_sum_mul_le2 _ _).trans ?_
  have h1 := (coeff_house_sum_pow_le2 (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) (e 0)).trans
    (pow_le_pow_left₀ (coeff_house_sum_nonneg _) (coeff_house_sum_linear_shift_le j) _)
  have h2 : coeffHouseSum2 ((MvPolynomial.X 1 : BinaryPolynomial F) ^ e 1) ≤ 1 :=
    (coeff_house_sum_pow_le2 _ _).trans (by rw [coeff_house_sum_X, one_pow])
  calc coeffHouseSum2 ((MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ^ e 0) *
        coeffHouseSum2 ((MvPolynomial.X 1 : BinaryPolynomial F) ^ e 1) ≤ (1 + (j : ℝ)) ^ e 0 * 1 :=
        mul_le_mul h1 h2 (coeff_house_sum_nonneg _) (by positivity)
    _ = (1 + (j : ℝ)) ^ e 0 := mul_one _

theorem log_max_one_house_le_of_house_le_exp {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).2 (max_le (Real.one_le_exp hB) h)

theorem house_le_exp_of_log_max_le {x : F} {B : ℝ} (h : Real.log (max 1 (house x)) ≤ B) : house x ≤ Real.exp B :=
  (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 h)

omit [NumberField F] in
theorem support_card_le_of_homogeneous {P : BinaryPolynomial F} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  calc P.support.card ≤ (Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun e => e 0) ?_ ?_
        · intro e he
          have h := hP (MvPolynomial.mem_support_iff.1 he)
          rw [weight_one_fin_two] at h
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro e he e' hePrime h
          exact homogeneous_support_eq hP he hePrime 0 h
    _ = n + 1 := Finset.card_range _

theorem log_house_coeff_scaled_shear_scale_le {p : BinaryPolynomial F} {n : ℕ} (hp : p.IsHomogeneous n) (m j c : ℕ)
    (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L) (hpL : ∀ e, Real.log (max 1 (house (p.coeff e))) ≤ L)
    (hLogLe53 : Real.log m ≤ L) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((MvPolynomial.C ((m : F) ^ c) * shearScale (m : F) (j : F) p).coeff e'))) ≤
      n + (1 + n + c) * L + n * j := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmLeExp : (m : ℝ) ≤ Real.exp L := (Real.log_le_iff_le_exp hm0).1 hLogLe53
  have hHouseBound : ∀ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤
      Real.exp ((1 + n + c) * L + n * j) := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    rw [weight_one_fin_two] at hw
    rw [hw]
    have h1 : house (p.coeff e) ≤ Real.exp L := house_le_exp_of_log_max_le (hpL e)
    have h2 : house ((m : F) ^ (n + c)) ≤ Real.exp L ^ (n + c) := by
      rw [show ((m : F) ^ (n + c)) = (((m ^ (n + c) : ℕ) : ℤ) : F) by push_cast; ring, house_intCast]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmLeExp _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ n :=
      calc (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ e 0 :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (j : ℝ)]) _
        _ ≤ Real.exp j ^ n := pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) (by omega)
    calc house (p.coeff e * (m : F) ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ (Real.exp L * Real.exp L ^ (n + c)) * Real.exp j ^ n :=
          mul_le_mul ((house_mul_le _ _).trans (mul_le_mul h1 h2 (house_nonneg _) (Real.exp_pos _).le)) h3
            (by positivity) (by positivity)
      _ = Real.exp ((1 + n + c) * L + n * j) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hsum := coeff_house_sum_scaled_shift_le p m j c
  have hcard := support_card_le_of_homogeneous hp
  have hT : 0 ≤ (n : ℝ) + (1 + n + c) * L + n * j := by positivity
  refine log_max_one_house_le_of_house_le_exp hT ?_
  refine (house_coeff_le_coeff_house_sum _ _).trans (hsum.trans ?_)
  calc ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ ∑ e ∈ p.support, Real.exp ((1 + n + c) * L + n * j) := Finset.sum_le_sum hHouseBound
    _ = p.support.card * Real.exp ((1 + n + c) * L + n * j) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp n * Real.exp ((1 + n + c) * L + n * j) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (p.support.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
          _ ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    _ = Real.exp (n + (1 + n + c) * L + n * j) := by rw [← Real.exp_add]; ring_nf

end Integral

end ArithmeticCore.D.TranscendenceBasisAlgSize
