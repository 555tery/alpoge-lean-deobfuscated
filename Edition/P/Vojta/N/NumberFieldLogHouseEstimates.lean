/- Reading edition
Establishes basic estimates for the integer logarithmic height and the logarithmic house
on number-field integers, covering products, sums, negation, powers and integer multiples,
then derives small residue representatives from house bounds.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds
public import P.Arithmetic.P.PrimitiveElementConstantBounds
public import P.Arithmetic.S.SmallIntegralPrimitiveGenerator
public import P.Arithmetic.B.BoundedBezoutDenominator
public import P.Arithmetic.P.PowerBasisCoordinateHeightBounds
public import P.Arithmetic.B.BoundedMonicModelOfIntegralGenerator

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure.FiniteSIntegralMatrixCosets
open NumberField Module
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

theorem exists_integral_generator_data : ExistsIntegralGenerator :=
  primitive_element_data_of_auxiliary exists_generator_of_finrank_eq exists_bounded_monic_model bounded_denominator
      power_basis_coordinate_height_bound

theorem integerLogHeight_nonneg (n : ℤ) : 0 ≤ integerLogHeight n := Real.log_nonneg (le_max_left _ _)

theorem abs_le_exp_integer_log_height2 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (integerLogHeight n) := by
  unfold integerLogHeight
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem integer_log_height_mono {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : integerLogHeight m ≤ integerLogHeight n := by
  unfold integerLogHeight
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)

theorem integer_log_height_le_log_of_abs_le2 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : integerLogHeight n ≤ Real.log B := by
  unfold integerLogHeight
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem logHeight_mul_le2 (m n : ℤ) : integerLogHeight (m * n) ≤ integerLogHeight m + integerLogHeight n := by
  unfold integerLogHeight
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem integer_log_height_nat_cast_of_pos2 {w : ℕ} (hw : 1 ≤ w) : integerLogHeight (w : ℤ) = Real.log w := by
  unfold integerLogHeight
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]

section Laws
variable (additionLawsExistIff : HouseBoundsStatement) {F : Type} [Field F] [NumberField F]
include additionLawsExistIff

theorem one_le_lD2 : 1 ≤ onePlusLogAbsDiscriminant F := (additionLawsExistIff F).1

theorem log_house_mul_le7 (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := ((additionLawsExistIff F).2 x y).1

theorem log_house_add_le3 (x y : 𝓞 F) : logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 := ((additionLawsExistIff F).2 x y).2.1

theorem log_house_neg3 (x : 𝓞 F) : logHouse (-x) = logHouse x := ((additionLawsExistIff F).2 x x).2.2.1

theorem logHouse_nonneg2 (x : 𝓞 F) : 0 ≤ logHouse x := ((additionLawsExistIff F).2 x x).2.2.2.1

theorem logHouse_le_mul_add_of_ne_zero (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y :=
  ((additionLawsExistIff F).2 x y).2.2.2.2.1 hy

theorem log_house_le_iff_infinite_place_le_exp2 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    logHouse x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem logHouse_intCast (n : ℤ) : logHouse (n : 𝓞 F) = integerLogHeight n := ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem log_house_zero : logHouse (0 : 𝓞 F) = 0 := by
  have h := logHouse_intCast additionLawsExistIff (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [integerLogHeight]

theorem log_house_one5 : logHouse (1 : 𝓞 F) = 0 := by
  have h := logHouse_intCast additionLawsExistIff (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [integerLogHeight]

theorem log_house_pow_le5 (x : 𝓞 F) (n : ℕ) : logHouse (x ^ n) ≤ n * logHouse x := by
  induction n with
  | zero => simp [log_house_one5 additionLawsExistIff]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [log_house_mul_le7 additionLawsExistIff (x ^ n) x]

theorem log_house_zsmul_le (n : ℤ) (x : 𝓞 F) : logHouse (n • x) ≤ integerLogHeight n + logHouse x := by
  rw [zsmul_eq_mul, ← logHouse_intCast additionLawsExistIff (F := F)]
  exact log_house_mul_le7 additionLawsExistIff _ _

theorem log_house_sum_le_add_card {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHouse (g i) ≤ B) : logHouse (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_house_zero additionLawsExistIff (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := log_house_add_le3 additionLawsExistIff (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (logHouse (g a)) (logHouse (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith

end Laws

theorem smallResidueRep_of_houseBounds (additionLawsExistIff : HouseBoundsStatement) : smallResidueRepresentative := by
  intro d
  refine ⟨2 * (d : ℝ) * (importedPrimitiveElementConstant d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_integral_generator_data F d hd
  have hD : 1 ≤ onePlusLogAbsDiscriminant F := one_le_lD2 additionLawsExistIff
  have hK : logHouse θ ≤ (importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F := hT.hθ
  have hΔ : integerLogHeight Δ ≤ (importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F := hT.discHeight3
  have hmAux4 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have hDiscNeZero : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := logHouse_le_mul_add_of_ne_zero additionLawsExistIff y hDiscNeZero
  rw [hd, logHouse_intCast additionLawsExistIff] at h1
  have hPointwise : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHouse ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ integerLogHeight Δ + integerLogHeight m + d * logHouse θ := by
    intro a _
    have r1 := log_house_zsmul_le additionLawsExistIff (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : integerLogHeight (co x a % (Δ * m)) ≤ integerLogHeight (Δ * m) := by
      apply integer_log_height_mono
      have hn := Int.emod_nonneg (co x a) hmAux4
      have hl := Int.emod_lt (co x a) hmAux4
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have hImageEq2 := logHeight_mul_le2 Δ m
    have evalFour := log_house_pow_le5 additionLawsExistIff θ a
    have hRAux2 : (a : ℝ) * logHouse θ ≤ d * logHouse θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (logHouse_nonneg2 additionLawsExistIff θ)
    linarith
  have hB : 0 ≤ integerLogHeight Δ + integerLogHeight m + d * logHouse θ := by
    have := integerLogHeight_nonneg Δ; have := integerLogHeight_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (logHouse_nonneg2 additionLawsExistIff θ)
    linarith
  have h2 := log_house_sum_le_add_card additionLawsExistIff Finset.univ _ hB hPointwise
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hBasicBound : ((d : ℝ) - 1) * integerLogHeight Δ ≤ d * integerLogHeight Δ := by nlinarith [integerLogHeight_nonneg Δ]
  have hdAux2 : (d : ℝ) * integerLogHeight Δ ≤ d * ((importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrank3 : (d : ℝ) * logHouse θ ≤ d * ((importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hdLe : (d : ℝ) ≤ d * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

end ArithmeticCore.V.QuotientClosure.FiniteSIntegralMatrixCosets
