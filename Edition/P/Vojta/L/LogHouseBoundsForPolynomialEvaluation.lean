/- Reading edition
Develops integer height and logarithmic house estimates for products, sums, determinants
and monomials, then applies a bounded relation exclusion to deduce coefficient vanishing.
-/

import P.ExplicitBounds.L.LogHouseAndIdealBounds

section

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds.PeriodEstimates2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module

section Integers

theorem integer_log_height_nonneg (a : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight a := Real.log_nonneg (le_max_left _ _)

theorem integer_log_height_mul_le3 (a b : ℤ) : ArithmeticCore.integerLogHeight (a * b) ≤
    ArithmeticCore.integerLogHeight a + ArithmeticCore.integerLogHeight b := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem integer_log_height_eq_log_abs_of_ne_zero2 {a : ℤ} (ha : a ≠ 0) : ArithmeticCore.integerLogHeight a = Real.log |(a : ℝ)| := by
  unfold ArithmeticCore.integerLogHeight
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem integer_log_height_mul_of_ne_zero {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : ArithmeticCore.integerLogHeight (a * b) =
    ArithmeticCore.integerLogHeight a + ArithmeticCore.integerLogHeight b := by
  rw [integer_log_height_eq_log_abs_of_ne_zero2 ha, integer_log_height_eq_log_abs_of_ne_zero2 hb,
      integer_log_height_eq_log_abs_of_ne_zero2 (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem integer_log_height_pow {a : ℤ} (ha : a ≠ 0) (m : ℕ) : ArithmeticCore.integerLogHeight (a ^ m) =
    m * ArithmeticCore.integerLogHeight a := by
  induction m with
  | zero => simp [ArithmeticCore.integerLogHeight]
  | succ m ih =>
    rw [pow_succ, integer_log_height_mul_of_ne_zero (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section AdditionLaws
variable (additionLawsExistIff : ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.LogHouseProperties)
    {F : Type} [Field F] [NumberField F]
include additionLawsExistIff

theorem logHouse_mul_le (x y : 𝓞 F) : HeightElimination.logHouse (x * y) ≤ HeightElimination.logHouse x +
    HeightElimination.logHouse y := ((additionLawsExistIff F).2 x y).1

theorem logHouse_add_le (x y : 𝓞 F) : HeightElimination.logHouse (x + y) ≤ max (HeightElimination.logHouse x)
    (HeightElimination.logHouse y) + 1 := ((additionLawsExistIff F).2 x y).2.1

theorem logHouse_neg (x : 𝓞 F) : HeightElimination.logHouse (-x) = HeightElimination.logHouse x := ((additionLawsExistIff F).2 x x).2.2.1

theorem log_house_nonneg4 (x : 𝓞 F) : 0 ≤ HeightElimination.logHouse x := ((additionLawsExistIff F).2 x x).2.2.2.1

theorem log_house_le_log_house_mul_add (x y : 𝓞 F) (hy : y ≠ 0) : HeightElimination.logHouse x ≤
    HeightElimination.logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * HeightElimination.logHouse y :=
  ((additionLawsExistIff F).2 x y).2.2.2.2.1 hy

theorem integer_log_height_norm_le_finrank_mul_house (x : 𝓞 F) : ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) ≤
    finrank ℚ F * HeightElimination.logHouse x := ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.1

theorem integer_log_height_norm_eq_sum_log2 (x : 𝓞 F) (hx : x ≠ 0) :
    ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.1 hx

theorem log_house_le_iff_forall_infinite_place_le (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : HeightElimination.logHouse x ≤ L ↔
    ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem logHouse_intCast (m : ℤ) : HeightElimination.logHouse (m : 𝓞 F) = ArithmeticCore.integerLogHeight m :=
    ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem logHouse_one : HeightElimination.logHouse (1 : 𝓞 F) = 0 := by
  have := logHouse_intCast additionLawsExistIff (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [ArithmeticCore.integerLogHeight]

theorem log_house_zero : HeightElimination.logHouse (0 : 𝓞 F) = 0 := by
  have := logHouse_intCast additionLawsExistIff (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [ArithmeticCore.integerLogHeight]

theorem logHouse_pow_le (x : 𝓞 F) (m : ℕ) : HeightElimination.logHouse (x ^ m) ≤ m * HeightElimination.logHouse x := by
  induction m with
  | zero => simp [logHouse_one additionLawsExistIff]
  | succ m ih =>
    rw [pow_succ]
    have := logHouse_mul_le additionLawsExistIff (x ^ m) x
    push_cast
    linarith

theorem log_house_prod_le_sum {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : HeightElimination.logHouse (∏ i ∈ s,
    f i) ≤ ∑ i ∈ s, HeightElimination.logHouse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_one additionLawsExistIff]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := logHouse_mul_le additionLawsExistIff (f a) (∏ i ∈ s, f i)
    linarith

theorem log_house_sum_le_add_card {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s,
    HeightElimination.logHouse (f i) ≤ B) :
    HeightElimination.logHouse (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_house_zero additionLawsExistIff, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := logHouse_add_le additionLawsExistIff (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (HeightElimination.logHouse (f a)) (HeightElimination.logHouse (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem log_house_det_le_card_mul_add_factorial {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, HeightElimination.logHouse (A b i) ≤ B) : HeightElimination.logHouse A.det ≤ Fintype.card μ *
        B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have hSignedProdBound : ∀ π : Equiv.Perm μ, HeightElimination.logHouse (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hProdBound : HeightElimination.logHouse (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (log_house_prod_le_sum additionLawsExistIff _ _).trans ?_
      calc ∑ i, HeightElimination.logHouse (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact hProdBound
    · rw [hs, Units.neg_smul, one_smul, logHouse_neg additionLawsExistIff]; exact hProdBound
  have := log_house_sum_le_add_card additionLawsExistIff Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => hSignedProdBound π
  simpa [Fintype.card_perm] using this

theorem log_house_eval_monomial_le_degree_mul {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s,
    HeightElimination.logHouse (f s) ≤ Y) :
    HeightElimination.logHouse (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (log_house_prod_le_sum additionLawsExistIff _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (logHouse_pow_le additionLawsExistIff _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem coeff_eq_zero_of_no_small_relation {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.HasSmallHomogeneousRelation κ R y) [Fintype {b :
        σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, HeightElimination.logHouse (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra hNonzero
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hNonzero
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), log_house_zero additionLawsExistIff]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end AdditionLaws

section CharacteristicP
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem eval_witt_denominator (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : CoordinateFamily p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (ArithBounds.Construction6.denominatorPower p K n (β := β) den) =
        (ArithBounds.Construction6.wittEval p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [ArithBounds.Construction6.denominatorPower, map_pow]
  congr 1
  have key : ∀ W : WittVector p (ArithBounds.Construction6.TruncWittPoly K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (ArithBounds.Construction6.TruncWittPoly K n (α ⊕ β)))) (fun a =>
          wittVariables p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, wittVariables, ev, hn]
    exact aeval_X _ _

end CharacteristicP

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds.PeriodEstimates2
