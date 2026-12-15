/- Reading edition
Derives logarithmic house bounds for powers, products, sums, determinants, and monomials,
then shows bounded homogeneous relation coefficients vanish when the corresponding
relation predicate fails.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure.PeriodEstimates2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.UniformSelection.SplitGadget
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

section Integers

theorem integer_log_height_nonneg4 (a : ℤ) : 0 ≤ integerLogHeight a := Real.log_nonneg (le_max_left _ _)

theorem logHeight_mul_le2 (a b : ℤ) : integerLogHeight (a * b) ≤ integerLogHeight a + integerLogHeight b := by
  unfold integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem integer_log_height_eq_log_abs {a : ℤ} (ha : a ≠ 0) : integerLogHeight a = Real.log |(a : ℝ)| := by
  unfold integerLogHeight
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem integer_log_height_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : integerLogHeight (a * b) = integerLogHeight a + integerLogHeight b := by
  rw [integer_log_height_eq_log_abs ha, integer_log_height_eq_log_abs hb, integer_log_height_eq_log_abs (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem integer_log_height_pow2 {a : ℤ} (ha : a ≠ 0) (m : ℕ) : integerLogHeight (a ^ m) = m * integerLogHeight a := by
  induction m with
  | zero => simp [integerLogHeight]
  | succ m ih =>
    rw [pow_succ, integer_log_height_mul (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section AdelicBounds
variable (additionLawsExistIff : HouseBoundsStatement) {F : Type} [Field F] [NumberField F]
include additionLawsExistIff

theorem log_house_mul_le6 (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := ((additionLawsExistIff F).2 x y).1

theorem log_house_add_le2 (x y : 𝓞 F) : logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 := ((additionLawsExistIff F).2 x y).2.1

theorem log_house_neg2 (x : 𝓞 F) : logHouse (-x) = logHouse x := ((additionLawsExistIff F).2 x x).2.2.1

theorem logHouse_nonneg2 (x : 𝓞 F) : 0 ≤ logHouse x := ((additionLawsExistIff F).2 x x).2.2.2.1

theorem log_house_le_mul_add_finrank_sub_one (x y : 𝓞 F) (hy : y ≠ 0) : logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y :=
  ((additionLawsExistIff F).2 x y).2.2.2.2.1 hy

theorem integer_log_height_norm_le (x : 𝓞 F) : integerLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * logHouse x := ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.1

theorem integer_log_height_norm_eq_sum_log3 (x : 𝓞 F) (hx : x ≠ 0) :
    integerLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.1 hx

theorem log_house_le_iff_infinite_place_le_exp (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : logHouse x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((additionLawsExistIff F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem logHouse_intCast (m : ℤ) : logHouse (m : 𝓞 F) = integerLogHeight m := ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem log_house_one4 : logHouse (1 : 𝓞 F) = 0 := by
  have := logHouse_intCast additionLawsExistIff (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [integerLogHeight]

theorem log_house_zero : logHouse (0 : 𝓞 F) = 0 := by
  have := logHouse_intCast additionLawsExistIff (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [integerLogHeight]

theorem log_house_pow_le4 (x : 𝓞 F) (m : ℕ) : logHouse (x ^ m) ≤ m * logHouse x := by
  induction m with
  | zero => simp [log_house_one4 additionLawsExistIff]
  | succ m ih =>
    rw [pow_succ]
    have := log_house_mul_le6 additionLawsExistIff (x ^ m) x
    push_cast
    linarith

theorem log_house_prod_le {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : logHouse (∏ i ∈ s, f i) ≤ ∑ i ∈ s, logHouse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_house_one4 additionLawsExistIff]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := log_house_mul_le6 additionLawsExistIff (f a) (∏ i ∈ s, f i)
    linarith

theorem log_house_sum_le_add_card {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, logHouse (f i) ≤ B) :
    logHouse (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_house_zero additionLawsExistIff, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := log_house_add_le2 additionLawsExistIff (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (logHouse (f a)) (logHouse (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem log_house_det_le2 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, logHouse (A b i) ≤ B) : logHouse A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have hPermTermBound : ∀ π : Equiv.Perm μ, logHouse (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hProdBound : logHouse (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (log_house_prod_le additionLawsExistIff _ _).trans ?_
      calc ∑ i, logHouse (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact hProdBound
    · rw [hs, Units.neg_smul, one_smul, log_house_neg2 additionLawsExistIff]; exact hProdBound
  have := log_house_sum_le_add_card additionLawsExistIff Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => hPermTermBound π
  simpa [Fintype.card_perm] using this

theorem log_house_eval_monomial_one_le {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, logHouse (f s) ≤ Y) :
    logHouse (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (log_house_prod_le additionLawsExistIff _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (log_house_pow_le4 additionLawsExistIff _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem homogeneous_eval_height_bound {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ hasSmallHomogeneousRelation κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, logHouse (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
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

end AdelicBounds

section CharacteristicP
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem eval_witt_denominator (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : CoordinateFamily p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (denominatorFrobeniusPower p K n (β := β) den) = (evalWittPolynomial p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [denominatorFrobeniusPower, map_pow]
  congr 1
  have key : ∀ W : WittVector p (JetCoeffIndex K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (JetCoeffIndex K n (α ⊕ β)))) (fun a => wittVariables p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, wittVariables, ev, hn]
    exact aeval_X _ _

end CharacteristicP

end ArithmeticCore.V.QuotientClosure.PeriodEstimates2
