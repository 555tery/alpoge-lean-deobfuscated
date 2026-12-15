/- Reading edition
Characterizes integrality using extending valuation rings, proves maximality of their
centres, and establishes simultaneous integral approximation and finiteness in finite
extensions.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline.IntegralClosureOverValuation
open IsLocalRing Polynomial Module
variable {F L : Type} [Field F] [Field L] [Algebra F L] {R : ValuationSubring F} {U V : ValuationSubring L}

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem {M : Type} [Field M] (U : ValuationSubring M) (x : M) : U.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ U := by
  rw [← U.mem_nonunits_iff, U.mem_nonunits_iff_or]

theorem valuation_algebraMap_lt_one_iff2 (h : LiesOver3 R U) (a : F) : U.valuation (algebraMap F L a) < 1 ↔ R.valuation a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem, valuation_lt_one_iff_eq_zero_or_inv_not_mem, ← map_inv₀, h, map_eq_zero]

theorem lies_above_of_mem_and_lt_one (h : ∀ a ∈ R, algebraMap F L a ∈ U)
    (h' : ∀ a, R.valuation a < 1 → U.valuation (algebraMap F L a) < 1) : LiesOver3 R U := fun a => ⟨fun ha => by
  by_contra c
  rcases (valuation_lt_one_iff_eq_zero_or_inv_not_mem _ _).1 (h' a⁻¹ ((valuation_lt_one_iff_eq_zero_or_inv_not_mem _ _).2 (.inr (by rwa [inv_inv])))) with e | e
  · rw [map_eq_zero, inv_eq_zero] at e
    exact c (e ▸ R.zero_mem)
  · exact e (by rwa [map_inv₀, inv_inv]), h a⟩

theorem mem_of_isIntegral2 {A : Type} [CommRing A] [Algebra A L] (h : ∀ a, algebraMap A L a ∈ U) {x : L}
    (hx : IsIntegral A x) : x ∈ U := by
  let _ : Algebra A U := ((algebraMap A L).codRestrict U h).toAlgebra
  have : IsScalarTower A U L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := U))
  exact y.2

theorem isIntegral_iff_forall_mem {x : L} : IsIntegral R x ↔ ∀ U, LiesOver3 R U → x ∈ U := by
  refine ⟨fun hx U hU => mem_of_isIntegral2 (A := R) (fun a => (hU a).2 a.2) hx, fun h => of_not_not fun hxR => ?_⟩
  obtain rfl | hx0 := eq_or_ne x 0
  · exact hxR isIntegral_zero
  let := invertibleOfNonzero hx0
  let B := Algebra.adjoin R {x⁻¹}
  let xinv : B.toSubring := ⟨x⁻¹, Algebra.subset_adjoin rfl⟩
  have : (maximalIdeal R).map (algebraMap _ B) + .span {xinv} ≠ ⊤ := fun eq ↦ hxR <|
    have ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top _ _
      (maximalIdeal.isMaximal R).ne_top eq
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], by simpa using .inr hpx⟩
  have ⟨V, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) _ this
  refine (V.inv_mem_nonunits_iff.mp <| hV.2 ⟨_, le_add_self (α := Ideal B) (Ideal.subset_span rfl), rfl⟩).resolve_left
    hx0 (h V (lies_above_of_mem_and_lt_one (fun r hr ↦ hV.1 (B.algebraMap_mem ⟨r, hr⟩)) fun a ha => ?_))
  have ha' := (R.valuation_le_one_iff a).1 ha.le
  exact V.mem_nonunits_iff.1 (hV.2 ⟨_, le_self_add (α := Ideal B)
    (Ideal.mem_map_of_mem _ ((R.valuation_lt_one_iff ⟨a, ha'⟩).2 ha)), rfl⟩)

theorem exists_scalar_coeff_eq_one (R : ValuationSubring F) {p : F[X]} (hp : p ≠ 0) :
    ∃ c : F, (∀ i, (C c * p).coeff i ∈ R) ∧ ∃ i, (C c * p).coeff i = 1 := by
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => R.valuation (p.coeff i)) (by simpa using hp)
  have hInvJNonneg : p.coeff j ≠ 0 := mem_support_iff.1 hj
  refine ⟨(p.coeff j)⁻¹, fun i => ?_, j, by simp [hInvJNonneg]⟩
  by_cases hi : i ∈ p.support
  · rw [← R.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm i hi) zero_le
  · rw [coeff_C_mul, notMem_support_iff.1 hi, mul_zero]; exact R.zero_mem

theorem coeff_iterate_divX (p : F[X]) (j i : ℕ) : (divX^[j] p).coeff i = p.coeff (i + j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; omega

theorem exists_integral_unit_multiplier3 [Algebra.IsAlgebraic F L] (hV : LiesOver3 R V) {x : L} (hx : x ∈ V) :
    ∃ s, V.valuation s = 1 ∧ IsIntegral R s ∧ IsIntegral R (s * x) := by
  obtain ⟨p₀, h0, e0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  obtain ⟨c, hc, i, hi⟩ := exists_scalar_coeff_eq_one R h0
  have e : aeval x (C c * p₀) = 0 := by rw [map_mul, e0, mul_zero]
  generalize C c * p₀ = p at hc hi e
  let s : ℕ → L := fun j => aeval x (divX^[j] p)
  have step : ∀ j, s (j + 1) * x = s j - algebraMap F L (p.coeff j) := fun j => by
    have := congrArg (aeval x) (divX_mul_X_add (divX^[j] p))
    rw [map_add, map_mul, aeval_X, aeval_C, coeff_iterate_divX, zero_add] at this
    simp only [s, Function.iterate_succ_apply']
    exact eq_sub_of_add_eq this
  have mem : ∀ j U, LiesOver3 R U → s j ∈ U := fun j U hU => by
    rcases eq_or_ne x 0 with x0 | x0; swap; rcases U.mem_or_inv_mem x with h | h; swap
    · induction j with
      | zero => exact (show s 0 = 0 from e) ▸ U.zero_mem
      | succ j ih =>
        rw [(eq_mul_inv_iff_mul_eq₀ x0).2 (step j)]
        exact mul_mem (sub_mem ih ((hU _).2 (hc j))) h
    all_goals
      have h : x ∈ U := by first | exact h | exact x0 ▸ U.zero_mem
      simp only [s, aeval_eq_sum_range, Algebra.smul_def, coeff_iterate_divX]
      exact sum_mem fun k _ => mul_mem ((hU _).2 (hc _)) (pow_mem h _)
  by_cases ex : ∃ j, V.valuation (s j) = 1
  · obtain ⟨j, hj⟩ := ex
    refine ⟨s j, hj, isIntegral_iff_forall_mem.2 (mem j), isIntegral_iff_forall_mem.2 fun U hU => ?_⟩
    rcases j with _ | j
    · rw [show s 0 = 0 from e, zero_mul]; exact U.zero_mem
    · rw [step]; exact sub_mem (mem j U hU) ((hU _).2 (hc j))
  · have lt : ∀ j, V.valuation (s j) < 1 := fun j =>
      ((V.valuation_le_one_iff _).2 (mem j V hV)).lt_of_ne fun h => ex ⟨j, h⟩
    have h1 : V.valuation (s (i + 1) * x) < 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)).trans_lt (lt _)
    have := V.valuation.map_sub_lt (lt i) h1
    rw [step, hi] at this
    simp at this

def centerIdeal2 (h : LiesOver3 R U) : Ideal (integralClosure R L) :=
  (maximalIdeal U).comap ((algebraMap (integralClosure R L) L).codRestrict U fun x => isIntegral_iff_forall_mem.1 x.2 U h)

theorem mem_centerIdeal_iff3 (h : LiesOver3 R U) {x : integralClosure R L} : x ∈ centerIdeal2 h ↔ U.valuation x.1 < 1 := by
  rw [centerIdeal2, Ideal.mem_comap, U.valuation_lt_one_iff]; rfl

theorem centre_is_maximal (h : LiesOver3 R U) : (centerIdeal2 h).IsMaximal := by
  have : (centerIdeal2 h).IsPrime := Ideal.comap_isPrime _ _
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) _ ?_
  convert maximalIdeal.isMaximal R
  ext a
  rw [Ideal.under_def, Ideal.mem_comap, mem_centerIdeal_iff3, R.valuation_lt_one_iff]
  exact valuation_algebraMap_lt_one_iff2 h a

variable [Algebra.IsAlgebraic F L]

theorem le_of_centre_eq (h : LiesOver3 R U) (h' : LiesOver3 R V) (e : centerIdeal2 h = centerIdeal2 h') : U ≤ V := fun x hx => by
  obtain ⟨s, h1, h2, h3⟩ := exists_integral_unit_multiplier3 h hx
  have : ¬ V.valuation s < 1 := fun c => ((mem_centerIdeal_iff3 h).1 (e.ge ((mem_centerIdeal_iff3 h' (x := ⟨s, h2⟩)).2 c))).ne h1
  have h4 := (V.valuation_le_one_iff _).2 (isIntegral_iff_forall_mem.1 h3 V h')
  rw [map_mul] at h4
  exact (V.valuation_le_one_iff _).1 ((le_mul_of_one_le_left' (not_lt.1 this)).trans h4)

theorem exists_integral_approx (h : LiesOver3 R U) {x : L} (hx : x ∈ U) : ∃ z : integralClosure R L, U.valuation (z.1 - x) < 1 := by
  obtain ⟨s, h1, h2, h3⟩ := exists_integral_unit_multiplier3 h hx
  obtain ⟨t, a, ha, e⟩ := (centre_is_maximal h).exists_inv (x := ⟨s, h2⟩) fun c => ((mem_centerIdeal_iff3 h).1 c).ne h1
  refine ⟨t * ⟨_, h3⟩, ?_⟩
  have e' : t.1 * s + a.1 = 1 := congrArg Subtype.val e
  have : (t * ⟨_, h3⟩ : integralClosure R L).1 - x = -(a.1 * x) := by
    change t.1 * (s * x) - x = _
    linear_combination x * e'
  rw [this, Valuation.map_neg, map_mul]
  exact (mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 hx)).trans_lt ((mem_centerIdeal_iff3 h).1 ha)

theorem approx {ι : Type} [_root_.Finite ι] (U : ι → ValuationSubring L) (inj : Function.Injective U)
    (h : ∀ i, LiesOver3 R (U i)) (y : ι → L) (hy : ∀ i, y i ∈ U i) :
    ∃ x, IsIntegral R x ∧ ∀ i, (U i).valuation (x - y i) < 1 := by
  choose z hz using fun i => exists_integral_approx (h i) (hy i)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun i => centerIdeal2 (h i)) (fun i j ne => by
    have := centre_is_maximal (h i)
    have := centre_is_maximal (h j)
    exact Ideal.isCoprime_of_isMaximal fun e =>
      ne (inj ((le_of_centre_eq _ _ e).antisymm (le_of_centre_eq _ _ e.symm)))) z
  refine ⟨x.1, x.2, fun i => ?_⟩
  have := (U i).valuation.map_add_lt ((mem_centerIdeal_iff3 _).1 (hx i)) (hz i)
  simpa using this

theorem finite_extensions [FiniteDimensional F L] (R : ValuationSubring F) :
    {U : ValuationSubring L | LiesOver3 R U}.Finite := by
  classical
  by_contra c
  obtain ⟨S, hS, card⟩ := Set.Infinite.exists_subset_card_eq c (finrank F L + 1)
  choose e he heBound2 using fun i : S => approx (R := R) (fun j : S => j.1) Subtype.val_injective (fun j => hS j.2)
    (fun j => if j = i then 1 else 0) fun j => by split_ifs; exacts [one_mem _, zero_mem _]
  have li : LinearIndependent F e := Fintype.linearIndependent_iff.2 fun g hg i => by
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => R.valuation (g i)) ⟨i, Finset.mem_univ _⟩
    suffices g j = 0 by simpa [this] using hj i (Finset.mem_univ _)
    by_contra hInvJNonneg
    have h1 : ∑ k, algebraMap F L ((g j)⁻¹ * g k) * (e k - if j = k then 1 else 0) = -1 := by
      simp only [mul_sub, Finset.sum_sub_distrib, map_mul, mul_assoc, ← Finset.mul_sum, ← Algebra.smul_def _ (e _), hg]
      simp [hInvJNonneg]
    have := j.1.valuation.map_sum_lt (s := Finset.univ) (g := 1) one_ne_zero
      (f := fun k => algebraMap F L ((g j)⁻¹ * g k) * (e k - if j = k then 1 else 0)) fun k _ => by
        rw [map_mul]
        refine (mul_le_of_le_one_left' ((j.1.valuation_le_one_iff _).2 ((hS j.2 _).2 ?_))).trans_lt (heBound2 k j)
        rw [← R.valuation_le_one_iff, map_mul, map_inv₀]
        exact inv_mul_le_one_of_le₀ (hj k (Finset.mem_univ _)) zero_le
    rw [h1] at this
    simp at this
  have := li.fintype_card_le_finrank
  rw [Fintype.card_coe] at this
  omega

end ArithmeticCore.Pipeline.IntegralClosureOverValuation
