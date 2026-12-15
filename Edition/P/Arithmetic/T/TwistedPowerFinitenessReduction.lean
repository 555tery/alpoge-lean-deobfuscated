/- Reading edition
Bounds the count of near-degenerate places of twisted power tuples by places where
coefficients are non-units, deducing finiteness from a height inequality when N ≥ 7 and N
≠ 8.
-/

import P.Arithmetic.N.NumberFieldPowerValuationReduction

namespace ArithmeticCore.FourPointHypotheses
open Classical ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.DiophantineExamples.Field.number_field_power_bound_reduction NumberField IsDedekindDomain Height

variable {F : Type} [Field F] [NumberField F] {c : Fin 4 → F} {N : ℕ}

theorem finite_setOf_valuation_ne_one (hc : ∀ i, c i ≠ 0) : {v : HeightOneSpectrum (𝓞 F) | ∃ i, v.valuation F (c i) ≠ 1}.Finite :=
  (Set.finite_iUnion fun i => (HeightOneSpectrum.Support.finite (𝓞 F) (c i)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) (c i)⁻¹)).subset fun v ⟨i, h⟩ => Set.mem_iUnion.2 ⟨i, by_contra fun z =>
      h (valuation_eq_one_of_not_lt_of_inv_not_lt v _ (hc i) (fun a => z (.inl a)) fun a => z (.inr a))⟩

theorem ratio_const_of_sq_eq (hN : 7 ≤ N) {x : Fin 4 → F} {t : F} (h : ∀ i, c i * x i ^ N / t ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (hWitness : ¬ ∃ i, v.valuation F (c i) ≠ 1) {i j : Fin 4} {y : WithZero (Multiplicative ℤ)}
    (e : v.valuation F (c i * x i ^ N / t / (c j * x j ^ N / t)) = y) (h1 : y ≤ 1) :
    (y = 1 ∨ y ≤ WithZero.exp (-7 : ℤ)) ∧ (y = WithZero.exp (-8 : ℤ) → N = 8) := by
  have x0 : ∀ i, x i ≠ 0 := fun i z => h i (by rw [z, zero_pow (by omega), mul_zero, zero_div])
  have c1 : ∀ i, v.valuation F (c i) = 1 := fun i => by_contra fun z => hWitness ⟨i, z⟩
  rw [div_div_div_cancel_right₀ (div_ne_zero_iff.1 (h 0)).2, mul_div_mul_comm, ← div_pow, map_mul, map_div₀, c1, c1,
    div_one, one_mul, map_pow] at e
  subst e
  exact discrete_power_gap_and_exp_neg_eight _ ((Valuation.ne_zero_iff _).2 (div_ne_zero (x0 i) (x0 j)))
    ((pow_le_one_iff_of_nonneg zero_le (by omega)).1 h1) N hN

theorem count_le_bad_coefficient_places (hN : 7 ≤ N) {x : Fin 4 → F} {t : F} (h : ∀ i, c i * x i ^ N / t ≠ 0) :
    smallOrderCount (fun i => c i * x i ^ N / t) ≤ primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1 :=
  have f := finite_setOf_valuation_ne_one fun i => left_ne_zero_of_mul (div_ne_zero_iff.1 (h i)).1
  (prime_sum_le_sum_log_abs_norm _ _ f fun _ ⟨_, _, _, h2, h3⟩ => by_contra fun z =>
    (ratio_const_of_sq_eq hN h z rfl h2.le).1.elim h2.ne h3.not_ge).trans_eq (finsum_mem_eq_finite_toFinset_sum _ f).symm

theorem finite_of_height_inequality {A B : ℝ} (hA : 0 ≤ A) (hO : ExceptionalValuationFiniteness) (hN : 7 ≤ N) (hMulLe33 : N ≠ 8) (h : ∀ s : Fin 4 → F, NondegenerateZeroSum s →
      (GaussNorm.OctavicParametrization fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ A * smallOrderCount s + B) :
    {x : Fin 4 → F | x 0 = 1 ∧ NondegenerateZeroSum fun i => c i * x i ^ N}.Finite := by
  by_cases hc : ∀ i, c i ≠ 0
  swap
  · exact Set.finite_empty.subset fun x hx => hc fun i => left_ne_zero_of_mul (hx.2.2.1 i)
  refine Set.Finite.of_finite_fibers (fun x i => c i * x i ^ N / c 0) (((hO F _ 0 (finite_setOf_valuation_ne_one hc)).union
    (Set.Finite.pi' fun _ : Fin 4 => finite_setOfPred_logHeight₁_le F (A * (primeLogNormSum
      fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) + B))).subset ?_) fun s _ => ?_
  · rintro _ ⟨x, ⟨x0, p1, p2, hStep16⟩, rfl⟩
    have n : ∀ i, c i * x i ^ N / c 0 ≠ 0 := fun i => div_ne_zero (p2 i) (hc 0)
    have s0 : c 0 * x 0 ^ N / c 0 = 1 := by rw [x0, one_pow, mul_one, div_self (hc 0)]
    have p : NondegenerateZeroSum fun i => c i * x i ^ N / c 0 := ⟨by rw [← Finset.sum_div, p1, zero_div], n,
      fun i j e => (add_div _ _ _).symm.trans_ne (div_ne_zero (hStep16 i j e) (hc 0))⟩
    refine (h _ p).imp (fun y => ⟨s0, p, y, fun v hWitness e => ?_⟩) fun y j => ?_
    · obtain ⟨j, -, basisVec2⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun j => v.valuation F (c j * x j ^ N / c 0)
      rw [basisVec2, ← div_eq_iff ((Valuation.ne_zero_iff _).2 (n j)), ← map_div₀] at e
      exact hMulLe33 ((ratio_const_of_sq_eq hN n hWitness e (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)).2 rfl)
    · refine le_trans ?_ (y.trans (add_le_add (mul_le_mul_of_nonneg_left (count_le_bad_coefficient_places hN n) hA) le_rfl))
      rw [logHeight₁_eq_logHeight, show ![c j * x j ^ N / c 0, 1] = (fun i => c i * x i ^ N / c 0) ∘ ![j, 0] by
        funext k; fin_cases k; exacts [rfl, s0.symm]]
      exact logHeight_comp_le _ _
  · refine (Set.Finite.pi' fun i => (Polynomial.nthRoots N (s i * c 0 / c i)).finite_toSet).subset fun x hx i => ?_
    have := hc 0
    have := hc i
    rw [Set.mem_setOf_eq, Polynomial.mem_nthRoots (by omega), ← Set.mem_singleton_iff.1 hx.2]
    field_simp

end ArithmeticCore.FourPointHypotheses
