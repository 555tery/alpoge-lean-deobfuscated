/- Reading edition
Relates infinitely many normalized solutions with eighth power valuations outside finitely
many places to infinitely many points on y² = x³ + x + 2, using valuation and finiteness
arguments.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace curve_correspondence

theorem quartic_form_smul {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    planeOcticForm (c • u) = c ^ 8 * planeOcticForm u := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, Pi.smul_apply, smul_eq_mul]
  ring

theorem perm_fixes_zero (j : Fin 3) : swapOneSucc j 0 = 0 := by
  fin_cases j <;> decide

theorem finite_normalized_log_height_le (F : Type) [Field F] [NumberField F] (B : ℝ) :
    {a : Fin 4 → F | a 0 = 1 ∧ logHeight a ≤ B}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 4 => {x : F | logHeight₁ x ≤ B})
    (fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)).subset ?_
  rintro a ⟨h0, hB⟩
  refine Set.mem_univ_pi.2 fun i => ?_
  show logHeight₁ (a i) ≤ B
  have e : (![a i, 1] : Fin 2 → F) = a ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [h0]
  rw [logHeight₁_eq_logHeight, e]
  exact (logHeight_comp_le _ a).trans hB

theorem finite_affine_solutions (F : Type) [Field F] [CharZero F] (hD : FiniteOcticPointsOutsideEllipticImage) (hC : (hScale11 F).Finite)
    (j : Fin 3) :
    {a : Fin 4 → F | a 0 = 1 ∧ NondegenerateZeroSum a ∧ planeOcticForm (a ∘ swapOneSucc j) = 0}.Finite := by
  let φ : (Fin 4 → F) → Fin 4 → F := fun a => (-32 / a (swapOneSucc j 3)) • (a ∘ swapOneSucc j)
  refine Set.Finite.of_finite_image (f := φ) (((hD F).union (hC.image ellipticToOctic)).subset ?_) ?_
  · rintro _ ⟨a, ⟨h0, hP, hO⟩, rfl⟩
    by_cases hm : φ a ∈ ellipticToOctic '' hScale11 F
    · exact Or.inr hm
    · refine Or.inl ⟨?_, ?_, ?_, hm⟩
      · show -32 / a (swapOneSucc j 3) * a (swapOneSucc j 3) = -32
        exact div_mul_cancel₀ _ (hP.2.1 _)
      · show ∑ i, -32 / a (swapOneSucc j 3) * a (swapOneSucc j i) = 0
        rw [← Finset.mul_sum, Equiv.sum_comp (swapOneSucc j) a, hP.1, mul_zero]
      · simp only [φ, quartic_form_smul, hO, mul_zero]
  · intro a ha b hb hab
    have h0 := congrFun hab 0
    simp only [φ, Pi.smul_apply, Function.comp_apply, perm_fixes_zero, ha.1, hb.1, smul_eq_mul,
      mul_one] at h0
    have hc : (-32 / a (swapOneSucc j 3)) ≠ 0 := div_ne_zero (by norm_num) (ha.2.1.2.1 _)
    funext i
    have hi := congrFun hab ((swapOneSucc j).symm i)
    simp only [φ, Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply, smul_eq_mul] at hi
    rw [← h0] at hi
    exact mul_left_cancel₀ hc hi

theorem forward (hA : FullTupleHeightBound) (hD : FiniteOcticPointsOutsideEllipticImage) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (h : {a : Fin 4 → F | a 0 = 1 ∧ NondegenerateZeroSum a ∧ ValuationAdmissibility S a}.Infinite) : (hScale11 F).Infinite := by
  intro hC
  apply h
  refine ((finite_normalized_log_height_le F (ack 13 28 * primeLogNormSum (· ∈ S) +
      ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|))).union
    (Set.finite_iUnion fun j => finite_affine_solutions F hD hC j)).subset ?_
  rintro a ⟨h0, hP, hF⟩
  rcases hA F S hS a hP hF with ⟨j, hj⟩ | hb
  · exact Or.inr (Set.mem_iUnion.2 ⟨j, h0, hP, hj⟩)
  · exact Or.inl ⟨h0, hb⟩

theorem sq_roots_finite {F : Type} [Field F] (c : F) : {y : F | y ^ 2 = c}.Finite := by
  classical
  exact ((Polynomial.nthRoots 2 c).toFinset.finite_toSet).subset fun y hy => by
    simpa [Polynomial.mem_nthRoots] using hy

theorem curve_points_finite_fiber {F : Type} [Field F] (X : Set F) (hX : X.Finite) :
    {P : F × F | P ∈ hScale11 F ∧ P.1 ∈ X}.Finite := by
  refine (hX.biUnion fun x _ =>
    (Set.finite_singleton x).prod (sq_roots_finite (x ^ 3 + x + 2))).subset ?_
  rintro ⟨x, y⟩ ⟨hP, hx⟩
  exact Set.mem_biUnion hx (Set.mk_mem_prod rfl hP)

theorem fourth_roots_shift_finite {F : Type} [Field F] (d : F) : {x : F | (x + 1) ^ 4 = d}.Finite := by
  classical
  refine (((Polynomial.nthRoots 4 d).toFinset.finite_toSet).image fun z => z - 1).subset ?_
  intro x hx
  refine ⟨x + 1, ?_, by ring⟩
  simpa [Polynomial.mem_nthRoots] using hx

def badLocus {F : Type} [Field F] (x : F) : F :=
  (x - 1) * (x + 1) * ((x + 1) ^ 4 + 16) * ((x - 1) ^ 8 - 64 * (x + 1) ^ 4)

theorem badLocus_roots_finite {F : Type} [Field F] [CharZero F] : {x : F | badLocus x = 0}.Finite := by
  let q : Polynomial F := (Polynomial.X - 1) * (Polynomial.X + 1) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 8 - 64 * (Polynomial.X + 1) ^ 4)
  have hRealization : ∀ x, q.eval x = badLocus x := by intro x; simp [q, badLocus]
  refine (ArithmeticCore.DiophantineExamples.Field.exceptional_quadruple_finiteness.finite_roots_of_eval_zero_ne_zero q ?_).subset ?_
  · rw [hRealization]; norm_num [badLocus]
  · intro x hx
    show q.eval x = 0
    rw [hRealization]
    exact hx

section Val
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valuation_three_le_one (h2 : v.valuation F 2 = 1) : v.valuation F 3 ≤ 1 := by
  have h3 : (3 : F) = 1 + 2 := by norm_num
  rw [h3]
  exact Valuation.map_add_le _ (by rw [map_one]) h2.le

theorem valuation_four_eq_one (h2 : v.valuation F 2 = 1) : v.valuation F 4 = 1 := by
  rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]

theorem valuation_divisibility (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2) (h2 : v.valuation F 2 = 1)
    (hX : x + 1 ≠ 0) (hm : x ^ 2 + 3 - 2 * y ≠ 0) (hp : x ^ 2 + 3 + 2 * y ≠ 0) :
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 - 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 + 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x + 1) = WithZero.exp (2 * n)) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have h3 := valuation_three_le_one v h2
  have h4 := valuation_four_eq_one v h2
  have hProdBound : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hx1 : x - 1 ≠ 0 := fun h => mul_ne_zero hp hm (by rw [hProdBound, h]; ring)
  have hValTwoY : v.valuation F (2 * y) = v.valuation F y := by rw [Valuation.map_mul, h2, one_mul]
  rcases lt_or_ge 1 (v.valuation F x) with hA | hB
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hA
    obtain ⟨hRatio5, hkx⟩ := exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hx0
    have hk : 0 < hRatio5 := by rw [hkx, e0, WithZero.exp_lt_exp] at hA; exact hA
    have hxLower : v.valuation F (x + 1) = WithZero.exp hRatio5 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hA), hkx]
    have hx3 : v.valuation F (x ^ 3) = WithZero.exp (3 * hRatio5) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hx2 : v.valuation F (x ^ 2) = WithZero.exp (2 * hRatio5) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hlt : v.valuation F (x + 2) < v.valuation F (x ^ 3) := by
      rw [hx3]
      refine lt_of_le_of_lt (Valuation.map_add_le _ hkx.le (h2.le.trans ?_)) ?_
      · rw [e0, WithZero.exp_le_exp]; omega
      · rw [WithZero.exp_lt_exp]; omega
    have hApply3 : v.valuation F (y ^ 2) = WithZero.exp (3 * hRatio5) := by
      rw [hy, show x ^ 3 + x + 2 = x ^ 3 + (x + 2) by ring,
        Valuation.map_add_eq_of_lt_left _ hlt, hx3]
    have hy0 : y ≠ 0 := by rintro rfl; simp at hApply3; exact WithZero.exp_ne_zero hApply3.symm
    obtain ⟨equivC, hCancels7⟩ := exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hy0
    have hyk : 2 * equivC = 3 * hRatio5 := by
      rw [map_pow, hCancels7, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hApply3
      push_cast at hApply3
      exact hApply3
    have hsq : v.valuation F (x ^ 2 + 3) = WithZero.exp (2 * hRatio5) := by
      rw [Valuation.map_add_eq_of_lt_left _
        (lt_of_le_of_lt h3 (by rw [hx2, e0, WithZero.exp_lt_exp]; omega)), hx2]
    have hStrict : v.valuation F (2 * y) < v.valuation F (x ^ 2 + 3) := by
      rw [hValTwoY, hCancels7, hsq, WithZero.exp_lt_exp]; omega
    have hValLt6 : v.valuation F (-(2 * y)) < v.valuation F (x ^ 2 + 3) := by
      rwa [Valuation.map_neg]
    refine ⟨⟨hRatio5 / 2, ?_⟩, ⟨hRatio5 / 2, ?_⟩, ⟨hRatio5 / 2, ?_⟩⟩
    · rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hValLt6, hsq, WithZero.exp_inj]; omega
    · rw [Valuation.map_add_eq_of_lt_left _ hStrict, hsq, WithZero.exp_inj]; omega
    · rw [hxLower, WithZero.exp_inj]; omega
  · have hXOne4 : v.valuation F (x + 1) ≤ 1 := Valuation.map_add_le _ hB (by rw [map_one])
    have hValLe : v.valuation F y ≤ 1 := by
      by_contra hc
      push Not at hc
      have hy0 : y ≠ 0 := by rintro rfl; simp at hc
      obtain ⟨equivC, hCancels7⟩ := exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hy0
      have hk : 0 < equivC := by rw [hCancels7, e0, WithZero.exp_lt_exp] at hc; exact hc
      have hle : v.valuation F (x ^ 3 + x + 2) ≤ 1 :=
        Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 3) hB) h2.le
      rw [← hy, map_pow, hCancels7, ← WithZero.exp_nsmul, e0, WithZero.exp_le_exp,
        nsmul_eq_mul] at hle
      push_cast at hle
      omega
    rcases lt_or_eq_of_le hXOne4 with hX1 | hX1
    · obtain ⟨kX, hCancels2⟩ := exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hX
      have hk : kX < 0 := by rw [hCancels2, e0, WithZero.exp_lt_exp] at hX1; exact hX1
      have hX2 : v.valuation F ((x + 1) ^ 2) < 1 := by
        rw [map_pow, hCancels2, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
        push_cast
        omega
      have hConstLe : ∀ c : F, v.valuation F c ≤ 1 → v.valuation F (c * (x + 1)) < 1 := by
        intro c hc
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hX1
      have hq : v.valuation F ((x + 1) ^ 2 + (-3) * (x + 1) + 4) = 1 := by
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ hX2 (hConstLe _ (by rw [Valuation.map_neg]; exact h3))), h4]
      have hfac : y ^ 2 = (x + 1) * ((x + 1) ^ 2 + (-3) * (x + 1) + 4) := by
        linear_combination hy
      have hy2 : v.valuation F (y ^ 2) = WithZero.exp kX := by
        rw [hfac, Valuation.map_mul, hq, mul_one, hCancels2]
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact WithZero.exp_ne_zero hy2.symm
      obtain ⟨equivC, hCancels7⟩ := exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hy0
      have hyk : 2 * equivC = kX := by
        rw [map_pow, hCancels7, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hy2
        push_cast at hy2
        exact hy2
      have hylt : v.valuation F (2 * y) < 1 := by
        rw [hValTwoY, hCancels7, e0, WithZero.exp_lt_exp]; omega
      have hg : ∀ s : F, v.valuation F s < 1 →
          v.valuation F ((x + 1) ^ 2 + (-2) * (x + 1) + s + 4) = 1 := by
        intro s hs
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hX2
            (hConstLe _ (by rw [Valuation.map_neg]; exact h2.le))) hs), h4]
      refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨equivC, ?_⟩⟩
      · rw [show x ^ 2 + 3 - 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + -(2 * y) + 4 by ring,
          hg _ (by rwa [Valuation.map_neg])]
        simp
      · rw [show x ^ 2 + 3 + 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + 2 * y + 4 by ring, hg _ hylt]
        simp
      · rw [hCancels2, WithZero.exp_inj]; omega
    · have hPointwiseLe : ∀ s : F, v.valuation F s ≤ 1 → v.valuation F (x ^ 2 + 3 + s) ≤ 1 :=
        fun s hs => Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 2) h3) hs
      have hMaxBound2 : v.valuation F (x ^ 2 + 3 - 2 * y) ≤ 1 := by
        rw [sub_eq_add_neg]; exact hPointwiseLe _ (by rw [Valuation.map_neg, hValTwoY]; exact hValLe)
      have hpLe : v.valuation F (x ^ 2 + 3 + 2 * y) ≤ 1 := hPointwiseLe _ (by rw [hValTwoY]; exact hValLe)
      obtain ⟨k1_2, hkBound5⟩ := exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hx1
      have hPowBound8 : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) =
          WithZero.exp (4 * k1_2) := by
        rw [← Valuation.map_mul, hProdBound, map_pow, hkBound5, ← WithZero.exp_nsmul, nsmul_eq_mul]
        norm_num
      have hBase4 : v.valuation F (x ^ 2 + 3 + 2 * y) = 1 ∨
          v.valuation F (x ^ 2 + 3 - 2 * y) = 1 := by
        by_contra hc
        push Not at hc
        have hLtIdx := lt_of_le_of_ne hpLe hc.1
        have hMLt := lt_of_le_of_ne hMaxBound2 hc.2
        have hsum : v.valuation F (x ^ 2 + 3) < 1 := by
          have := Valuation.map_add_lt _ hLtIdx hMLt
          rwa [show x ^ 2 + 3 + 2 * y + (x ^ 2 + 3 - 2 * y) = 2 * (x ^ 2 + 3) by ring,
            Valuation.map_mul, h2, one_mul] at this
        have hUpper5 : k1_2 < 0 := by
          have : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left' hpLe) hMLt
          rw [hPowBound8, e0, WithZero.exp_lt_exp] at this
          omega
        have hSqrtLe2 : v.valuation F ((x - 1) ^ 2) < 1 := by
          rw [map_pow, hkBound5, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
          push_cast
          omega
        have hLin2 : v.valuation F (2 * (x - 1)) < 1 := by
          rw [Valuation.map_mul, h2, one_mul, hkBound5, e0, WithZero.exp_lt_exp]; exact hUpper5
        have h1 : v.valuation F ((x - 1) ^ 2 + 2 * (x - 1) + 4) = 1 := by
          rw [Valuation.map_add_eq_of_lt_right _ (by
            rw [h4]; exact Valuation.map_add_lt _ hSqrtLe2 hLin2), h4]
        rw [show (x - 1) ^ 2 + 2 * (x - 1) + 4 = x ^ 2 + 3 by ring] at h1
        rw [h1] at hsum
        exact lt_irrefl _ hsum
      rcases hBase4 with h1 | h1
      · refine ⟨⟨k1_2, ?_⟩, ⟨0, by rw [h1]; simp⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, one_mul] at hPowBound8
        exact hPowBound8
      · refine ⟨⟨0, by rw [h1]; simp⟩, ⟨k1_2, ?_⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, mul_one] at hPowBound8
        exact hPowBound8

end Val

theorem smul_property {F : Type} [Field F] {c : F} (hc : c ≠ 0) {s : Fin 4 → F} (hs : NondegenerateZeroSum s) :
    NondegenerateZeroSum (c • s) := by
  refine ⟨?_, fun i => mul_ne_zero hc (hs.2.1 i), fun i j hij => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs.1, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_ne_zero hc (hs.2.2 i j hij)

theorem eighth_power_units_smul {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (u : Fin 4 → F)
    (hMulLe33 : ∀ v ∉ S, ∀ i, ∃ n : ℤ, v.valuation F (u i) = WithZero.exp (8 * n))
    {c : F} (hc : c ≠ 0) : ValuationAdmissibility S (c • u) := by
  intro v hWitness k hk i
  obtain ⟨secondFactor, hni⟩ := hMulLe33 v hWitness i
  obtain ⟨hExistsDirection, hnk⟩ := hMulLe33 v hWitness k
  obtain ⟨hcAux7, hFactorBound⟩ := exceptional_quadruple_finiteness.valuation_eq_exp_of_ne_zero v hc
  have hik := hk i
  simp only [Pi.smul_apply, smul_eq_mul, Valuation.map_mul] at hik
  rw [hni, hnk, hFactorBound, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp] at hik
  have hr : (c • u) i / (c • u) k = u i / u k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  rw [hr, map_div₀, hni, hnk, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le (show secondFactor ≤ hExistsDirection by omega) with h | h
  · left
    rw [h, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem curve_point_gives_solution {F : Type} [Field F] [NumberField F] (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2)
    (hb : badLocus x ≠ 0) : NondegenerateZeroSum (ellipticToOctic (x, y)) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = 1 →
        ∀ i, ∃ n : ℤ, v.valuation F (ellipticToOctic (x, y) i) = WithZero.exp (8 * n) := by
  simp only [badLocus, mul_ne_zero_iff] at hb
  obtain ⟨⟨⟨hx1, hX⟩, h3⟩, h4⟩ := hb
  have e0 : ellipticToOctic (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have e1 : ellipticToOctic (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have e2 : ellipticToOctic (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have e3 : ellipticToOctic (x, y) 3 = -32 := rfl
  have hProdBound : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hm : x ^ 2 + 3 - 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← hProdBound, h, mul_zero])
  have hp : x ^ 2 + 3 + 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← hProdBound, h, zero_mul])
  refine ⟨⟨?_, fun i => ?_, fun i j hij => ?_⟩, fun v h2 i => ?_⟩
  · rw [Fin.sum_univ_four, e0, e1, e2, e3]
    linear_combination 8 * hy
  · fin_cases i
    · exact pow_ne_zero 2 hm
    · exact pow_ne_zero 2 hp
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hX)
    · show (-32 : F) ≠ 0
      norm_num
  · have hPair2 : ellipticToOctic (x, y) 0 + ellipticToOctic (x, y) 1 ≠ 0 := by
      rw [e0, e1]; intro h; apply h3; linear_combination (1 / 2) * h - 4 * hy
    have h23 : ellipticToOctic (x, y) 2 + ellipticToOctic (x, y) 3 ≠ 0 := by
      rw [e2, e3]; intro h; apply h3; linear_combination (-1 / 2) * h
    have hNondeg9 : ellipticToOctic (x, y) 0 + ellipticToOctic (x, y) 2 ≠ 0 := by
      rw [e0, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 - 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 - 2 * y) ^ 2) * h
    have h13 : ellipticToOctic (x, y) 1 + ellipticToOctic (x, y) 3 ≠ 0 := by
      rw [e1, e3]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 - 2 * y) ^ 2 - 32) * h
    have hLt03 : ellipticToOctic (x, y) 0 + ellipticToOctic (x, y) 3 ≠ 0 := by
      rw [e0, e3]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 + 2 * y) ^ 2 - 32) * h
    have h12 : ellipticToOctic (x, y) 1 + ellipticToOctic (x, y) 2 ≠ 0 := by
      rw [e1, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 + 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 + 2 * y) ^ 2) * h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact hPair2 | exact h23 | exact hNondeg9 | exact h13 | exact hLt03 | exact h12
      | exact (add_comm _ _).trans_ne hPair2 | exact (add_comm _ _).trans_ne h23
      | exact (add_comm _ _).trans_ne hNondeg9 | exact (add_comm _ _).trans_ne h13
      | exact (add_comm _ _).trans_ne hLt03 | exact (add_comm _ _).trans_ne h12
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := valuation_divisibility v x y hy h2 hX hm hp
    fin_cases i
    · refine ⟨a, ?_⟩
      show v.valuation F ((x ^ 2 + 3 - 2 * y) ^ 2) = _
      rw [map_pow, ha, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨b, ?_⟩
      show v.valuation F ((x ^ 2 + 3 + 2 * y) ^ 2) = _
      rw [map_pow, hb, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨c, ?_⟩
      show v.valuation F (-2 * (x + 1) ^ 4) = _
      rw [Valuation.map_mul, Valuation.map_neg, h2, one_mul, map_pow, hc, ← WithZero.exp_nsmul,
        WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      show v.valuation F (-32) = _
      rw [Valuation.map_neg, show (32 : F) = 2 ^ 5 by norm_num, map_pow, h2, one_pow]
      simp

theorem backward (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS2 : ∀ v ∉ S, v.valuation F 2 = 1) (h : (hScale11 F).Infinite) :
    {a : Fin 4 → F | a 0 = 1 ∧ NondegenerateZeroSum a ∧ ValuationAdmissibility S a}.Infinite := by
  let G : Set (F × F) := {P | P ∈ hScale11 F ∧ badLocus P.1 ≠ 0}
  have hG : G.Infinite := by
    intro hGf
    apply h
    refine (hGf.union (curve_points_finite_fiber _ badLocus_roots_finite)).subset ?_
    intro P hP
    by_cases hb : badLocus P.1 = 0
    · exact Or.inr ⟨hP, hb⟩
    · exact Or.inl ⟨hP, hb⟩
  let f : F × F → Fin 4 → F := fun P => (ellipticToOctic P 0)⁻¹ • ellipticToOctic P
  have hmem : ∀ P ∈ G, f P ∈ {a : Fin 4 → F | a 0 = 1 ∧ NondegenerateZeroSum a ∧ ValuationAdmissibility S a} := by
    rintro ⟨x, y⟩ ⟨hP, hb⟩
    obtain ⟨hpr, hMulLe33⟩ := curve_point_gives_solution x y hP hb
    have hc : (ellipticToOctic (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    refine ⟨?_, smul_property hc hpr, eighth_power_units_smul S _ (fun v hWitness => hMulLe33 v (hS2 v hWitness)) hc⟩
    show (ellipticToOctic (x, y) 0)⁻¹ * ellipticToOctic (x, y) 0 = 1
    exact inv_mul_cancel₀ (hpr.2.1 0)
  have hFiberSum : ∀ a : Fin 4 → F, {P | P ∈ G ∧ f P = a}.Finite := by
    intro a
    refine (curve_points_finite_fiber _ (fourth_roots_shift_finite (16 * a 2 / a 3))).subset ?_
    rintro ⟨x, y⟩ ⟨⟨hP, hb⟩, rfl⟩
    refine ⟨hP, ?_⟩
    obtain ⟨hpr, -⟩ := curve_point_gives_solution x y hP hb
    have hc : (ellipticToOctic (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    show (x + 1) ^ 4 = 16 * ((ellipticToOctic (x, y) 0)⁻¹ * (-2 * (x + 1) ^ 4)) /
      ((ellipticToOctic (x, y) 0)⁻¹ * -32)
    have h0 := hpr.2.1 0
    field_simp
    ring
  intro hA
  apply hG
  have hCompat : (f '' G).Finite := hA.subset (by rintro _ ⟨P, hP, rfl⟩; exact hmem P hP)
  refine (hCompat.biUnion fun a _ => hFiberSum a).subset ?_
  intro P hP
  exact Set.mem_biUnion (Set.mem_image_of_mem f hP) ⟨hP, rfl⟩

end curve_correspondence

theorem curve_correspondence : InfinitudeFromBoundAndDescent := by
  intro hA hD F _ _ S hS hS2
  exact ⟨curve_correspondence.forward hA hD F S hS, curve_correspondence.backward F S hS2⟩

end ArithmeticCore.PlaneOctic2
