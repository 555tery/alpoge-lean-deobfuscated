/- Reading edition
Combines curve height bounds, rational parametrizations and a derivative counting lemma to
show values of f on zeros of a nonzero H, off finitely many polynomial sections, number
O(√N).
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.BinaryValues2

open scoped Polynomial

namespace CurveValueCount

theorem eval_aeval_param (f : BinaryPolynomial2) (p q : ℚ[X]) (t : ℚ) :
    (MvPolynomial.aeval ![p, q] f).eval t = ev f (p.eval t, q.eval t) := by
  change _ = MvPolynomial.eval ![p.eval t, q.eval t] f
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => fin_cases i <;> simp [hf]

theorem aeval_comp_param (f : BinaryPolynomial2) (p q s : ℚ[X]) :
    MvPolynomial.aeval ![p.comp s, q.comp s] f = (MvPolynomial.aeval ![p, q] f).comp s := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, Polynomial.add_comp]
  | mul_X f i hf => fin_cases i <;> simp [hf, Polynomial.mul_comp]

theorem exists_factor_vanishing {H : BinaryPolynomial2} (hH : H ≠ 0) {z : ℤ × ℤ} (h : val H z = 0) :
    ∃ G ∈ UniqueFactorizationMonoid.factors H, val G z = 0 := by
  simp only [val, ev] at h ⊢
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hH
  set φ := MvPolynomial.eval ![((z.1 : ℤ) : ℚ), ((z.2 : ℤ) : ℚ)]
  have hu' : φ (UniqueFactorizationMonoid.factors H).prod * φ (u : BinaryPolynomial2) = 0 := by
    rw [← map_mul, hu, h]
  have hNonzero : φ (u : BinaryPolynomial2) ≠ 0 := (u.isUnit.map φ).ne_zero
  have h0 := (mul_eq_zero.mp hu').resolve_right hNonzero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  exact h0

theorem card_le_with_exceptions (V : Finset ℚ) (P : ℚ → Prop) (C : ℝ)
    (hC : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ, (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ P r) →
      (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ))
    (N : ℝ) (hN : 1 ≤ N) (T : Finset ℚ) (hT : ∀ r ∈ T, |(r : ℝ)| ≤ N ∧ (r ∉ V → P r)) :
    (T.card : ℝ) ≤ (V.card + C) * N ^ (1 / 2 : ℝ) := by
  classical
  have h1 : T ⊆ V ∪ T.filter (fun r => r ∉ V) := by
    intro r hr
    by_cases h : r ∈ V
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h⟩)
  have h2 : (T.card : ℝ) ≤ V.card + (T.filter (fun r => r ∉ V)).card := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := hC N hN (T.filter (fun r => r ∉ V)) fun r hr => by
    obtain ⟨hrScale, hCRel⟩ := Finset.mem_filter.mp hr
    exact ⟨(hT r hrScale).1, (hT r hrScale).2 hCRel⟩
  have h4 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h5 : (V.card : ℝ) ≤ V.card * N ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) h4
  rw [add_mul]
  linarith

theorem poly_values_sqrt_count (SL : PolyDerivLowerCount) (g : ℚ[X]) (hg : 2 ≤ g.natDegree) :
    ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ t : ℤ, g.eval (t : ℚ) = r) →
        (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ) := by
  classical
  set d := g.natDegree with hd
  set scaleMatReal : ℝ[X] := g.map (algebraMap ℚ ℝ) with hgAux
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have hlc : (g.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hg0
  set paddedTensor : ℝ := |(d.factorial : ℝ) * (g.leadingCoeff : ℝ)| with hLc
  have hLower2 : 0 < paddedTensor := abs_pos.mpr (mul_ne_zero (by exact_mod_cast d.factorial_ne_zero) hlc)
  have hDerivative : ∀ x : ℝ,
      (Polynomial.derivative^[d] scaleMatReal).eval x = (d.factorial : ℝ) * (g.leadingCoeff : ℝ) := by
    intro x
    have hdeg : (Polynomial.derivative^[d] scaleMatReal).natDegree = 0 := by
      have h1 := Polynomial.natDegree_iterate_derivative scaleMatReal d
      have h2 : scaleMatReal.natDegree = d := Polynomial.natDegree_map _
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, hgAux,
      Polynomial.coeff_map]
    rw [hd, Polynomial.coeff_natDegree]
    simp
  obtain ⟨C, hC⟩ := SL d (by omega)
  set K : ℝ := 1 + 1 / paddedTensor ^ (1 / (d : ℝ)) with hK
  refine ⟨max C 0 * K, fun N hN T hT => ?_⟩
  have hNBound : (0 : ℝ) ≤ N := by linarith
  choose! atomEval htf using fun r hr => (hT r hr).2
  have hinj : Set.InjOn atomEval T := by
    intro r₁ h₁ r₂ h₂ he
    rw [← htf r₁ h₁, ← htf r₂ h₂, he]
  have hcard : (T.image atomEval).card = T.card := Finset.card_image_of_injOn hinj
  set M : ℝ := ∑ n ∈ T.image atomEval, |(n : ℝ)| with hM
  have hPeriod : ∀ n ∈ T.image atomEval, (n : ℝ) ∈ Set.Icc (-M) M ∧ |scaleMatReal.eval (n : ℝ)| ≤ N := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hle : |((atomEval r : ℤ) : ℝ)| ≤ M :=
      Finset.single_le_sum (f := fun n : ℤ => |(n : ℝ)|) (fun _ _ => abs_nonneg _) hn
    refine ⟨abs_le.mp hle, ?_⟩
    have hRealization : scaleMatReal.eval ((atomEval r : ℤ) : ℝ) = ((g.eval ((atomEval r : ℤ) : ℚ) : ℚ) : ℝ) := by
      rw [hgAux, Polynomial.eval_map]
      simp
    rw [hRealization, htf r hr]
    exact (hT r hr).1
  have hbound := hC scaleMatReal (-M) M paddedTensor N (T.image atomEval) hLower2 hNBound (fun x _ => by rw [hDerivative]) hPeriod
  rw [hcard] at hbound
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hg
  have he : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdR
  have hX : (N / paddedTensor) ^ (1 / (d : ℝ)) ≤ N ^ (1 / 2 : ℝ) / paddedTensor ^ (1 / (d : ℝ)) := by
    rw [Real.div_rpow hNBound hLower2.le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN he) (by positivity)
  have h1 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hXZero : 0 ≤ (N / paddedTensor) ^ (1 / (d : ℝ)) := by positivity
  have hsum : 1 + (N / paddedTensor) ^ (1 / (d : ℝ)) ≤ K * N ^ (1 / 2 : ℝ) := by
    have : N ^ (1 / 2 : ℝ) / paddedTensor ^ (1 / (d : ℝ)) = 1 / paddedTensor ^ (1 / (d : ℝ)) * N ^ (1 / 2 : ℝ) := by
      ring
    rw [hK, add_mul, one_mul]
    linarith
  calc (T.card : ℝ) ≤ C * (1 + (N / paddedTensor) ^ (1 / (d : ℝ))) := hbound
    _ ≤ max C 0 * (1 + (N / paddedTensor) ^ (1 / (d : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (K * N ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
    _ = max C 0 * K * N ^ (1 / 2 : ℝ) := by ring

theorem sqrt_count_nonrational_curve (DeductionBoxBound : IntegralPointBoundOffPolynomialCurves)
    (HasPermutationExpansion : CurveHeightBound) (f G : BinaryPolynomial2) (hG : Irreducible G)
    (hno : ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧ MvPolynomial.aeval ![p, q] G = 0) :
    ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r) →
        (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨E, C₀, A, hE⟩ := HasPermutationExpansion f G hG
  set ε : ℝ := 1 / (2 * ((A : ℝ) + 1)) with hε
  have hEpsPos : 0 < ε := by positivity
  obtain ⟨C₁, hC₁⟩ := DeductionBoxBound G ε hG.ne_zero hEpsPos
  set K : ℝ := max 1 (|C₀| * 2 ^ A) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hAε : (A : ℝ) * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have key : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧ r ∉ E) →
        (T.card : ℝ) ≤ max C₁ 0 * K ^ ε * N ^ (1 / 2 : ℝ) := by
    intro N hN T hT
    have hNBound : (0 : ℝ) ≤ N := by linarith
    choose! finite_coord_valuations_below_one hzf using fun r hr => (hT r hr).2
    have hinj : Set.InjOn finite_coord_valuations_below_one T := by
      intro r₁ h₁ r₂ h₂ he
      rw [← (hzf r₁ h₁).2.1, ← (hzf r₂ h₂).2.1, he]
    have hcard : (T.image finite_coord_valuations_below_one).card = T.card := Finset.card_image_of_injOn hinj
    set Y : ℝ := K * N ^ A with hY
    have hYBound : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hN)
    have hPeriod : ∀ z ∈ T.image finite_coord_valuations_below_one, budget z ≤ Y ∧ val G z = 0 ∧ ¬ ∃ p q : ℚ[X],
        (0 < p.natDegree ∨ 0 < q.natDegree) ∧ p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧
          MvPolynomial.aeval ![p, q] G = 0 := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hGNonneg, hfr, hEstimateAux2⟩ := hzf r hr
      refine ⟨?_, hGNonneg, ?_⟩
      · have h1 := hE (finite_coord_valuations_below_one r) hGNonneg (by rw [hfr]; exact hEstimateAux2)
        have h2 : |(val f (finite_coord_valuations_below_one r) : ℝ)| ≤ N := by rw [hfr]; exact (hT r hr).1
        have h3 : (1 + |(val f (finite_coord_valuations_below_one r) : ℝ)|) ^ A ≤ (2 * N) ^ A :=
          pow_le_pow_left₀ (by positivity) (by linarith) A
        calc budget (finite_coord_valuations_below_one r) ≤ C₀ * (1 + |(val f (finite_coord_valuations_below_one r) : ℝ)|) ^ A := h1
          _ ≤ |C₀| * (1 + |(val f (finite_coord_valuations_below_one r) : ℝ)|) ^ A :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C₀| * (2 * N) ^ A := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          _ = |C₀| * 2 ^ A * N ^ A := by rw [mul_pow]; ring
          _ ≤ K * N ^ A := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · rintro ⟨p, q, hpq, -, -, hProj5⟩
        exact hno ⟨p, q, hpq, hProj5⟩
    have hbound := hC₁ Y hYBound (T.image finite_coord_valuations_below_one) hPeriod
    rw [hcard] at hbound
    have hEpsBound4 : Y ^ ε ≤ K ^ ε * N ^ (1 / 2 : ℝ) := by
      rw [hY, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast_mul hNBound]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hAε) (by positivity)
    calc (T.card : ℝ) ≤ C₁ * Y ^ ε := hbound
      _ ≤ max C₁ 0 * Y ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₁ 0 * (K ^ ε * N ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hEpsBound4 (le_max_right _ _)
      _ = max C₁ 0 * K ^ ε * N ^ (1 / 2 : ℝ) := by ring
  refine ⟨E.card + max C₁ 0 * K ^ ε, fun N hN T hT => ?_⟩
  refine card_le_with_exceptions E (fun r => ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧ r ∉ E) _ key N hN T
    fun r hr => ⟨(hT r hr).1, fun hEstimateAux2 => ?_⟩
  obtain ⟨z, hz, hfz⟩ := (hT r hr).2
  exact ⟨z, hz, hfz, hEstimateAux2⟩

def CurveValueCountBound (f G : BinaryPolynomial2) (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ) : Prop :=
  ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) →
    (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

theorem sqrt_count_param_curve (SL : PolyDerivLowerCount) (f G : BinaryPolynomial2) (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ))
    (hE : ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
      ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧
      ∃ C : ℝ, CurveValueCountBound f G L C := by
  classical
  set g := MvPolynomial.aeval ![p₀, q₀] f with hg
  set V : Finset ℚ := E.image (val f) with hV
  have hbase : ∀ z : ℤ × ℤ, val G z = 0 → val f z ∉ V → ∃ t : ℤ, val f z = g.eval (t : ℚ) ∧
      (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z hz hzV
    have hNormLe6 : z ∉ E := fun h => hzV (Finset.mem_image_of_mem _ h)
    obtain ⟨t, ht⟩ := hE z hz hNormLe6
    refine ⟨t, ?_, ht⟩
    rw [hg, eval_aeval_param, ht]
    rfl
  by_cases h2 : 2 ≤ g.natDegree
  · obtain ⟨C, hC⟩ := poly_values_sqrt_count SL g h2
    refine ⟨∅, by simp, V.card + C, fun N hN T hT => card_le_with_exceptions V
      (fun r => ∃ t : ℤ, g.eval (t : ℚ) = r) C hC N hN T fun r hr => ⟨(hT r hr).1, fun hCRel => ?_⟩⟩
    obtain ⟨z, hz, hfz, -⟩ := (hT r hr).2
    obtain ⟨t, ht, -⟩ := hbase z hz (by rw [hfz]; exact hCRel)
    exact ⟨t, by rw [← ht, hfz]⟩
  by_cases h1 : g.natDegree = 1
  · set a := g.coeff 1 with haDef
    set b := g.coeff 0 with hbDef2
    have hExpansion30 : g = Polynomial.C a * Polynomial.X + Polynomial.C b :=
      Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have ha : a ≠ 0 := by
      have hg0 : g ≠ 0 := by
        rintro h
        rw [h] at h1
        simp at h1
      have := Polynomial.leadingCoeff_ne_zero.mpr hg0
      rwa [Polynomial.leadingCoeff, h1] at this
    set s : ℚ[X] := Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b) with hsDef2
    refine ⟨{(p₀.comp s, q₀.comp s)}, ?_, V.card + 0, fun N hN T hT => card_le_with_exceptions V
      (fun _ => False) 0 ?_ N hN T fun r hr => ⟨(hT r hr).1, fun hCRel => ?_⟩⟩
    · intro l hl
      rw [Finset.mem_singleton] at hl
      subst hl
      change MvPolynomial.aeval ![p₀.comp s, q₀.comp s] f = Polynomial.X
      rw [aeval_comp_param]
      change g.comp s = _
      rw [hExpansion30, hsDef2]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1, one_mul]
      ring
    · intro N _ T hT
      have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => (hT r hr).2
      simp [hT0]
    · obtain ⟨z, hz, hfz, hL⟩ := (hT r hr).2
      obtain ⟨t, ht, hPoint4⟩ := hbase z hz (by rw [hfz]; exact hCRel)
      apply hL _ (Finset.mem_singleton_self _)
      have hst : s.eval r = t := by
        rw [hsDef2, ← hfz, ht, hExpansion30]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_add]
        field_simp
        ring
      simp only [Polynomial.eval_comp, hst]
      exact hPoint4
  · have h0 : g.natDegree = 0 := by omega
    refine ⟨∅, by simp, V.card + 1, fun N hN T hT =>
      card_le_with_exceptions V (fun r => r          = g.coeff 0) 1 ?_ N hN T
        fun r hr => ⟨(hT r hr).1, fun hCRel => ?_⟩⟩
    · intro N hN T hT
      have hle : T.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ => by
        rw [(hT r₁ h₁).2, (hT r₂ h₂).2]
      have h4 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
      calc (T.card : ℝ) ≤ 1 := by exact_mod_cast hle
        _ ≤ 1 * N ^ (1 / 2 : ℝ) := by linarith
    · obtain ⟨z, hz, hfz, -⟩ := (hT r hr).2
      obtain ⟨t, ht, -⟩ := hbase z hz (by rw [hfz]; exact hCRel)
      rw [← hfz, ht]
      nth_rewrite 1 [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.eval_C

theorem exists_curve_value_count_bound (DeductionBoxBound : IntegralPointBoundOffPolynomialCurves) (SL :
    PolyDerivLowerCount) (geomProduct : RationalCurveParam) (HasPermutationExpansion : CurveHeightBound) (f G :
    BinaryPolynomial2)
    (hG : Irreducible G) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧
      ∃ C : ℝ, CurveValueCountBound f G L C := by
  by_cases growthLabelVertex : ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
      MvPolynomial.aeval ![p, q] G = 0
  · obtain ⟨p, q, hpq, hProj5⟩ := growthLabelVertex
    obtain ⟨p₀, q₀, E, hE⟩ := geomProduct G p q hG hpq hProj5
    exact sqrt_count_param_curve SL f G p₀ q₀ E hE
  · obtain ⟨C, hC⟩ := sqrt_count_nonrational_curve DeductionBoxBound HasPermutationExpansion f G hG growthLabelVertex
    refine ⟨∅, by simp, C, fun N hN T hT => hC N hN T fun r hr => ?_⟩
    obtain ⟨h1, z, hz, hfz, -⟩ := hT r hr
    exact ⟨h1, z, hz, hfz⟩

end CurveValueCount

open CurveValueCount in
theorem curve_value_sqrt_count : CurveCountAssembly := by
  intro DeductionBoxBound SL geomProduct HasPermutationExpansion f H hH
  classical
  have hc : ∀ G : BinaryPolynomial2, ∃ L : Finset (ℚ[X] × ℚ[X]), ∃ C : ℝ, Irreducible G →
      (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧ CurveValueCountBound f G L C := by
    intro G
    by_cases hG : Irreducible G
    · obtain ⟨L, hL, C, hC⟩ := exists_curve_value_count_bound DeductionBoxBound SL geomProduct HasPermutationExpansion f G hG
      exact ⟨L, C, fun _ => ⟨hL, hC⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hG⟩
  choose HasCompatibleGaloisLift squareSite hL4 using hc
  set F := (UniqueFactorizationMonoid.factors H).toFinset with hF
  have hirr : ∀ G ∈ F, Irreducible G := fun G hG =>
    UniqueFactorizationMonoid.irreducible_of_factor G (Multiset.mem_toFinset.mp hG)
  refine ⟨F.biUnion HasCompatibleGaloisLift, ∑ G ∈ F, squareSite G, ?_, fun N hN T hT => ?_⟩
  · intro l hl
    obtain ⟨G, hG, hl⟩ := Finset.mem_biUnion.mp hl
    exact (hL4 G (hirr G hG)).1 l hl
  · set AuxIndex2 : BinaryPolynomial2 → Finset ℚ := fun G => T.filter fun r => ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧
      ∀ l ∈ HasCompatibleGaloisLift G, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ)) with hAuxEstimate5
    have hsub : T ⊆ F.biUnion AuxIndex2 := by
      intro r hr
      obtain ⟨-, z, hEstimate11, hfz, hL⟩ := hT r hr
      obtain ⟨G, hGAux2, hGZero2⟩ := exists_factor_vanishing hH hEstimate11
      have hGBound2 : G ∈ F := Multiset.mem_toFinset.mpr hGAux2
      exact Finset.mem_biUnion.mpr ⟨G, hGBound2, Finset.mem_filter.mpr ⟨hr, z, hGZero2, hfz,
        fun l hl => hL l (Finset.mem_biUnion.mpr ⟨G, hGBound2, hl⟩)⟩⟩
    have hcard : (T.card : ℝ) ≤ ∑ G ∈ F, ((AuxIndex2 G).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hG : ∀ G ∈ F, ((AuxIndex2 G).card : ℝ) ≤ squareSite G * N ^ (1 / 2 : ℝ) := fun G hG =>
      (hL4 G (hirr G hG)).2 N hN (AuxIndex2 G) fun r hr => by
        obtain ⟨hrScale, hw⟩ := Finset.mem_filter.mp hr
        exact ⟨(hT r hrScale).1, hw⟩
    calc (T.card : ℝ) ≤ ∑ G ∈ F, ((AuxIndex2 G).card : ℝ) := hcard
      _ ≤ ∑ G ∈ F, squareSite G * N ^ (1 / 2 : ℝ) := Finset.sum_le_sum hG
      _ = (∑ G ∈ F, squareSite G) * N ^ (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm

end ArithmeticCore.Deduction2.BinaryValues2
