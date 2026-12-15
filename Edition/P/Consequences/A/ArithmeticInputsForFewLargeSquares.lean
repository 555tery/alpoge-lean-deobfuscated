/- Reading edition
Combines bounds on irreducible factor counts and number field heights with the assumed
arithmetic and discriminant estimates to derive the few-squares conclusion.
-/

module
public import P.Consequences.S.SieveAndSquarefreeStatementChain

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Polynomial Finset Real NumberField IsDedekindDomain Module StatementData UniqueFactorizationMonoid

private lemma card_irreducibles_le_nat_degree_prod (s : Multiset ℚ[X]) (h : ∀ q ∈ s, Irreducible q) :
    Multiset.card s ≤ s.prod.natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have hProdBound : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs 0 h0).ne_zero rfl)
    rw [Multiset.card_cons, Multiset.prod_cons, natDegree_mul ha.ne_zero hProdBound]
    have h1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)
    have h2 := ih hs
    omega

private lemma card_normalized_factors_le_nat_degree (f : ℚ[X]) (hf : f ≠ 0) :
    #(normalizedFactors f).toFinset ≤ f.natDegree := by
  have h1 := Multiset.toFinset_card_le (normalizedFactors f)
  have h2 := card_irreducibles_le_nat_degree_prod (normalizedFactors f)
    (fun q hq => irreducible_of_normalized_factor q hq)
  have h3 : (normalizedFactors f).prod.natDegree = f.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hf))
  omega

private lemma mem_normalized_factors_of_monic_dvd {f g : ℚ[X]} (hf : f ≠ 0) (hg : g.Monic)
    (hirr : Irreducible g) (hdvd : g ∣ f) : g ∈ (normalizedFactors f).toFinset := by
  classical
  obtain ⟨q, hq, hRes2⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  have hqm : q.Monic := by
    rw [← normalize_normalized_factor q hq]
    exact monic_normalize (irreducible_of_normalized_factor q hq).ne_zero
  rw [eq_of_monic_of_associated hg hqm hRes2]
  exact Multiset.mem_toFinset.mpr hq

private lemma ht_sub_le3 {K : Type} [Field K] [NumberField K] (x y : K) :
    ht (x - y) ≤ log 2 + ht x + ht y := by
  unfold ht
  have h := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank K] at h
  have hs : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  linarith

private lemma exists_ht_int_cast_le_mul_log (hR : RootHeightLogBound) : ∃ c : ℝ, ∀ (K : Type) [Field K]
    [NumberField K] (m : ℤ) (Y : ℝ), 2 ≤ Y → |(m : ℝ)| ≤ 2 * Y → ht (m : K) ≤ c * log Y := by
  obtain ⟨c, hc⟩ := hR 1 2
  refine ⟨c, fun K _ _ m Y hY hm => hc K (m : K) (X - C m) Y hY (X_sub_C_ne_zero m)
    (natDegree_X_sub_C m).le (fun i => ?_) (by simp)⟩
  have hYAux : 2 * Y ≤ Y ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    simpa using hm.trans hYAux
  · rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero]
    simp only [sub_zero, Int.cast_one, abs_one]
    linarith
  · rw [coeff_sub, coeff_C_of_ne_zero (by omega), coeff_X_of_ne_one (by omega)]
    simp only [sub_zero, Int.cast_zero, abs_zero]
    positivity

private lemma exists_number_field_generated_by_root (g : ℚ[X]) (hg : Irreducible g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      aeval α g = 0 ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  have : Fact (Irreducible g) := ⟨hg⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g, ?_,
    IntermediateField.adjoin_root_eq_top g⟩
  exact (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self

theorem arithmetic_inputs_imply_few_squares : ArithmeticInputsImplyFewSquares := by
  intro hFieldBound6 hAuxBound17 exists_uniform_bound3 hRoot hDiscr3 r A η hη
  obtain ⟨c, hc⟩ := hRoot r A
  obtain ⟨c₁, hc₁⟩ := exists_ht_int_cast_le_mul_log hRoot
  obtain ⟨c', hc'⟩ := hDiscr3 r A
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℕ, 2 * r * (3 * (|c| + |c₁|) + |c'| + 1) / η ≤ j₁ :=
    exists_nat_ge _
  refine ⟨r * j₁, fun J => ?_⟩
  choose C hC using fun s => exists_uniform_bound3 s J
  refine ⟨max (max 2 (exp (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), |C s| + 1)))
    ((J + 1 : ℝ) ^ (2 / η)), fun Y hY f u v D m hfNeZero2 hfr hCoeffBound hBezout hm hVal2 => ?_⟩
  suffices key : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ range J ∧ ∃ p : ℕ, p.Prime ∧ Y ^ (η / 2) < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ))) → #S ≤ r * j₁ by
    have aux : ∀ S : Finset ℤ, (∀ i ∈ S, (∃ n < J, (n : ℤ) = i) ∧ ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)) →
        #S ≤ r * j₁ := by
      intro S hS
      classical
      have hinj : Set.InjOn Int.toNat S := by
        intro a ha b hb hab
        obtain ⟨⟨k, -, rfl⟩, -⟩ := hS a ha
        obtain ⟨⟨l, -, rfl⟩, -⟩ := hS b hb
        simp only [Int.toNat_natCast] at hab
        rw [hab]
      rw [← card_image_of_injOn hinj]
      apply key
      intro n hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      obtain ⟨⟨k, hk, rfl⟩, hq⟩ := hS i hi
      simp only [Int.toNat_natCast]
      exact ⟨mem_range.mpr hk, hq⟩
    exact aux _ (fun i hi => by
      simp only [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hi
      exact ⟨by simpa using h1, h2⟩)
  intro S hS
  by_contra! hlt
  have hYAux : 2 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hYPos2 : 0 < Y := by linarith
  have hL : 3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), |C s| + 1 ≤ log Y := by
    rw [Real.le_log_iff_exp_le hYPos2]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hLBound : 0 < log Y := log_pos (by linarith)
  have hPJ : (J : ℝ) < Y ^ (η / 2) := by
    have h1 : ((J + 1 : ℝ) ^ (2 / η)) ^ (η / 2) ≤ Y ^ (η / 2) :=
      Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hY) (by positivity)
    rw [← Real.rpow_mul (by positivity), show 2 / η * (η / 2) = 1 by field_simp,
      Real.rpow_one] at h1
    linarith
  have hLogP : log (Y ^ (η / 2)) = η / 2 * log Y := Real.log_rpow hYPos2 _
  have hMapPrePsi : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr hfNeZero2
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree ≤ r := by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; exact hfr
  have hG := (card_normalized_factors_le_nat_degree _ hMapPrePsi).trans hdeg
  have hZetaAux2 : ∀ i ∈ S,
      ∃ g ∈ (normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset, ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ)) ∧
        g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
        ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
          ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧
            w.valuation K (α - ((m + (i : ℤ) : ℤ) : K)) < 1 := by
    intro i hi
    obtain ⟨hiNotMem, p, hp, hpP, hpAux, hp2⟩ := hS i hi
    have hLabelBound : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => hpAux (dvd_mul_of_dvd_right h D)
    have hp1 : (p : ℤ) ∣ f.eval (m + i) := dvd_trans (dvd_pow_self _ two_ne_zero) hp2
    obtain ⟨g, hgm, hgi, hgd, hMain⟩ :=
      hAuxBound17 f (m + i) p hp hLabelBound hp1 (hVal2 i (mem_range.mp hiNotMem))
    exact ⟨g, mem_normalized_factors_of_monic_dvd hMapPrePsi hgm hgi hgd, p, hp, hpP, hpAux, hp2, hgm,
      hgi, hgd, hMain⟩
  choose! restrictToGenericFiber hgLe hRest using hZetaAux2
  obtain ⟨g, I, hIS, hIndexCardLe2, hgAux3⟩ : ∃ g : ℚ[X], ∃ I ⊆ S, (∀ i ∈ I, restrictToGenericFiber i = g) ∧ j₁ < #I := by
    classical
    obtain ⟨g, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hgLe
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hG) hlt)
    exact ⟨g, _, filter_subset _ _, fun i hi => (mem_filter.mp hi).2, h⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hgAux3)
  obtain ⟨-, -, -, -, -, -, hRestAux2, hRestSpec2, -⟩ := hRest i₀ (hIS hi₀)
  rw [hIndexCardLe2 i₀ hi₀] at hRestAux2 hRestSpec2
  obtain ⟨K, _, _, α, hAlphaSpec7, htop⟩ := exists_number_field_generated_by_root g hRestAux2
  have hAlphaEq6 : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := hRestSpec2
    have h : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hq, map_mul, hAlphaSpec7, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h
  have hsr : finrank ℚ K ≤ r := by
    have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    have h1 : finrank ℚ K = (minpoly ℚ α).natDegree := by
      rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
    rw [h1]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ α hAlphaSpec7) hRestAux2.ne_zero).trans
      ((natDegree_le_of_dvd hRestSpec2 hMapPrePsi).trans hdeg)
  have hs1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hxi : ∀ i < J, α - (m : K) ≠ (i : K) := by
    intro i hi hx
    apply hVal2 i hi
    have hIntegrable21 : α = ((m + i : ℤ) : K) := by push_cast; rw [← hx]; ring
    have h0 := hAlphaEq6
    rw [hIntegrable21, aeval_def, eval₂_eq_eval_map, eval_intCast_map] at h0
    exact (algebraMap ℤ (K)).injective_int (h0.trans (map_zero _).symm)
  have hRepEq2 : ∀ i ∈ I,
      ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 (K))), p.Prime ∧ Y ^ (η / 2) ≤ p ∧
        (p : 𝓞 (K)) ∈ w.asIdeal ∧
        w.valuation (K) (α - (m : K) - i) ≤ WithZero.exp (-2) := by
    intro i hi
    obtain ⟨p, hp, hpP, hpAux, hp2, -, -, -, hw⟩ := hRest i (hIS hi)
    rw [hIndexCardLe2 i hi] at hw
    obtain ⟨w, hAux3, hwv⟩ := hw (K) α hAlphaSpec7
    refine ⟨p, w, hp, hpP.le, hAux3, ?_⟩
    have hx : α - (m : K) - (i : K) = α - ((m + i : ℤ) : K) := by
      push_cast; ring
    rw [hx]
    exact hFieldBound6 (K) α f u v D (m + i) p hp hAlphaEq6 hBezout hpAux hp2 w hAux3 hwv
  have hUniformBound16 := hC (finrank ℚ (K)) (K) rfl (α - (m : K)) I
    (Y ^ (η / 2)) hPJ (fun i hi => (hS i (hIS hi)).1) hxi hRepEq2
  have hAlphaHeight := hc (K) α f Y hYAux hfNeZero2 hfr hCoeffBound hAlphaEq6
  have hIntHeight := hc₁ (K) m Y hYAux hm
  have hdisc := hc' (K) α f Y hYAux hfNeZero2 hfr hCoeffBound hAlphaEq6 htop
  have hHeightSub2 := ht_sub_le3 α (m : K)
  have hCs : C (finrank ℚ (K)) ≤ ∑ s ∈ range (r + 1), |C s| :=
    (le_abs_self _).trans (single_le_sum (fun s _ => abs_nonneg (C s))
      (mem_range.mpr (by omega)))
  rw [hLogP] at hUniformBound16
  set N : ℝ := ((#I : ℕ) : ℝ) with hN
  have hIndexBound17 : (j₁ : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast hgAux3
  set s : ℝ := ((finrank ℚ (K) : ℕ) : ℝ) with hsDef
  have hs0 : 1 ≤ s := by rw [hsDef]; exact_mod_cast hs1
  have hsAux2 : s ≤ r := by rw [hsDef]; exact_mod_cast hsr
  have hR1 : (1 : ℝ) ≤ r := hs0.trans hsAux2
  set L := log Y with hLDef
  have hJLogNonneg : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ J := by exact_mod_cast h
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have hCBound2 : 0 ≤ ∑ s ∈ range (r + 1), |C s| := sum_nonneg (fun s _ => abs_nonneg (C s))
  have hLogTwo : 0 < log 2 := log_pos (by norm_num)
  set ht' := ht (α - (m : K))
  set D' := log |(discr (K) : ℝ)|
  set M : ℝ := 3 * log 2 + 3 * (|c| + |c₁|) * L + J * log (2 * J) + ∑ s ∈ range (r + 1), |C s|
    with hM
  have h1 : N * (η / 2 * L) ≤ s * (3 * ht' + J * log (2 * J) + C (finrank ℚ (K))) +
      D' := by
    have h := hUniformBound16
    rw [div_le_iff₀ (by linarith)] at h
    have e : (3 * ht' + J * log (2 * J) + D' / s + C (finrank ℚ (K))) * s =
        s * (3 * ht' + J * log (2 * J) + C (finrank ℚ (K))) + D' := by
      field_simp
      ring
    linarith
  have hca : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hLBound.le
  have hAbsMul : c₁ * L ≤ |c₁| * L := mul_le_mul_of_nonneg_right (le_abs_self c₁) hLBound.le
  have hCEq6 : c' * L ≤ |c'| * L := mul_le_mul_of_nonneg_right (le_abs_self c') hLBound.le
  have h2 : 3 * ht' + J * log (2 * J) + C (finrank ℚ (K)) ≤ M := by
    rw [hM]; nlinarith
  have hMBound : 0 ≤ M := by
    rw [hM]; have := abs_nonneg c; have := abs_nonneg c₁; positivity
  have h3 : s * (3 * ht' + J * log (2 * J) + C (finrank ℚ (K))) ≤ r * M :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right hsAux2 hMBound)
  have h4 : D' ≤ r * (|c'| * L) := by
    have : |c'| * L ≤ r * (|c'| * L) :=
      le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) hLBound.le) hR1
    linarith
  have hj : (r : ℝ) * (3 * (|c| + |c₁|) + |c'| + 1) ≤ j₁ * (η / 2) := by
    rw [div_le_iff₀ hη] at hj₁; linarith
  have h5 : (j₁ + 1) * (η / 2 * L) ≤ N * (η / 2 * L) :=
    mul_le_mul_of_nonneg_right hIndexBound17 (by positivity)
  have h6 : (r : ℝ) * (3 * (|c| + |c₁|) + |c'| + 1) * L ≤ j₁ * (η / 2) * L :=
    mul_le_mul_of_nonneg_right hj hLBound.le
  have h7 : (r : ℝ) * (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), |C s| + 1) ≤ r * L :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hEtaL : 0 ≤ η / 2 * L := by positivity
  rw [hM] at h3
  nlinarith

end ArithmeticResults
