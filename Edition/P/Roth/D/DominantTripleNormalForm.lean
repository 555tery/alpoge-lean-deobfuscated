/- Reading edition
Shows a dominant set of count six with linear polynomials consists of a real root and one
conjugate pair, and rewrites the dominant part as a real trigonometric normal form.
-/

import P.Roth.S.StableClassTrigCriteria
import P.Roth.D.DominantCountParity

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem dominant_triple_structure (hinj : Function.Injective β)
    (hq : hasNondegenerateBases β)
    (hClosed4 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus2 β : ℂ))
    (hDegreeBound5 : (Q i₀).natDegree = maximalDominantDegree β Q) (hj : j ∈ maximalModulusIndices β)
    (hjZero : β j ≠ (dominantModulus2 β : ℂ)) (hjSpec5 : (Q j).natDegree = maximalDominantDegree β Q)
    (he : 1 ≤ maximalDominantDegree β Q) (hD : dominantMultiplicitySum β Q = 6) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧ j ≠ i₀ ∧ j' ≠ i₀ ∧
      j' ≠ j ∧ maximalModulusIndices β = {i₀, j, j'} ∧ maximalDominantDegree β Q = 1 := by
  classical
  obtain ⟨hControl4, -⟩ :=
    dominantCount_lower_and_parity hinj hq hClosed4 hi₀ hDegreeBound5 hj hjZero hjSpec5
  have he1 : maximalDominantDegree β Q = 1 := by omega
  obtain ⟨j', hBetaConj, hQConj⟩ := hClosed4 j
  have hji : j ≠ i₀ := fun h => hjZero (h ▸ hi₀)
  have hjPrimeNeI : j' ≠ i₀ := by
    intro h
    apply hjZero
    have h2 := congrArg (starRingEnd ℂ) (hBetaConj.symm.trans (congrArg β h))
    rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
    exact h2
  have hjPrimeNeJ : j' ≠ j := fun h =>
    conj_ne_self_of_dominant_ne hinj hq hi₀ hj hji (by rw [← hBetaConj, h])
  have hDominant : j' ∈ maximalModulusIndices β := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hBetaConj, Complex.norm_conj]
    exact (Finset.mem_filter.1 hj).2
  have hiZeroDominant := mem_dominantIndices_of_eq hi₀
  have hDegBound : (Q j').natDegree = (Q j).natDegree := by
    rw [hQConj, natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hsub : ({i₀, j, j'} : Finset (Fin s)) ⊆ maximalModulusIndices β := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [hiZeroDominant, hj, hDominant]
  have hsum : ∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), ((Q i).natDegree + 1) = 6 := by
    rw [Finset.sum_insert (by simp [hji.symm, hjPrimeNeI.symm]), Finset.sum_pair hjPrimeNeJ.symm, hDegBound]
    omega
  have heq : maximalModulusIndices β = {i₀, j, j'} := by
    refine (Finset.Subset.antisymm hsub fun i hi => ?_).symm
    by_contra hiS
    have h1 : ∑ t ∈ insert i ({i₀, j, j'} : Finset (Fin s)), ((Q t).natDegree + 1) ≤
        dominantMultiplicitySum β Q := Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)
    rw [Finset.sum_insert hiS, hsum, hD] at h1
    omega
  exact ⟨j', hBetaConj, hQConj, hji, hjPrimeNeI, hjPrimeNeJ, heq, he1⟩

theorem re_sum_conj_triple {i₀ j j' : Fin s} (hji : j ≠ i₀) (hjPrimeNeI : j' ≠ i₀) (hjPrimeNeJ : j' ≠ j)
    (T : Fin s → ℂ) (hT : T j' = starRingEnd ℂ (T j)) :
    (∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), T i).re = (T i₀).re + 2 * (T j).re := by
  rw [Finset.sum_insert (by simp [hji.symm, hjPrimeNeI.symm]), Finset.sum_pair hjPrimeNeJ.symm, hT,
    Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

theorem eval_eq_of_nat_degree_le_one {P : ℂ[X]} (hP : P.natDegree ≤ 1) (y : ℂ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]

theorem dominantPart_triple_formula {i₀ j j' : Fin s} (hρ : dominantModulus2 β ≠ 0)
    (hi₀ : β i₀ = (dominantModulus2 β : ℂ)) (hBetaConj : β j' = starRingEnd ℂ (β j))
    (hQConj : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (hjPrimeNeI : j' ≠ i₀) (hjPrimeNeJ : j' ≠ j)
    (hdom : maximalModulusIndices β = {i₀, j, j'}) (h₀ : (Q i₀).natDegree ≤ 1)
    (hj1 : (Q j).natDegree ≤ 1) (x : ℝ) (m : ℕ) :
    realDominantPart β Q x m = dominantModulus2 β ^ m *
      (x * (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus2 β) ^ m).re) +
        (((Q i₀).coeff 0).re + 2 * ((Q j).coeff 0 * (β j / dominantModulus2 β) ^ m).re)) := by
  set ρ := dominantModulus2 β with hRhoDef
  have hCoe : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have hBetaAux20 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ hCoe]
  have hMapBound2 : ((Q j).map (starRingEnd ℂ)).natDegree ≤ 1 := by
    rwa [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hConjCoeffPow : (Q j').eval (x : ℂ) * β j' ^ m =
      starRingEnd ℂ ((Q j).eval (x : ℂ) * β j ^ m) := by
    rw [hQConj, hBetaConj, eval_eq_of_nat_degree_le_one hMapBound2, eval_eq_of_nat_degree_le_one hj1, coeff_map,
      coeff_map]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]
  unfold realDominantPart
  rw [hdom]
  refine (re_sum_conj_triple hji hjPrimeNeI hjPrimeNeJ (fun i => (Q i).eval (x : ℂ) * β i ^ m) hConjCoeffPow).trans ?_
  simp only [hi₀, hBetaAux20, eval_eq_of_nat_degree_le_one h₀, eval_eq_of_nat_degree_le_one hj1, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem dominantLead_triple_formula {i₀ j j' : Fin s} (hρ : dominantModulus2 β ≠ 0)
    (hi₀ : β i₀ = (dominantModulus2 β : ℂ)) (hBetaConj : β j' = starRingEnd ℂ (β j))
    (hQConj : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (hjPrimeNeI : j' ≠ i₀) (hjPrimeNeJ : j' ≠ j)
    (hdom : maximalModulusIndices β = {i₀, j, j'}) (he1 : maximalDominantDegree β Q = 1) (m : ℕ) :
    dominantLead2 β Q m = dominantModulus2 β ^ m *
      (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus2 β) ^ m).re) := by
  set ρ := dominantModulus2 β with hRhoDef
  have hCoe : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have hBetaAux20 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ hCoe]
  have hConjCoeffPow : (Q j').coeff 1 * β j' ^ m = starRingEnd ℂ ((Q j).coeff 1 * β j ^ m) := by
    rw [hQConj, hBetaConj, coeff_map, map_mul, map_pow]
  unfold dominantLead2
  rw [hdom, he1]
  refine (re_sum_conj_triple hji hjPrimeNeI hjPrimeNeJ (fun i => (Q i).coeff 1 * β i ^ m) hConjCoeffPow).trans ?_
  simp only [hi₀, hBetaAux20, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem critical_class_normal_form (hinj : Function.Injective β) (hq : hasNondegenerateBases β)
    (hClosed4 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus2 β : ℂ))
    (hDegreeBound5 : (Q i₀).natDegree = maximalDominantDegree β Q) (hj : j ∈ maximalModulusIndices β)
    (hjZero : β j ≠ (dominantModulus2 β : ℂ)) (hjSpec5 : (Q j).natDegree = maximalDominantDegree β Q)
    (he : 1 ≤ maximalDominantDegree β Q) (hD : dominantMultiplicitySum β Q = 6)
    (hRoot6 : ¬IsCriticalClass2 7 β Q) (hst : ¬IsStableClass2 β Q) (hLogD : ¬IsOscillatingClass2 β Q) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧
      Q i₀ = (Q i₀).map (starRingEnd ℂ) ∧ (Q j).coeff 1 ≠ 0 ∧
      ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ ∧ ‖β j / dominantModulus2 β‖ = 1 ∧
      (∀ n : ℕ, 0 < n → (β j / dominantModulus2 β) ^ n ≠ 1) ∧
      ∀ (A : ℝ) (z c : ℂ), A = ((Q i₀).coeff 1).re →
        z = -2 * starRingEnd ℂ ((Q j).coeff 1) / A → c = (Q j).coeff 0 * z →
        ‖z‖ = 1 ∧ 0 < A ∧
        ((((Q i₀).coeff 0).re + 2 * c.re < 0) ∨
          (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ 7 * A ≤ |-2 * c.im|)) ∧
        ∀ (x : ℝ) (m : ℕ), realDominantPart β Q x m = dominantModulus2 β ^ m *
          ((A * x + -2 * c.re) * (1 - ((β j / dominantModulus2 β) ^ m / z).re) +
            -2 * c.im * ((β j / dominantModulus2 β) ^ m / z).im +
              (((Q i₀).coeff 0).re + 2 * c.re)) := by
  classical
  obtain ⟨j', hBetaConj, hQConj, hji, hjPrimeNeI, hjPrimeNeJ, hdom, he1⟩ :=
    dominant_triple_structure hinj hq hClosed4 hi₀ hDegreeBound5 hj hjZero hjSpec5 he hD
  have hRhoPos : dominantModulus2 β ≠ 0 := fun h => hq.1 i₀ (by rw [hi₀, h, Complex.ofReal_zero])
  have hRhoPos2 : 0 < dominantModulus2 β := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hRhoPos)
  have hIdentity12 := dominantPart_triple_formula hRhoPos hi₀ hBetaConj hQConj hji hjPrimeNeI hjPrimeNeJ hdom
    (hDegreeBound5.trans he1).le (hjSpec5.trans he1).le
  have hlead := dominantLead_triple_formula hRhoPos hi₀ hBetaConj hQConj hji hjPrimeNeI hjPrimeNeJ hdom he1
  set ρ := dominantModulus2 β with hRhoDef
  set l := β j / (ρ : ℂ) with hl
  obtain ⟨i', hConjRoot, hConjPoly⟩ := hClosed4 i₀
  have hi' : i' = i₀ := hinj (by rw [hConjRoot, hi₀, Complex.conj_ofReal])
  have hNormProd : Q i₀ = (Q i₀).map (starRingEnd ℂ) := by rw [← hConjPoly, hi']
  have hb1 : (Q j).coeff 1 ≠ 0 := by
    have hjAux3 : (Q j).natDegree = 1 := hjSpec5.trans he1
    have hCoeffNe10 : Q j ≠ 0 := fun h => by simp [h] at hjAux3
    have h1 := leadingCoeff_ne_zero.mpr hCoeffNe10
    rwa [leadingCoeff, hjAux3] at h1
  have hLamBound2 : ‖l‖ = 1 := by
    rw [hl, norm_div, (Finset.mem_filter.1 hj).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hRhoPos2, div_self hRhoPos]
  have hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1 := by
    intro n hn
    rw [hl, ← hi₀]
    exact hq.2 j i₀ hji n hn
  have hnl : ∀ m : ℕ, 0 ≤ ((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * l ^ m).re := by
    intro m
    have h1 : 0 ≤ dominantLead2 β Q m := not_lt.mp fun h => hLogD ⟨m, h⟩
    rw [hlead m] at h1
    exact (mul_nonneg_iff_of_pos_left (pow_pos hRhoPos2 m)).mp h1
  have hA : ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
    refine le_antisymm ?_ (two_norm_le_of_nonneg_rotation hLamBound2 hlr hnl)
    by_contra hlt
    obtain ⟨X, hX⟩ := eventually_nonneg_of_strict (b₀ := (Q j).coeff 0)
      (a₀ := ((Q i₀).coeff 0).re) hLamBound2 (not_le.mp hlt)
    exact hst ⟨X, fun x hx m => by
      rw [hIdentity12 x m]
      exact mul_nonneg (pow_nonneg hRhoPos2.le m) (hX x hx m)⟩
  refine ⟨j', hBetaConj, hQConj, hNormProd, hb1, hA, hLamBound2, hlr, fun A z c hADef hz hc => ?_⟩
  have hOneLe12 : ‖(Q j).coeff 1‖ = A / 2 := by rw [hADef, hA]; ring
  have hAPos : 0 < A := by
    rw [hADef, hA]
    exact mul_pos two_pos (norm_pos_iff.mpr hb1)
  have hCeilBound3 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAPos.ne'
  have h2n : ‖(-2 : ℂ)‖ = 2 := by simp
  have hLt : ‖z‖ = 1 := by
    rw [hz, norm_div, norm_mul, h2n, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hAPos, hOneLe12]
    field_simp
  have hZero : z ≠ 0 := fun h => by rw [h, norm_zero] at hLt; exact zero_ne_one hLt
  have hbSq : (Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1) = (((A / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', hOneLe12, Complex.ofReal_pow]
  have hCoeffAux18 : (Q j).coeff 1 * z = ((-(A / 2) : ℝ) : ℂ) := by
    calc (Q j).coeff 1 * z = -2 * ((Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1)) / A := by
          rw [hz]; ring
      _ = -2 * (((A / 2) ^ 2 : ℝ) : ℂ) / A := by rw [hbSq]
      _ = ((-(A / 2) : ℝ) : ℂ) := by
          rw [div_eq_iff hCeilBound3]
          push_cast
          ring
  have hKey6 : ∀ (x : ℝ) (m : ℕ), realDominantPart β Q x m = ρ ^ m *
      ((A * x + -2 * c.re) * (1 - (l ^ m / z).re) + -2 * c.im * (l ^ m / z).im +
        (((Q i₀).coeff 0).re + 2 * c.re)) := by
    intro x m
    have e1 : (Q j).coeff 1 * l ^ m = ((Q j).coeff 1 * z) * (l ^ m / z) := by field_simp
    have e0 : (Q j).coeff 0 * l ^ m = ((Q j).coeff 0 * z) * (l ^ m / z) := by field_simp
    rw [hIdentity12 x m, e1, e0, hCoeffAux18, ← hc, Complex.re_ofReal_mul, Complex.mul_re, ← hADef]
    ring
  have hw : ∀ m : ℕ, ‖l ^ m / z‖ = 1 := fun m => by
    rw [norm_div, norm_pow, hLamBound2, one_pow, hLt, div_one]
  have hstab : ¬(0 < ((Q i₀).coeff 0).re + 2 * c.re ∨
      (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ -2 * c.im = 0)) := by
    intro hg
    obtain ⟨X, hX⟩ := eventually_nonneg_trig_form (C := -2 * c.re) hAPos hg
    refine hst ⟨X, fun x hx m => ?_⟩
    have hw0 : l ^ m / z ≠ 0 := fun h => by
      have := hw m
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hcos := Complex.cos_arg hw0
    have hsAux5 := Complex.sin_arg (l ^ m / z)
    rw [hw m, div_one] at hcos hsAux5
    rw [hKey6 x m]
    refine mul_nonneg (pow_nonneg hRhoPos2.le m) ?_
    have h1 := hX x hx (Complex.arg (l ^ m / z))
    rwa [hcos, hsAux5] at h1
  refine ⟨hLt, hAPos, ?_, hKey6⟩
  rcases lt_trichotomy (((Q i₀).coeff 0).re + 2 * c.re) 0 with hg | hg | hg
  · exact Or.inl hg
  · refine Or.inr ⟨hg, not_lt.mp fun h7 => ?_⟩
    rcases eq_or_ne (-2 * c.im) 0 with hB | hB
    · exact hstab (Or.inr ⟨hg, hB⟩)
    · exact hRoot6 ⟨l, z, A, -2 * c.im, -2 * c.re, hLamBound2, hLt, hAPos, abs_pos.mpr hB, h7,
        fun x m => by rw [hKey6 x m, hg, add_zero]⟩
  · exact absurd (Or.inl hg) hstab

end ArithmeticCore.Roth2.Positivity2
