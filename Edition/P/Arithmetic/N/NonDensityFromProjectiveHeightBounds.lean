/- Reading edition
Uses homogeneous polynomial representatives and a bound on the exceptional-place sum to
deduce non-density when all exceptional places lie in a fixed finite set.
-/

import P.Arithmetic.H.HeightBoundReductionChain

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.HeightToNonDensity

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def homogenizeAtFirstCoord {n : ℕ} (D : ℕ) (A : MvPolynomial (Fin (n + 1)) k) : MvPolynomial (Fin (n + 1)) k :=
  ∑ j ∈ Finset.range (D + 1), X 0 ^ (D - j) * homogeneousComponent j A

theorem homogenize_to_degree_is_homogeneous3 {n : ℕ} (D : ℕ) (A : MvPolynomial (Fin (n + 1)) k) :
    (homogenizeAtFirstCoord D A).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro j hj
  have hj : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (n + 1)) (D - j)).mul
    (homogeneousComponent_isHomogeneous j A)
  rwa [Nat.sub_add_cancel hj] at h

theorem aeval_homogenize_at_zero_coord_one {n : ℕ} (x : Fin (n + 1) → K) (hx : x 0 = 1) {D : ℕ}
    (A : MvPolynomial (Fin (n + 1)) k) (hD : A.totalDegree ≤ D) : aeval x (homogenizeAtFirstCoord D A) = aeval x A := by
  have hsum : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j A = A := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hD))
      (fun j _ hj => homogeneousComponent_eq_zero j A (by simp at hj; omega))]
    exact sum_homogeneousComponent A
  conv_rhs => rw [← hsum]
  simp [homogenizeAtFirstCoord, map_sum, hx]

theorem exists_aeval_eq_aeval_mul (Y : ImportedModel k K) (z : K) : ∃ a b : MvPolynomial (Fin (Y.M + 1)) k,
    aeval Y.x b ≠ 0 ∧ aeval Y.x a = aeval Y.x b * z := by
  have hz : z ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.auxProof ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  by_cases hb : aeval Y.x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, (mul_div_cancel₀ _ hb).symm⟩

theorem exists_dual_of_linearIndependent {p : ℕ} (Y : ImportedModel k K) (f : Fin (p + 1) → K) :
    ∃ (e : ℕ) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k) (c : K), c ≠ 0 ∧
      ∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i := by
  choose a b hb hab using fun i => exists_aeval_eq_aeval_mul Y (f i)
  let A : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun i => a i * ∏ j ∈ Finset.univ.erase i, b j
  have hA : ∀ i, aeval Y.x (A i) = (∏ j, aeval Y.x (b j)) * f i := by
    intro i
    simp only [A, map_mul, map_prod, hab, ← Finset.mul_prod_erase _ (fun j => aeval Y.x (b j))
      (Finset.mem_univ i)]
    ring
  refine ⟨Finset.univ.sup fun i => (A i).totalDegree, fun i => homogenizeAtFirstCoord _ (A i), ∏ j, aeval Y.x (b j),
    Finset.prod_ne_zero_iff.mpr fun j _ => hb j, fun i => ⟨homogenize_to_degree_is_homogeneous3 _ _, ?_⟩⟩
  rw [aeval_homogenize_at_zero_coord_one Y.x Y.x_zero _ (Finset.le_sup (f := fun i => (A i).totalDegree) (Finset.mem_univ i)), hA]

def homogeneousSubstitution6 {n : ℕ} (μ : Polynomial k) (U V : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial (Fin (n + 1)) k :=
  ∑ i ∈ Finset.range (μ.natDegree + 1), C (μ.coeff i) * U ^ i * V ^ (μ.natDegree - i)

theorem homogeneous_substitution_is_homogeneous {n e : ℕ} (μ : Polynomial k) {U V : MvPolynomial (Fin (n + 1)) k}
    (hU : U.IsHomogeneous e) (hV : V.IsHomogeneous e) :
    (homogeneousSubstitution6 μ U V).IsHomogeneous (e * μ.natDegree) := by
  apply IsHomogeneous.sum
  intro i hi
  have hi : i ≤ μ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((isHomogeneous_C _ (μ.coeff i)).mul (hU.pow i)).mul (hV.pow (μ.natDegree - i))
  rwa [zero_add, ← mul_add, Nat.add_sub_cancel' hi] at h

theorem aeval_homogeneous_substitution2 {n : ℕ} {A : Type} [Field A] [Algebra k A] (z : Fin (n + 1) → A) (μ : Polynomial k)
    (U V : MvPolynomial (Fin (n + 1)) k) (hV : aeval z V ≠ 0) :
    aeval z (homogeneousSubstitution6 μ U V) = aeval z V ^ μ.natDegree * Polynomial.aeval (aeval z U / aeval z V) μ := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [homogeneousSubstitution6, map_sum, map_mul, map_pow, aeval_C]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ μ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hPowBound8 : aeval z V ^ μ.natDegree = aeval z V ^ (μ.natDegree - i) * aeval z V ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hPowBound8, Algebra.smul_def, div_pow]
  field_simp

theorem exceptional_log_sum_le_finset_sum {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (Y.M + 1) → F) (S : Finset (FinitePlace F)) (h : ∀ w, Δ.IsExceptionalPlace y w → w ∈ S) :
    Δ.exceptionalPlaceLogSum y ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  classical
  unfold WeightedEquationSystem.exceptionalPlaceLogSum
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := S.filter (Δ.IsExceptionalPlace y))
    fun {w} _ => ⟨fun hb => Finset.mem_filter.mpr ⟨h w hb, hb⟩, fun hw => (Finset.mem_filter.mp hw).2⟩]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => Real.log_natCast_nonneg _

end ArithmeticCore.ImportedLogarithmicSpecialAck.HeightToNonDensity

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open HeightToNonDensity

theorem non_density_of_projective_height_bound : HeightToNonDensityStep := by
  intro hFiniteFibre k K _ _ _ _ Y Δ p m τ f hf F _ _ _ S
  obtain ⟨hp, ⟨hOmega2, g, hg, hGenusLe⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have hfNeZero2 : f 0 ≠ 0 := by
    rintro h
    apply hOmega2
    simp [power2, h]
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD2 k p τ : PluriForm2 k K p m) ≠ 0 := by
    rintro h
    apply hOmega2
    simp [power2, h]
  have hfEq : f j = g i₀ * f 0 := by
    have h := hGenusLe i₀
    simp only [power2, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := exists_dual_of_linearIndependent Y f
  obtain ⟨G, hRelation3, hG, hGAtX, hC⟩ := hFiniteFibre k K Y Δ p m e τ f q c hf hq 1 one_pos
  obtain ⟨C, hC⟩ := hC (finrank ℚ F)
  let B : ℝ := (1 + 1) * m * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
    C * (1 + Real.log |(discr F : ℝ)|)
  let T := (finite_setOfPred_logHeight₁_le F B).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, homogeneousSubstitution6 (minpoly k a) (q j) (q 0),
    hRelation3 + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => homogeneous_substitution_is_homogeneous _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc hfNeZero2
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hGAtX h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [aeval_homogeneous_substitution2 Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := (Algebra.IsIntegral.isIntegral (R := ℚ) a).tower_top
    have hDivBound : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, hfEq]
      field_simp
    rw [hDivBound] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy hBadCard
    by_contra hNonzero
    simp only [map_mul, map_prod] at hNonzero
    have hyEq3 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hNonzero)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hNonzero)
    have hProdBound := right_ne_zero_of_mul hNonzero
    let a := aeval y (q j) / aeval y (q 0)
    have hHeightBound4 : Height.logHeight₁ a ≤ B := by
      have hsub : (fun i => aeval y (q i)) ∘ ![j, 0] = ![aeval y (q j), aeval y (q 0)] := by
        ext i
        fin_cases i <;> rfl
      have h1 := Height.logHeight_comp_le ![j, 0] fun i => aeval y (q i)
      rw [hsub, ← Height.logHeight₁_div_eq_logHeight] at h1
      have h2 := hC F rfl y hy hyEq3
      have h3 := exceptional_log_sum_le_finset_sum Δ y S hBadCard
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (1 + 1) * m)
      simp only [B]
      linarith
    have ha : a ∈ T := (Set.Finite.mem_toFinset _).mpr hHeightBound4
    apply Finset.prod_ne_zero_iff.mp hProdBound a ha
    rw [aeval_homogeneous_substitution2 y _ _ _ h0, minpoly.aeval, mul_zero]

end ArithmeticCore.ImportedLogarithmicSpecialAck
