/- Reading edition
Combines archimedean approximation with coefficient truncation to construct bounded Taylor
data and proves truncated invertibility of sheared substitutions with higher-order
corrections.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.F.FractionalIdealLatticeApproximation

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

section RingSections
variable {R : Type} [CommRing R] {r : ℕ}

private lemma coeff_add_eq (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma coeff_zero_eq (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

private lemma aeval_linear_preserves_congr_zero {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : congrBelowDegree m p 0) :
    congrBelowDegree m (aeval f p) 0 := by
  intro ν hν
  simp only [coeff_zero_eq]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hMLeDeg : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [coeff_zero_eq] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]

private lemma sub_shear_isHomogeneous (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma add_shear_isHomogeneous (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma aeval_sub_shear_add_shear (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def mapTruncatedCoeffs (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma coeff_mapTruncatedCoeffs (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (mapTruncatedCoeffs g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [mapTruncatedCoeffs, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma totalDegree_mapTruncatedCoeffs_lt (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (mapTruncatedCoeffs g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end RingSections

section NumberFields2
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma ideal_approximation_constant_pos2 : 0 < idealApproximationConstant F := by
  unfold idealApproximationConstant
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma infinite_place_le_house16 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma house_le_of_forall_infinite_place (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma exists_coset_mixed_approximation (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ idealApproximationConstant F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hVMem, hNormLe40⟩ :=
    fractional_ideal_approximation F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hVMem
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := hNormLe40 w
  rwa [he] at h

private lemma place_bound_of_house_bound {γ : 𝓞 F} {β : ℝ} (hβ : idealApproximationConstant F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : idealApproximationConstant F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (infinite_place_le_house16 w _) ideal_approximation_constant_pos2.le).trans hβ

private lemma exists_add_mul_house_le_exp (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : idealApproximationConstant F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := exists_coset_mixed_approximation γ hγ c 0
  refine ⟨t, house_le_of_forall_infinite_place _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (place_bound_of_house_bound hβ w)

private lemma exists_coset_place_bounds (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : idealApproximationConstant F * house (γ : F) ≤ Real.exp β) (hBetaLeA : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := exists_coset_mixed_approximation γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have hNormLe40 : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((place_bound_of_house_bound hβ w).trans (Real.exp_le_exp.mpr hBetaLeA))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith

end NumberFields2

theorem exists_bounded_taylor_shear_data : boundedShearExistenceStatement := by
  intro F _ _ r m s i₁ i₂ γ β A hm hPowNeZero hγ hAux2 hLin hβ hBetaLeA
  choose a₀ P₀ hP₀ using hLin
  choose τ hτ using exists_add_mul_house_le_exp γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := exists_coset_place_bounds γ hγ hβ hBetaLeA (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    taylorExpansion s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else mapTruncatedCoeffs (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => mapTruncatedCoeffs (g i) m (fun c => -τ c)
  have hVanishQ : ∀ i, congrBelowDegree 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, coeff_zero_eq]
  have hg2 : ∀ i, congrBelowDegree 2 (g i) 0 := fun i => aeval_linear_preserves_congr_zero L' (add_shear_isHomogeneous i₁ a) (hVanishQ i)
  have hEvalG : ∀ i, aeval L (g i) = q i := fun i => aeval_sub_shear_add_shear i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → congrBelowDegree m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, coeff_mapTruncatedCoeffs,
      coeff_zero_eq]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have hAHZero : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := hAHZero
            houseBound4 := ?_
            placeBounds := ?_
            hVanishDeg := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i hI2
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, hI2, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ hPowNeZero.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, totalDegree_mapTruncatedCoeffs_lt _ (by omega) _⟩
      rw [coeff_mapTruncatedCoeffs]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, coeff_mapTruncatedCoeffs]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := hAux2 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := aeval_linear_preserves_congr_zero L (sub_shear_isHomogeneous i₁ a) (hD i hi)
    have hDiffEq : shearedCoordinate2 i₁ a h i = taylorExpansion s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : shearedCoordinate2 i₁ a h i = L i + aeval L (h i) := by
        simp [shearedCoordinate2, L]
      rw [e1, map_sub, map_sub, hEvalG, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : taylorExpansion s (P₀ i + P') = taylorExpansion s (P₀ i) + taylorExpansion s P' := by
      simp [taylorExpansion, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [coeff_zero_eq] at h0
    rw [e2, hDiffEq, coeff_sub, coeff_add_eq, coeff_add_eq, hP' ν hν, h0, sub_zero]

theorem bounded_taylor_shear_data : boundedShearExistenceStatement := exists_bounded_taylor_shear_data

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def orderIdeal2 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma mem_vanishingIdeal_iff4 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ orderIdeal2 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma congr_iff_sub_mem_vanishingIdeal {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    congrBelowDegree m p q ↔ p - q ∈ orderIdeal2 R r m := by
  simp only [congrBelowDegree, mem_vanishingIdeal_iff4, coeff_sub, sub_eq_zero]

private lemma vanishingIdeal_antitone {k l : ℕ} (hKLeL3 : k ≤ l) : orderIdeal2 R r l ≤ orderIdeal2 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ hKLeL3)

private lemma mem_vanishingIdeal_zero (p : MvPolynomial (Fin r) R) : p ∈ orderIdeal2 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma mul_mem_vanishingIdeal_add {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ orderIdeal2 R r k) (hq : q ∈ orderIdeal2 R r l) : p * q ∈ orderIdeal2 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma X_mem_vanishingIdeal_one (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ orderIdeal2 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constant_coeff_eq_zero_of_mem_order_ideal {p : MvPolynomial (Fin r) R} (hp : p ∈ orderIdeal2 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma pow_mem_vanishingIdeal_mul {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ orderIdeal2 R r k)
    (n : ℕ) : p ^ n ∈ orderIdeal2 R r (n * k) := by
  induction n with
  | zero => simpa using mem_vanishingIdeal_zero (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_vanishingIdeal_add ih hp

private lemma prod_pow_mem_vanishingIdeal_sum {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ orderIdeal2 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_vanishingIdeal_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := pow_mem_vanishingIdeal_mul (hA j) (d j)
    rw [mul_one] at h
    exact mul_mem_vanishingIdeal_add h ih

private lemma bind_mem_vanishingIdeal {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ orderIdeal2 R r k) : bind₁ A p ∈ orderIdeal2 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (vanishingIdeal_antitone ?_ (prod_pow_mem_vanishingIdeal_sum hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma pow_sub_pow_mem_vanishingIdeal_succ {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ orderIdeal2 R r 1) (hx : x ∈ orderIdeal2 R r 1) (hax : a - x ∈ orderIdeal2 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ orderIdeal2 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (vanishingIdeal_antitone ?_ (mul_mem_vanishingIdeal_add hax (pow_mem_vanishingIdeal_mul ha n)))
      (vanishingIdeal_antitone ?_ (mul_mem_vanishingIdeal_add hx ih)) <;> omega

private lemma prod_pow_sub_mem_vanishingIdeal_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ orderIdeal2 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := pow_sub_pow_mem_vanishingIdeal_succ (hA j) (X_mem_vanishingIdeal_one j) (hLinearPart j) (d j)
    have h2 := pow_mem_vanishingIdeal_mul (X_mem_vanishingIdeal_one (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (vanishingIdeal_antitone ?_ (mul_mem_vanishingIdeal_add h1 (prod_pow_mem_vanishingIdeal_sum hA s d)))
      (vanishingIdeal_antitone ?_ (mul_mem_vanishingIdeal_add h2 ih)) <;> omega

private lemma bind_sub_mem_vanishingIdeal_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ orderIdeal2 R r k) :
    bind₁ A p - p ∈ orderIdeal2 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (vanishingIdeal_antitone ?_ (prod_pow_sub_mem_vanishingIdeal_succ hA hLinearPart _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma bind_sub_bind_mem_ideal {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def idSubSubstitution (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma substitutionDefect_apply (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    idSubSubstitution A p = p - bind₁ A p := rfl

private lemma defect_pow_mem_vanishingIdeal_add {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ orderIdeal2 R r k) (n : ℕ) :
    (idSubSubstitution A ^ n) p ∈ orderIdeal2 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, substitutionDefect_apply, ← neg_sub, ← add_assoc]
    exact neg_mem (bind_sub_mem_vanishingIdeal_succ hA hLinearPart ih)

private def coordinateLift (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, idSubSubstitution A ^ n) (X i)

private lemma truncatedInverse_mem_vanishingIdeal {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) (m : ℕ)
    (i : Fin r) : coordinateLift A m i ∈ orderIdeal2 R r 1 := by
  rw [coordinateLift, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    vanishingIdeal_antitone (by omega) (defect_pow_mem_vanishingIdeal_add hA hLinearPart (X_mem_vanishingIdeal_one i) n)

private lemma bind_truncatedInverse_sub_X_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (coordinateLift A m i) - X i ∈ orderIdeal2 R r m := by
  have key := mul_neg_geom_sum (idSubSubstitution A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - idSubSubstitution A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [coordinateLift, h, sub_sub_cancel_left]
  simpa using neg_mem (defect_pow_mem_vanishingIdeal_add hA hLinearPart (mem_vanishingIdeal_zero (X i)) m)

private lemma bind_bind_truncatedInverse_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (coordinateLift A m) y) - y ∈ orderIdeal2 R r m := by
  have h := bind_sub_bind_mem_ideal (A := fun i => bind₁ A (coordinateLift A m i)) (B := X)
    (bind_truncatedInverse_sub_X_mem hA hLinearPart m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma mem_vanishingIdeal_of_bind_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ orderIdeal2 R r m) : x ∈ orderIdeal2 R r m := by
  suffices ∀ k ≤ m, x ∈ orderIdeal2 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => mem_vanishingIdeal_zero x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (vanishingIdeal_antitone hk hx)
      (bind_sub_mem_vanishingIdeal_succ hA hLinearPart (ih (by omega)))

private lemma truncatedInverse_bind_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (coordinateLift A m) (bind₁ A y) - y ∈ orderIdeal2 R r m := by
  refine mem_vanishingIdeal_of_bind_mem hA hLinearPart ?_
  rw [map_sub]
  exact bind_bind_truncatedInverse_sub_mem hA hLinearPart m (bind₁ A y)

private def coordinateShear3 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma bind_shear_bind_neg_shear {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (coordinateShear3 i₁ a) (bind₁ (coordinateShear3 i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (coordinateShear3 i₁ a) (coordinateShear3 i₁ (-a) i)) = X := by
    funext i
    simp only [coordinateShear3, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma shear_mem_vanishingIdeal_one (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    coordinateShear3 i₁ a j ∈ orderIdeal2 R r 1 :=
  Ideal.sub_mem _ (X_mem_vanishingIdeal_one j) (Ideal.mul_mem_left _ _ (X_mem_vanishingIdeal_one i₁))

private lemma aeval_sheared_eq_bind_bind (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (shearedCoordinate2 i₁ a h) η = bind₁ (coordinateShear3 i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem exists_truncated_shear_inverse : shearInverseStatement := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ orderIdeal2 R r 2 := fun i => by simpa using congr_iff_sub_mem_vanishingIdeal.1 (hh i)
  have hFSub : ∀ i, F i - X i ∈ orderIdeal2 R r 2 := fun i => by simpa [hF] using h2 i
  have hFMem : ∀ i, F i ∈ orderIdeal2 R r 1 := fun i =>
    Ideal.add_mem _ (X_mem_vanishingIdeal_one i) (vanishingIdeal_antitone (by omega) (h2 i))
  have hΨ := truncatedInverse_mem_vanishingIdeal hFMem hFSub m
  refine ⟨fun i => bind₁ (coordinateLift F m) (coordinateShear3 i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constant_coeff_eq_zero_of_mem_order_ideal (bind_mem_vanishingIdeal hΨ (shear_mem_vanishingIdeal_one i₁ (-a) i))
  · exact constant_coeff_eq_zero_of_mem_order_ideal (bind_mem_vanishingIdeal (shear_mem_vanishingIdeal_one i₁ a) (hFMem i))
  · have e := bind_shear_bind_neg_shear (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [congr_iff_sub_mem_vanishingIdeal, aeval_sheared_eq_bind_bind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact truncatedInverse_bind_sub_mem hFMem hFSub m η
  · have key := bind_mem_vanishingIdeal (shear_mem_vanishingIdeal_one i₁ a)
      (bind_bind_truncatedInverse_sub_mem hFMem hFSub m (bind₁ (coordinateShear3 i₁ (-a)) η))
    rw [map_sub, bind_shear_bind_neg_shear ha] at key
    rw [congr_iff_sub_mem_vanishingIdeal, aeval_sheared_eq_bind_bind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end ArithmeticCore.NumberFields

end
