/- Reading edition
Proves that a ten-variable point admits generic coordinates with bounded degree and
height. It uses partial derivative estimates, explicit power inequalities and shear
coordinate changes, descending one index at a time.
-/

import Mathlib
import P.AdditionalResults.E.EliminationFrameworkDefinitions
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E

namespace DecicPolynomials

open MvPolynomial CyclicIsogenyBounds.G

section Deriv

variable {n : ℕ}

theorem add_single_mem_support_of_pderiv {j : Fin n} {g : MvPolynomial (Fin n) ℤ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (pderiv j g).support) : d + Finsupp.single j 1 ∈ g.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  rw [mem_support_iff]
  intro h
  apply hd
  rw [h, zero_mul]

theorem vars_pderiv_subset2 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).vars ⊆ g.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, hCoeffSpec⟩ := hi
  refine ⟨d + Finsupp.single j 1, add_single_mem_support_of_pderiv hd, ?_⟩
  rw [Finsupp.mem_support_iff] at hCoeffSpec ⊢
  rw [Finsupp.add_apply]
  omega

theorem sum_add_single4 (d : Fin n →₀ ℕ) (j : Fin n) (k : ℕ) :
    ((d + Finsupp.single j k).sum fun _ e => e) = (d.sum fun _ e => e) + k := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem totalDegree_pderiv_le_sub_one (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  refine Finset.sup_le fun d hd => ?_
  have h := le_totalDegree (add_single_mem_support_of_pderiv hd)
  rw [sum_add_single4] at h
  omega

theorem pderiv_preserves_leading_form {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : IsLeadingInVar j g)
    (h1 : 1 ≤ g.totalDegree) :
    IsLeadingInVar j (pderiv j g) ∧ (pderiv j g).totalDegree = g.totalDegree - 1 := by
  obtain ⟨hWitness, hc⟩ := hg
  have hc' : (pderiv j g).coeff (Finsupp.single j (g.totalDegree - 1)) ≠ 0 := by
    rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel h1]
    refine mul_ne_zero hc ?_
    rw [Finsupp.single_eq_same]
    omega
  have hPderivTotalDegree : (pderiv j g).totalDegree = g.totalDegree - 1 := by
    refine le_antisymm (totalDegree_pderiv_le_sub_one j g) ?_
    have h := le_totalDegree (mem_support_iff.mpr hc')
    rwa [Finsupp.sum_single_index rfl] at h
  refine ⟨⟨(vars_pderiv_subset2 j g).trans hWitness, ?_⟩, hPderivTotalDegree⟩
  rw [hPderivTotalDegree]
  exact hc'

theorem iterate_pderiv_leading_form {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : IsLeadingInVar j g) :
    ∀ k, k ≤ g.totalDegree →
      IsLeadingInVar j ((⇑(pderiv j))^[k] g) ∧ ((⇑(pderiv j))^[k] g).totalDegree = g.totalDegree - k
  | 0, _ => ⟨hg, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := iterate_pderiv_leading_form hg k (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := pderiv_preserves_leading_form h1 (by omega)
    exact ⟨h3, by omega⟩

theorem iterate_pderiv_norm_le (j : Fin n) (g : MvPolynomial (Fin n) ℤ) : ∀ k,
    mvPolynomialCoeffNorm ((⇑(pderiv j))^[k] g) ≤ g.totalDegree ^ k * mvPolynomialCoeffNorm g ∧
      ((⇑(pderiv j))^[k] g).totalDegree ≤ g.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := iterate_pderiv_norm_le j g k
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := polynomial_partial_derivative_bounds (Fin n) j ((⇑(pderiv j))^[k] g)
    refine ⟨h3.trans ?_, h4.trans h2⟩
    calc ((⇑(pderiv j))^[k] g).totalDegree * mvPolynomialCoeffNorm ((⇑(pderiv j))^[k] g)
        ≤ g.totalDegree * (g.totalDegree ^ k * mvPolynomialCoeffNorm g) := Nat.mul_le_mul h2 h1
      _ = g.totalDegree ^ (k + 1) * mvPolynomialCoeffNorm g := by ring

end Deriv

theorem twice_last_radius_le_twice_total (T : ℕ) (h : 2 ≤ T) : T + 1 + 1 ≤ 2 ^ T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  have := @Nat.lt_two_pow_self s
  rw [pow_succ]
  omega

theorem linear_log_le_sq (δ : ℕ) (hδ : 1024 ≤ δ) : 1024 ≤ δ ^ 20000 :=
  hδ.trans (Nat.le_self_pow (by norm_num) δ)

theorem power_tower_le_two_pow_bound (δ : ℕ) (hδ : 1024 ≤ δ) :
    (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000)) ≤
      2 ^ (δ ^ 50000) := by
  have hT := linear_log_le_sq δ hδ
  have h2 := twice_last_radius_le_twice_total (δ ^ 20000) (by omega)
  have hPowDouble : δ ^ 20000 * δ ^ 20000 = δ ^ 40000 := by rw [← pow_add]
  have h1 : δ ^ 20000 ≤ δ ^ 40000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 3 * δ ^ 40000 ≤ δ ^ 50000 :=
    calc 3 * δ ^ 40000 ≤ δ * δ ^ 40000 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (40000 + 1) := (pow_succ' δ 40000).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000))
      ≤ (2 ^ (δ ^ 20000)) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (2 ^ (δ ^ 20000)) ^ (δ ^ 20000)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _))
    _ = 2 ^ (δ ^ 20000 * δ ^ 20000 + (δ ^ 20000 + δ ^ 20000 * δ ^ 20000)) := by
        rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_pow_mul_pow_le_exp_bound (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ (δ ^ 50000) := by
  have hT := linear_log_le_sq δ hδ
  have h2 := twice_last_radius_le_twice_total (δ ^ 20000) (by omega)
  have e1 : δ ^ 20000 * δ = δ ^ (20000 + 1) := (pow_succ δ 20000).symm
  have h4 : δ ≤ δ ^ (20000 + 1) := Nat.le_self_pow (by norm_num) δ
  have h5 : 2 * δ ^ (20000 + 1) ≤ δ ^ 50000 :=
    calc 2 * δ ^ (20000 + 1) ≤ δ * δ ^ (20000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (20000 + 1 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ δ * (2 ^ (δ ^ 20000)) ^ δ :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
    _ = 2 ^ (δ + δ ^ 20000 * δ) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_pow_mul_le_exp_bound (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ (δ ^ 50000) := by
  have hT := linear_log_le_sq δ hδ
  have h2 := twice_last_radius_le_twice_total (δ ^ 20000) (by omega)
  have h5 : δ * δ ^ 20000 ≤ δ ^ 50000 :=
    calc δ * δ ^ 20000 = δ ^ (20000 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hTwoMulPowLe : 2 * δ ^ 20000 ≤ δ * δ ^ 20000 := Nat.mul_le_mul_right _ (by omega)
  have h7 : δ ≤ δ ^ 20000 := Nat.le_self_pow (by norm_num) δ
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ δ * 2 ^ (δ ^ 20000) := Nat.mul_le_mul le_rfl h2
    _ = 2 ^ (δ + δ ^ 20000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aeval_shear_inverse {F : Type} [Field F] (h1b : ShearPreservesBounds) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (fun i => aeval ξ (shearInverse2 j c i)) (bind₁ (shearMap j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have hf : (fun i => aeval (fun i => aeval ξ (shearInverse2 j c i)) (shearMap j c i)) = ξ := by
    funext i
    have e := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
    rw [bind₁_X_right] at e
    exact (aeval_bind₁ ξ (shearInverse2 j c) (shearMap j c i)).symm.trans (by rw [e, aeval_X])
  rw [hf]

theorem bind_isHomogeneous_one {σ : Type} (f : σ → MvPolynomial (Fin 10) ℤ) (φ : MvPolynomial σ ℤ)
    (hφ : φ.IsHomogeneous 1) (hf : ∀ i, (f i).IsHomogeneous 1) : (bind₁ f φ).IsHomogeneous 1 := by
  have h := hφ.eval₂ (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) f
    (fun r => by rw [algebraMap_eq]; exact isHomogeneous_C _ r) hf
  rw [one_mul] at h
  exact h

theorem shear_isHomogeneous_one (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (shearMap j c i).IsHomogeneous 1 := by
  unfold shearMap
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).add h
  · exact isHomogeneous_X ℤ i

theorem inverseShear_isHomogeneous_one (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (shearInverse2 j c i).IsHomogeneous 1 := by
  unfold shearInverse2
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).sub h
  · exact isHomogeneous_X ℤ i

theorem coeffNorm_X (i : Fin 10) : mvPolynomialCoeffNorm (X i : MvPolynomial (Fin 10) ℤ) = 1 := by
  rw [X, Bounds20.coeff_norm_monomial4]
  rfl

theorem generic_at_zero {F : Type} [Field F] [CharZero F] (δ : ℕ) (ξ : Fin 10 → F) :
    NoSmallRelations 0 δ ξ := by
  intro G hG hWitness _
  have hd : G.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    have hs0 : s = 0 := by
      ext i
      by_contra h
      have hi : i ∈ G.vars := (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.mpr h⟩
      have := hWitness hi
      simp [lowerIndexFinset] at this
    rw [hs0]
    simp
  have hG' := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : G.coeff 0 ≠ 0 := fun h => hG (by rw [hG', h, map_zero])
  rw [hG', aeval_C]
  simpa using hc

theorem exists_power_series_correction (hInverse6 : ShearMakesLeading) (h1b : ShearPreservesBounds) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (z δ : ℕ) (hz : z + 1 ≤ 10) (hδ : 1024 ≤ δ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (hS : IsEliminationSetup x (z + 1) δ ξ lam mu m) (hm : ∀ j : Fin 10, z + 1 ≤ j.val → mvPolynomialCoeffNorm (m j) ≤ 2 ^ δ)
    (hl : ∀ i, mvPolynomialCoeffNorm (lam i) ≤ 2 ^ δ ∧ mvPolynomialCoeffNorm (mu i) ≤ 2 ^ δ) (hng : ¬ NoSmallRelations (z + 1) δ ξ) :
    ∃ (baseHom2 : Fin 10 → F) (hLamBound8 mu' m' : Fin 10 → MvPolynomial (Fin 10) ℤ),
      IsEliminationSetup x z (δ ^ 50000) baseHom2 hLamBound8 mu' m' ∧
        (∀ j : Fin 10, z ≤ j.val → mvPolynomialCoeffNorm (m' j) ≤ 2 ^ (δ ^ 50000)) ∧
        ∀ i, mvPolynomialCoeffNorm (hLamBound8 i) ≤ 2 ^ (δ ^ 50000) ∧ mvPolynomialCoeffNorm (mu' i) ≤ 2 ^ (δ ^ 50000) := by
  classical
  obtain ⟨-, ⟨hlh, hLBound, hlm, hml⟩, hx, hAuxCondition, hFinalCondition⟩ := hS
  unfold NoSmallRelations at hng
  push_neg at hng
  obtain ⟨G, hGSpec, hGAux, ⟨hG3, hGCondition⟩, hGξ⟩ := hng
  have hT : degreeBound22 δ = δ ^ 20000 := by unfold degreeBound22; rfl
  rw [hT] at hG3 hGCondition
  have hDeltaBound := linear_log_le_sq δ hδ
  obtain ⟨zIndex, hj0⟩ : ∃ zIndex : Fin 10, zIndex.val = z := ⟨⟨z, by omega⟩, rfl⟩
  have hGVarsSubset : G.vars ⊆ indicesLe zIndex := by
    intro i hi
    have h := hGAux hi
    simp only [lowerIndexFinset, indicesLe, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [Fin.le_def]
    omega
  obtain ⟨c, hcb, -, -, hlead⟩ := hInverse6 10 zIndex G hGSpec hGVarsSubset ℚ 1 0 (Or.inl one_ne_zero)
  have hCBound : ∀ i, c i ≤ δ ^ 20000 + 1 := fun i => (hcb i).trans (by omega)
  have E := h1b 10 zIndex c (δ ^ 20000 + 1) hCBound
  obtain ⟨baseHom2, hCombinedEq⟩ : ∃ baseHom2 : Fin 10 → F, baseHom2 = fun i => aeval ξ (shearInverse2 zIndex c i) := ⟨_, rfl⟩
  have hEvalBindEq : ∀ P, aeval baseHom2 (bind₁ (shearMap zIndex c) P) = aeval ξ P := by
    intro P
    rw [hCombinedEq]
    exact aeval_shear_inverse h1b zIndex c _ hCBound ξ P
  set H := bind₁ (shearMap zIndex c) G with hHDef
  have hTotalDegreeEq : H.totalDegree = G.totalDegree := (E G).1
  have hHBound : mvPolynomialCoeffNorm H ≤ 2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000) :=
    (E G).2.2.1.trans (Nat.mul_le_mul hGCondition (Nat.pow_le_pow_right (by omega) hG3))
  have hEvalHZero : aeval baseHom2 H = 0 := by rw [hEvalBindEq]; exact hGξ
  have hTopDerivEvalNeZero : aeval baseHom2 ((⇑(pderiv zIndex))^[H.totalDegree] H) ≠ 0 := by
    obtain ⟨⟨-, hc⟩, hd⟩ := iterate_pderiv_leading_form hlead H.totalDegree le_rfl
    rw [Nat.sub_self] at hd
    rw [hd, Finsupp.single_zero] at hc
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, aeval_C]
    simpa using hc
  have hex : ∃ k, aeval baseHom2 ((⇑(pderiv zIndex))^[k] H) ≠ 0 := ⟨_, hTopDerivEvalNeZero⟩
  have hFindSpec := Nat.find_spec hex
  have hFindLe : Nat.find hex ≤ H.totalDegree := Nat.find_min' hex hTopDerivEvalNeZero
  have hFindNeZero : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hFindSpec
    exact hFindSpec hEvalHZero
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hNotDerivEvalNeZero : ¬ (aeval baseHom2 ((⇑(pderiv zIndex))^[k] H) ≠ 0) := Nat.find_min hex (by omega)
  push_neg at hNotDerivEvalNeZero
  rw [hk, Function.iterate_succ_apply'] at hFindSpec
  obtain ⟨hDerivSpec, hdk⟩ := iterate_pderiv_leading_form hlead k (by omega)
  have hDerivHeight : mvPolynomialCoeffNorm ((⇑(pderiv zIndex))^[k] H) ≤ 2 ^ (δ ^ 50000) := by
    refine ((iterate_pderiv_norm_le zIndex H k).1.trans ?_).trans (power_tower_le_two_pow_bound δ hδ)
    refine Nat.mul_le_mul ?_ hHBound
    exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 10 → MvPolynomial (Fin 10) ℤ,
      m' = fun j => if j = zIndex then (⇑(pderiv zIndex))^[k] H else bind₁ (shearMap zIndex c) (m j) :=
    ⟨_, rfl⟩
  have hUpdatedAtIndex : m' zIndex = (⇑(pderiv zIndex))^[k] H := by rw [hm']; simp
  have hUpdatedAway : ∀ j, j ≠ zIndex → m' j = bind₁ (shearMap zIndex c) (m j) := by
    intro j hj
    rw [hm']
    simp [hj]
  have hlt : ∀ j : Fin 10, z ≤ j.val → j ≠ zIndex → zIndex < j ∧ z + 1 ≤ j.val := by
    intro j hj hjNeIndex
    have : j.val ≠ z := fun h => hjNeIndex (Fin.ext (h.trans hj0.symm))
    exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
  have hDeltaLePow : δ ≤ δ ^ 50000 := Nat.le_self_pow (by norm_num) δ
  have hPowLePow : δ ^ 20000 ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : 2 ^ (δ ^ 50000) ≤ 2 ^ ((δ ^ 50000) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  have hmn : ∀ j : Fin 10, z ≤ j.val → mvPolynomialCoeffNorm (m' j) ≤ 2 ^ (δ ^ 50000) := by
    intro j hj
    by_cases hjNeIndex : j = zIndex
    · rw [hjNeIndex, hUpdatedAtIndex]
      exact hDerivHeight
    · rw [hUpdatedAway j hjNeIndex]
      obtain ⟨-, hdj, -⟩ := hAuxCondition j (hlt j hj hjNeIndex).2
      refine ((E (m j)).2.2.1.trans ?_).trans (two_pow_mul_pow_le_exp_bound δ hδ)
      exact Nat.mul_le_mul (hm j (hlt j hj hjNeIndex).2) (Nat.pow_le_pow_right (by omega) hdj)
  have hln : ∀ i, mvPolynomialCoeffNorm (bind₁ (shearMap zIndex c) (lam i)) ≤ 2 ^ (δ ^ 50000) ∧
      mvPolynomialCoeffNorm (bind₁ mu (shearInverse2 zIndex c i)) ≤ 2 ^ (δ ^ 50000) := by
    intro i
    constructor
    · refine ((E (lam i)).2.2.1.trans ?_).trans (two_pow_mul_le_exp_bound δ hδ)
      refine Nat.mul_le_mul (hl i).1 ?_
      exact (Nat.pow_le_pow_right (by omega) (hlh i).1.totalDegree_le).trans (pow_one _).le
    · have e1 : (shearInverse2 zIndex c i).totalDegree = 1 := by
        have h := (E (X i)).2.1
        rwa [bind₁_X_right, totalDegree_X] at h
      have e2 : mvPolynomialCoeffNorm (shearInverse2 zIndex c i) ≤ δ ^ 20000 + 1 + 1 := by
        have h := (E (X i)).2.2.2.1
        rwa [bind₁_X_right, totalDegree_X, coeffNorm_X, one_mul, pow_one] at h
      have hsub := (polynomial_substitution_bounds (Fin 10) (Fin 10) (shearInverse2 zIndex c i) mu).1 (2 ^ δ)
        Nat.one_le_two_pow (fun k => (hl k).2)
      rw [e1, pow_one] at hsub
      refine (hsub.trans ?_).trans (two_pow_mul_le_exp_bound δ hδ)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul le_rfl e2
  refine ⟨baseHom2, fun i => bind₁ (shearMap zIndex c) (lam i), fun i => bind₁ mu (shearInverse2 zIndex c i), m', ?_,
    hmn, hln⟩
  unfold IsEliminationSetup IsBoundedLinearCoordChange IsSplitGadget
  refine ⟨by omega, ⟨fun i => ⟨bind_isHomogeneous_one _ _ (hlh i).1 (shear_isHomogeneous_one zIndex c), (hln i).1.trans hsq⟩,
    fun i => ⟨bind_isHomogeneous_one _ _ (inverseShear_isHomogeneous_one zIndex c i) (fun k => (hLBound k).1), (hln i).2.trans hsq⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ (shearMap zIndex c) (lam k)) (mu k')) = shearMap zIndex c := by
      funext k'
      rw [← bind₁_bind₁, hlm k', bind₁_X_right]
    rw [e]
    have e2 := (E (X i)).2.2.2.2.1
    rwa [bind₁_X_right] at e2
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ mu (shearInverse2 zIndex c k)) (shearMap zIndex c k')) = mu := by
      funext k'
      have e2 := (E (X k')).2.2.2.2.2.1
      rw [bind₁_X_right] at e2
      rw [← bind₁_bind₁, e2, bind₁_X_right]
    rw [e, hml i]
  · intro i
    rw [hEvalBindEq]
    exact hx i
  · intro j hj
    refine ⟨?_, ?_, (hmn j hj).trans hsq⟩
    · by_cases hjNeIndex : j = zIndex
      · rw [hjNeIndex, hUpdatedAtIndex]
        exact ⟨hDerivSpec, by omega⟩
      · rw [hUpdatedAway j hjNeIndex]
        obtain ⟨⟨hL, hpos⟩, -, -⟩ := hAuxCondition j (hlt j hj hjNeIndex).2
        exact ⟨((E (m j)).2.2.2.2.2.2 j (hlt j hj hjNeIndex).1).1 hL, by rw [(E (m j)).1]; exact hpos⟩
    · by_cases hjNeIndex : j = zIndex
      · rw [hjNeIndex, hUpdatedAtIndex, hdk]
        omega
      · rw [hUpdatedAway j hjNeIndex, (E (m j)).1]
        exact (hAuxCondition j (hlt j hj hjNeIndex).2).2.1.trans hDeltaLePow
  · intro j hj
    by_cases hjNeIndex : j = zIndex
    · rw [hjNeIndex, hUpdatedAtIndex]
      exact ⟨hNotDerivEvalNeZero, hFindSpec⟩
    · rw [hUpdatedAway j hjNeIndex, ((E (m j)).2.2.2.2.2.2 j (hlt j hj hjNeIndex).1).2, hEvalBindEq, hEvalBindEq]
      exact hFinalCondition j (hlt j hj hjNeIndex).2

theorem exists_bounded_elimination (hInverse6 : ShearMakesLeading) (h1b : ShearPreservesBounds) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (K : ℕ) (hK : 1024 ≤ K) :
    ∀ z : ℕ, z ≤ 10 → ∀ δ : ℕ, K ≤ δ → δ ≤ K ^ (50000 ^ (10 - z)) →
      ∀ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        IsEliminationSetup x z δ ξ lam mu m → (∀ j : Fin 10, z ≤ j.val → mvPolynomialCoeffNorm (m j) ≤ 2 ^ δ) →
        (∀ i, mvPolynomialCoeffNorm (lam i) ≤ 2 ^ δ ∧ mvPolynomialCoeffNorm (mu i) ≤ 2 ^ δ) →
        ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
          ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
            IsEliminationSetup x z δ ξ lam mu m ∧ NoSmallRelations z δ ξ ∧
              (∀ j : Fin 10, z ≤ j.val → mvPolynomialCoeffNorm (m j) ≤ 2 ^ δ) ∧
              ∀ i, mvPolynomialCoeffNorm (lam i) ≤ 2 ^ δ ∧ mvPolynomialCoeffNorm (mu i) ≤ 2 ^ δ := by
  intro z
  induction z with
  | zero =>
    intro _ δ hDeltaMul3 hδ ξ lam mu m hS hm hl
    rw [Nat.sub_zero] at hδ
    exact ⟨0, δ, hDeltaMul3, hδ, ξ, lam, mu, m, hS, generic_at_zero δ ξ, hm, hl⟩
  | succ z ih =>
    intro hz δ hDeltaMul3 hδ ξ lam mu m hS hm hl
    by_cases hg : NoSmallRelations (z + 1) δ ξ
    · exact ⟨z + 1, δ, hDeltaMul3, hδ.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega))), ξ, lam, mu, m, hS, hg, hm, hl⟩
    · obtain ⟨baseHom2, hLamBound8, mu', m', hS', hm', hl'⟩ :=
        exists_power_series_correction hInverse6 h1b x z δ hz (hK.trans hDeltaMul3) ξ lam mu m hS hm hl hg
      refine ih (by omega) (δ ^ 50000) (hDeltaMul3.trans (Nat.le_self_pow (by norm_num) δ)) ?_
        baseHom2 hLamBound8 mu' m' hS' hm' hl'
      have e : 10 - z = 10 - (z + 1) + 1 := by omega
      calc δ ^ 50000 ≤ (K ^ (50000 ^ (10 - (z + 1)))) ^ 50000 := Nat.pow_le_pow_left hδ _
        _ = K ^ (50000 ^ (10 - z)) := by
          rw [e, pow_succ (50000 : ℕ) (10 - (z + 1)), pow_mul]

end DecicPolynomials

open MvPolynomial CyclicIsogenyBounds.G

theorem exists_generic_coordinates (hInverse6 : ShearMakesLeading) (h1b : ShearPreservesBounds) : EuclideanPlane := by
  intro F _ _ x K hK
  have hsq : 1 ≤ 2 ^ (K ^ 2) := Nat.one_le_two_pow
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine DecicPolynomials.exists_bounded_elimination hInverse6 h1b x K hK 10 le_rfl K le_rfl ?_ x (fun i => X i) (fun i => X i)
    (fun _ => 0) ?_ ?_ ?_
  · rw [Nat.sub_self, pow_zero, pow_one]
  · unfold IsEliminationSetup IsBoundedLinearCoordChange IsSplitGadget
    refine ⟨le_rfl, ⟨fun i => ⟨isHomogeneous_X ℤ i, ?_⟩, fun i => ⟨isHomogeneous_X ℤ i, ?_⟩,
      fun i => bind₁_X_right _ _, fun i => bind₁_X_right _ _⟩, fun i => aeval_X _ _,
      fun j hj => absurd hj (by have := j.isLt; omega),
      fun j hj => absurd hj (by have := j.isLt; omega)⟩
    · rw [DecicPolynomials.coeffNorm_X]; exact hsq
    · rw [DecicPolynomials.coeffNorm_X]; exact hsq
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · intro i
    rw [DecicPolynomials.coeffNorm_X]
    exact ⟨hK1, hK1⟩

end CyclicIsogenyBounds.E
