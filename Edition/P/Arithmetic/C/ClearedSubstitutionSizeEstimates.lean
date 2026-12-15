/- Reading edition
Develops logarithmic house bounds for arithmetic operations, determinants and polynomial
coefficients, then bounds the coefficients and total degrees of cleared substitutions.
-/

module
public import P.Arithmetic.A.AuxiliaryParameterEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open MvPolynomial NumberField Module ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open ArithmeticCore.V (evaluationHom2)

namespace Assembly2

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_zero : logHouse (0 : 𝓞 F) = 0 := by
  simp [logHouse, NumberField.house]

theorem logHouse_natCast (additionLawsExistIff : HouseBoundsStatement) (n : ℕ) : logHouse (n : 𝓞 F) = integerLogHeight n := by
  simpa using ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem logHouse_one2 (additionLawsExistIff : HouseBoundsStatement) : logHouse (1 : 𝓞 F) = 0 := by
  simpa [integerLogHeight] using logHouse_natCast (F := F) additionLawsExistIff 1

theorem logHouse_prod_le (additionLawsExistIff : HouseBoundsStatement) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    logHouse (∏ i ∈ s, g i) ≤ ∑ i ∈ s, logHouse (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_one2 additionLawsExistIff]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((additionLawsExistIff F).2 (g a) (∏ i ∈ s, g i)).1]

theorem logHouse_pow_le (additionLawsExistIff : HouseBoundsStatement) (x : 𝓞 F) (n : ℕ) : logHouse (x ^ n) ≤ n * logHouse x := by
  simpa using logHouse_prod_le additionLawsExistIff (Finset.range n) (fun _ => x)

theorem logHouse_monomial_le (additionLawsExistIff : HouseBoundsStatement) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, logHouse (y j) ≤ B) : logHouse (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (logHouse_prod_le additionLawsExistIff _ _).trans (Finset.sum_le_sum fun j _ =>
    (logHouse_pow_le additionLawsExistIff _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem logHouse_sum_le3 (additionLawsExistIff : HouseBoundsStatement) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHouse (g i) ≤ B) : logHouse (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((additionLawsExistIff F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (logHouse (g a)) (logHouse (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem logHouse_det_le (additionLawsExistIff : HouseBoundsStatement) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, logHouse (A i j) ≤ B) :
    logHouse A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have hPermTermBound : ∀ π : Equiv.Perm μ, logHouse (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : logHouse (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (logHouse_prod_le additionLawsExistIff _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((additionLawsExistIff F).2 _ 0).2.2.1]
  refine (logHouse_sum_le3 additionLawsExistIff _ _ (by positivity) fun π _ => hPermTermBound π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

theorem log_house_coeff_sub_le (additionLawsExistIff : HouseBoundsStatement) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, logHouse (P.coeff m) ≤ A) (hQ : ∀ m, logHouse (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    logHouse ((P - Q).coeff m) ≤ max A B + 1 := by
  rw [coeff_sub, sub_eq_add_neg]
  have h := ((additionLawsExistIff F).2 (P.coeff m) (-Q.coeff m)).2.1
  rw [((additionLawsExistIff F).2 (Q.coeff m) 0).2.2.1] at h
  linarith [max_le_max (hP m) (hQ m)]

theorem log_house_coeff_add_le (additionLawsExistIff : HouseBoundsStatement) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, logHouse (P.coeff m) ≤ A) (hQ : ∀ m, logHouse (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    logHouse ((P + Q).coeff m) ≤ max A B + 1 := by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  linarith [((additionLawsExistIff F).2 (P.coeff m) (Q.coeff m)).2.1, max_le_max (hP m) (hQ m)]

theorem log_house_coeff_X_mul_le {ι : Type} {P : MvPolynomial ι (𝓞 F)} {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ m, logHouse (P.coeff m) ≤ A) (s : ι) (m : ι →₀ ℕ) : logHouse ((X s * P).coeff m) ≤ A := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · exact hP _
  · rwa [logHouse_zero]

theorem log_house_coeff_rename_le {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) {P : MvPolynomial ι (𝓞 F)} {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ m, logHouse (P.coeff m) ≤ A) (m : κ →₀ ℕ) : logHouse ((rename f P).coeff m) ≤ A := by
  by_cases h : ∃ u, Finsupp.mapDomain f u = m
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · rw [coeff_rename_eq_zero f P m fun u hu => (h ⟨u, hu⟩).elim, logHouse_zero]
    exact hA

theorem log_house_coeff_monomial_one_le_zero (additionLawsExistIff : HouseBoundsStatement) {ι : Type} (s m : ι →₀ ℕ) :
    logHouse ((monomial s (1 : 𝓞 F)).coeff m) ≤ 0 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · rw [logHouse_one2 additionLawsExistIff]
  · rw [logHouse_zero]

theorem log_house_coeff_X_le_zero (additionLawsExistIff : HouseBoundsStatement) {ι : Type} (s : ι) (m : ι →₀ ℕ) : logHouse ((X s : MvPolynomial ι (𝓞 F)).coeff m) ≤ 0 := by
  have h := X_pow_eq_monomial (R := 𝓞 F) (n := s) (e := 1)
  rw [pow_one] at h
  rw [h]
  exact log_house_coeff_monomial_one_le_zero additionLawsExistIff _ m


theorem cleared_substitution_coeff_bound (additionLawsExistIff : HouseBoundsStatement) {α β σ μ : Type} (den : MvPolynomial α (𝓞 F))
    (num : β → MvPolynomial α (𝓞 F)) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hden : ∀ m, logHouse (den.coeff m) ≤ B) (hnum : ∀ l m, logHouse ((num l).coeff m) ≤ B) (q : β ⊕ Bool ⊕ μ × μ)
    (m : AuxiliaryRelationVar α β μ →₀ ℕ) : logHouse ((clearedSubstitution den num e u a E mon q).coeff m) ≤ B + 2 := by
  have hinj : Function.Injective (Sum.inl ∘ Sum.inl : α → AuxiliaryRelationVar α β μ) :=
    Sum.inl_injective.comp Sum.inl_injective
  rcases q with l | s | ⟨b, i⟩
  · have h := log_house_coeff_sub_le additionLawsExistIff (P := rename (Sum.inl ∘ Sum.inl) den * X (Sum.inl (Sum.inr l)))
      (fun m => by rw [mul_comm]; exact log_house_coeff_X_mul_le hB (log_house_coeff_rename_le hinj hB hden) _ m)
      (log_house_coeff_rename_le hinj hB (hnum l)) m
    rw [max_self] at h
    simp only [clearedSubstitution]
    linarith
  · cases s
    · have h := log_house_coeff_sub_le additionLawsExistIff (log_house_coeff_X_le_zero (F := F) additionLawsExistIff (Sum.inr (Sum.inl 1)))
        (log_house_coeff_X_mul_le hB (log_house_coeff_rename_le hinj hB hden) (Sum.inr (Sum.inl 0))) m
      rw [max_eq_right hB] at h
      simp only [clearedSubstitution]
      linarith
    · have h := log_house_coeff_sub_le additionLawsExistIff (log_house_coeff_X_le_zero (F := F) additionLawsExistIff (Sum.inr (Sum.inl 2)))
        (log_house_coeff_monomial_one_le_zero (F := F) additionLawsExistIff
          ((Finsupp.single (Sum.inl (Sum.inl u)) a) + Finsupp.single (Sum.inr (Sum.inl 1)) E)) m
      rw [max_self] at h
      simp only [clearedSubstitution, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      linarith
  · have h := log_house_coeff_sub_le additionLawsExistIff (log_house_coeff_X_le_zero (F := F) additionLawsExistIff (Sum.inr (Sum.inr (Sum.inr (b, i, true)))))
      (log_house_coeff_add_le additionLawsExistIff (log_house_coeff_X_mul_le le_rfl (log_house_coeff_monomial_one_le_zero (F := F) additionLawsExistIff
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl ∘ e) (mon i))) (Sum.inr (Sum.inr (Sum.inl b))))
        (log_house_coeff_X_mul_le le_rfl (log_house_coeff_X_le_zero (F := F) additionLawsExistIff (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))
          (Sum.inr (Sum.inl 3)))) m
    simp only [clearedSubstitution, rename_monomial]
    refine h.trans ?_
    have : max (0 : ℝ) (max 0 0 + 1) + 1 = 2 := by norm_num
    linarith

theorem cleared_substitution_degree_bound {α β σ μ R : Type} [CommRing R] [Nontrivial R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {N D : ℕ}
    (hden : den.totalDegree ≤ N) (hnum : ∀ l, (num l).totalDegree ≤ N) (hMonDeg2 : ∀ i, Finsupp.degree (mon i) ≤ D)
    (q : β ⊕ Bool ⊕ μ × μ) : (clearedSubstitution den num e u a E mon q).totalDegree ≤ N + a + E + D + 2 := by
  rcases q with l | s | ⟨b, i⟩
  · simp only [clearedSubstitution]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → AuxiliaryRelationVar α β μ) den).trans hden
      omega
    · have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → AuxiliaryRelationVar α β μ) (num l)).trans (hnum l)
      omega
  · cases s
    · simp only [clearedSubstitution]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → AuxiliaryRelationVar α β μ) den).trans hden
      omega
    · simp only [clearedSubstitution]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X_pow, totalDegree_X_pow]
      omega
  · simp only [clearedSubstitution]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · rw [totalDegree_X]
      have h1 := (totalDegree_rename_le (Sum.inl ∘ Sum.inl ∘ e : σ → AuxiliaryRelationVar α β μ) (monomial (mon i) (1 : R))).trans
        (totalDegree_monomial_le (mon i) 1)
      have h2 : ((mon i).sum fun _ => id) = Finsupp.degree (mon i) := by
        rw [Finsupp.degree_apply]
        rfl
      have := hMonDeg2 i
      omega
    · rw [totalDegree_X, totalDegree_X]
      omega

end Assembly2

open Assembly2 in
theorem auxiliary_point_bounds_of_inputs : AuxiliaryPointBoundsFromInputs := by
  intro additionLawsExistIff short bound exists_weight_balancing_permutation hLemma γ α β σ _ _ _ den num e u k d a E μ _ _ mon r hr
  obtain ⟨shortConst, hCs⟩ := short d μ
  obtain ⟨boxBound, hCB⟩ := exists_weight_balancing_permutation d
  obtain ⟨denConst, hDenBound⟩ := bound γ α den
  choose numBound2 hSizeCeilingEq using fun l => bound γ α (num l)
  set N : ℕ := denConst + ∑ l, numBound2 l
  have hBaseLeN : denConst ≤ N := Nat.le_add_right _ _
  have hTermLeN : ∀ l, numBound2 l ≤ N := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
  set totalDegree2 : ℕ := ∑ i, Finsupp.degree (mon i)
  have hMonDegree : ∀ i, Finsupp.degree (mon i) ≤ totalDegree2 := fun i =>
    Finset.single_le_sum (f := fun i => Finsupp.degree (mon i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set K : ℝ := k + 1 with hK
  set W : ℝ := r + totalDegree2 * k + |shortConst| + 1 with hW
  set cG : ℝ := N * K + |boxBound| with hcGDef
  set cm : ℝ := W + |shortConst| with hExpFactor
  set detReContinuousAt : ℝ := Fintype.card μ * cm + (Fintype.card μ).factorial with hDetNe2
  set C : ℝ := k + N * K + (d * (N * K) + |boxBound|) + cG + (a * k + E * cG) + 2 * W + cm + detReContinuousAt + (d + 1) * |boxBound| +
    (N + 2) + ((N + a + E + totalDegree2 + 2 : ℕ) : ℝ) + |shortConst| with hC
  have hAbsBoxNonneg := abs_nonneg boxBound
  have hAbsCoordNonneg := abs_nonneg shortConst
  have n1 : 0 ≤ (k : ℝ) := by positivity
  have hNKNonneg : 0 ≤ (N : ℝ) * K := by positivity
  have hDNKNonneg : 0 ≤ (d : ℝ) * (N * K) := by positivity
  have hCGNonneg : 0 ≤ cG := by rw [hcGDef]; positivity
  have hAkEcGNonneg : 0 ≤ (a : ℝ) * k + E * cG := by positivity
  have hWNonneg : 0 ≤ W := by
    have : 0 ≤ (totalDegree2 : ℝ) * k := by positivity
    linarith
  have hCmNonneg : 0 ≤ cm := by linarith
  have hCDetNonneg : 0 ≤ detReContinuousAt := by rw [hDetNe2]; positivity
  have hDBoxNonneg : 0 ≤ ((d : ℝ) + 1) * |boxBound| := by positivity
  have hSumCastNonneg : 0 ≤ ((N + a + E + totalDegree2 + 2 : ℕ) : ℝ) := by positivity
  have hCNonneg : 0 ≤ C := by linarith
  refine ⟨C, hCNonneg, ?_⟩
  intro F _ _ hd ρ J c z τ M hρ hJ hP hrel
  have hOneLeDiscr : 1 ≤ onePlusLogAbsDiscriminant F := (additionLawsExistIff F).1
  have hOneLeRhoJ : 1 ≤ ρ * J := hOneLeDiscr.trans hP.discr
  have hJPos : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hRhoMulJLeJ : ρ * J ≤ J := mul_le_of_le_one_left hJPos.le hJ
  have hJ1 : 1 ≤ J := by linarith
  have hDiscrLeJ : onePlusLogAbsDiscriminant F ≤ J := hP.discr.trans hRhoMulJLeJ
  have hMulBound : ∀ c' : ℝ, c' ≤ C → c' * J ≤ C * J := fun c' h => mul_le_mul_of_nonneg_right h hJPos.le
  have hKJNonneg : 0 ≤ (k : ℝ) * J := by positivity
  have hKJEq : K * J = k * J + J := by rw [hK]; ring
  have hz : ∀ l, logHouse (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 hJPos.le)
  have hCoeffHouse : ∀ g, logHouse (c g) ≤ K * J := fun g => by linarith [hP.small g]
  have hZHouseKJ : ∀ l, logHouse (z l) ≤ K * J := fun l => by linarith [hz l]
  have hCoeffMulLe : boxBound * onePlusLogAbsDiscriminant F ≤ |boxBound| * J :=
    (mul_le_mul_of_nonneg_right (le_abs_self boxBound) (by linarith)).trans (mul_le_mul_of_nonneg_left hDiscrLeJ hAbsBoxNonneg)
  have hMulLeAbsMul2 : shortConst * onePlusLogAbsDiscriminant F ≤ |shortConst| * onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right (le_abs_self shortConst) (by linarith)
  have hAbsMulLe : |shortConst| * onePlusLogAbsDiscriminant F ≤ |shortConst| * J := mul_le_mul_of_nonneg_left hDiscrLeJ hAbsCoordNonneg
  set D := evaluationHom2 c (z ∘ Sum.inl) den with hDDef
  have hDHouse : logHouse D ≤ N * K * J := by
    have h := (hDenBound.2 F c (K * J) (by linarith) hCoeffHouse).2 (z ∘ Sum.inl) fun l => hZHouseKJ _
    have : (denConst : ℝ) * (K * J) ≤ N * (K * J) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hBaseLeN) (by linarith)
    linarith
  obtain ⟨ζ, hZetaSpec, hζ, hG, hnorm⟩ := hCB F hd D (logHouse D) hP.hDenom6 le_rfl
  have hZetaDHouse : logHouse (ζ * D) ≤ cG * J := by rw [hcGDef]; linarith
  have hZetaHouse : logHouse ζ ≤ (d * (N * K) + |boxBound|) * J := by
    have := mul_le_mul_of_nonneg_left hDHouse (Nat.cast_nonneg d)
    linarith
  set y : μ → 𝓞 F := fun i => (mon i).prod fun j m => z (.inl (e j)) ^ m
  have hy : ∀ i, logHouse (y i) ≤ totalDegree2 * k * J := fun i =>
    (logHouse_monomial_le additionLawsExistIff (mon i) (fun j => z (.inl (e j))) fun j => hz _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMonDegree i) (by positivity))
  set heightBudget : ℝ := r * J + totalDegree2 * k * J + |shortConst| * onePlusLogAbsDiscriminant F with hwX
  have hRJPos : 0 < r * J := mul_pos hr hJPos
  have hBudgetNonneg : 0 ≤ heightBudget := by
    have : 0 ≤ (totalDegree2 : ℝ) * k * J := by positivity
    have : 0 ≤ |shortConst| * onePlusLogAbsDiscriminant F := mul_nonneg hAbsCoordNonneg (by linarith)
    linarith
  set w : ℕ := ⌈Real.exp heightBudget⌉₊
  have hOneLeExp : 1 ≤ Real.exp heightBudget := Real.one_le_exp hBudgetNonneg
  have hExpLeW : Real.exp heightBudget ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast hOneLeExp.trans hExpLeW
  have hw0 : 0 < w := hw1
  have hwPos : (0 : ℝ) < w := by exact_mod_cast hw0
  have hBudgetLeLog : heightBudget ≤ Real.log w := (Real.log_exp heightBudget).symm.le.trans (Real.log_le_log (Real.exp_pos _) hExpLeW)
  have hLogLeBudget : Real.log w ≤ heightBudget + 1 := by
    have hWLtExp : (w : ℝ) < Real.exp heightBudget + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (heightBudget + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos heightBudget).le
      linarith
    exact (Real.log_le_log hwPos h2).trans (Real.log_exp _).le
  have hLogWLe : Real.log w ≤ W * J := by
    rw [hW]
    linarith
  have hHouseW : logHouse (w : 𝓞 F) = Real.log w := by
    rw [logHouse_natCast additionLawsExistIff]
    unfold integerLogHeight
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hTVSpec, hBounded⟩ := hCs F hd y w (r * J) (totalDegree2 * k * J) hRJPos.le hy (by linarith) hrel
  have hCombHouse : ∀ b i, logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ cm * J := fun b i => by
    rw [hExpFactor]
    linarith [(hBounded b i).1]
  have hTHouse : ∀ b, logHouse (t b) ≤ 2 * W * J := fun b => by linarith [(hBounded b b).2.1]
  have hVHouse : ∀ b i, logHouse (v b i) ≤ 2 * W * J := fun b i => by linarith [(hBounded b i).2.2]
  set x : AuxiliaryRelationVar α β μ → 𝓞 F := Sum.elim z (Sum.elim ![ζ, ζ * D, z (.inl u) ^ a * (ζ * D) ^ E, (w : 𝓞 F)]
    (Sum.elim t fun p => if p.2.2 then t p.1 * y p.2.1 + (w : 𝓞 F) * v p.1 p.2.1 else v p.1 p.2.1))
  have hEvalSpecialize : ∀ g, eval (z ∘ Sum.inl) (specialize c g) = evaluationHom2 c (z ∘ Sum.inl) g := fun g =>
    hLemma γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) g
  have hden : ∀ m, logHouse ((specialize c den).coeff m) ≤ N * (ρ * J) := fun m =>
    ((hDenBound.2 F c (ρ * J) hOneLeRhoJ hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hBaseLeN) (by linarith))
  have hnum : ∀ l m, logHouse ((specialize c (num l)).coeff m) ≤ N * (ρ * J) := fun l m =>
    (((hSizeCeilingEq l).2 F c (ρ * J) hOneLeRhoJ hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hTermLeN l) (by linarith))
  refine ⟨x, w, fun l => rfl, ?_, rfl, rfl, rfl, hw0, hZetaSpec, hTVSpec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rintro (l | s | ⟨b, i⟩)
    · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
        rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
      rw [hEvalSpecialize, hEvalSpecialize, hP.rel l, sub_self]
    · cases s
      · show eval x (X (Sum.inr (Sum.inl 1)) - X (Sum.inr (Sum.inl 0)) * rename (Sum.inl ∘ Sum.inl)
          (specialize c den)) = 0
        rw [map_sub, map_mul, eval_X, eval_X, eval_rename]
        show ζ * D - ζ * eval (z ∘ Sum.inl) (specialize c den) = 0
        rw [hEvalSpecialize, ← hDDef, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 2)) - X (Sum.inl (Sum.inl u)) ^ a * X (Sum.inr (Sum.inl 1)) ^ E) = 0
        rw [map_sub, map_mul, map_pow, map_pow, eval_X, eval_X, eval_X]
        exact sub_self _
    · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X (Sum.inr (Sum.inr (Sum.inl b))) *
        rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) + X (Sum.inr (Sum.inl 3)) *
          X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
      rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename, eval_monomial, one_mul]
      exact sub_self (t b * y i + (w : 𝓞 F) * v b i)
  ·
    rintro (l | i | b | ⟨b, i, s⟩)
    · exact (hz l).trans (hMulBound _ (by linarith))
    · fin_cases i
      · exact hZetaHouse.trans (hMulBound _ (by linarith))
      · exact hZetaDHouse.trans (hMulBound _ (by linarith))
      · show logHouse (z (.inl u) ^ a * (ζ * D) ^ E) ≤ C * J
        have h1 := ((additionLawsExistIff F).2 (z (.inl u) ^ a) ((ζ * D) ^ E)).1
        have h2 := (logHouse_pow_le additionLawsExistIff (z (.inl u)) a).trans (mul_le_mul_of_nonneg_left (hz (.inl u)) (Nat.cast_nonneg a))
        have h3 := (logHouse_pow_le additionLawsExistIff (ζ * D) E).trans (mul_le_mul_of_nonneg_left hZetaDHouse (Nat.cast_nonneg E))
        have h4 := hMulBound (a * k + E * cG) (by linarith)
        linarith
      · show logHouse (w : 𝓞 F) ≤ C * J
        have := hMulBound (2 * W) (by linarith)
        linarith
    · show logHouse (t b) ≤ C * J
      have := hMulBound (2 * W) (by linarith)
      linarith [hTHouse b]
    · cases s
      · show logHouse (v b i) ≤ C * J
        have := hMulBound (2 * W) (by linarith)
        linarith [hVHouse b i]
      · exact (hCombHouse b i).trans (hMulBound _ (by linarith))
  ·
    have := hMulBound W (by linarith)
    linarith
  ·
    intro b j
    show logHouse (t b * y j + (w : 𝓞 F) * v b j) ≤ Real.log w - r * J / 2 + C * onePlusLogAbsDiscriminant F
    have := mul_le_mul_of_nonneg_right (show |shortConst| ≤ C by linarith) (show 0 ≤ onePlusLogAbsDiscriminant F by linarith)
    linarith [(hBounded b j).1]
  ·
    show (d : ℝ) * logHouse (ζ * D) ≤ integerLogHeight (Algebra.norm ℤ (ζ * D)) + C * onePlusLogAbsDiscriminant F
    have h1 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) + 1) * boxBound * onePlusLogAbsDiscriminant F ≤ ((d : ℝ) + 1) * |boxBound| * onePlusLogAbsDiscriminant F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self boxBound) (by positivity)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * |boxBound| ≤ C by linarith) (show 0 ≤ onePlusLogAbsDiscriminant F by linarith)
    linarith
  ·
    show logHouse (ζ * D * D * (w : 𝓞 F) * (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det) ≤ C * J
    have h1 := ((additionLawsExistIff F).2 (ζ * D * D * (w : 𝓞 F)) (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det).1
    have h2 := ((additionLawsExistIff F).2 (ζ * D * D) (w : 𝓞 F)).1
    have h3 := ((additionLawsExistIff F).2 (ζ * D) D).1
    have h4 := logHouse_det_le additionLawsExistIff (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j)
      (mul_nonneg hCmNonneg hJPos.le) fun b j => hCombHouse b j
    have h5 : (Fintype.card μ : ℝ) * (cm * J) + (Fintype.card μ).factorial ≤ detReContinuousAt * J := by
      have : ((Fintype.card μ).factorial : ℝ) * 1 ≤ (Fintype.card μ).factorial * J :=
        mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)
      rw [hDetNe2]
      linarith
    have hSumMulLe := hMulBound (cG + N * K + W + detReContinuousAt) (by linarith)
    linarith
  ·
    intro q
    refine ⟨?_, fun m => ?_⟩
    · have h := cleared_substitution_degree_bound (specialize c den) (fun l => specialize c (num l)) e u a E mon
        ((hDenBound.1 _ c).trans hBaseLeN) (fun l => ((hSizeCeilingEq l).1 _ c).trans (hTermLeN l)) hMonDegree q
      have h' : ((clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤
          ((N + a + E + totalDegree2 + 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h := cleared_substitution_coeff_bound additionLawsExistIff (specialize c den) (fun l => specialize c (num l)) e u a E mon
        (by positivity) hden hnum q m
      have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ C by linarith) (show 0 ≤ ρ * J by linarith)
      linarith

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
