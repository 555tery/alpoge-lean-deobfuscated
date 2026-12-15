/- Reading edition
Combines exponent, height, and auxiliary parameter estimates to establish the assembled
wedge height bound specification for linear forms over a number field.
-/

module
public import P.Roth.C.CompoundMatrixIntegralFamilies
public import P.Roth.S.SubsetEnumerationAndProductEstimates
public import P.Roth.W.WedgeHeightAndRigidSubspaceReductions
public import P.Roth.W.WeightedLogSumPlacesBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

set_option maxHeartbeats 1600000 in
theorem wedge_height_bound_assembly2 : InitialWedgeHeightFromHypotheses := by
  intro cInd C₃ cExp hH hM hE hCB hDAux hUProp hWLe n R d s u hn K _ _ hd L h₁ hL hh₁ T fI fF hFApplied a b x lam
    hBelowFind h S₀ hSZero hb hV k hk hOneLeK8 hGapLe hG
  classical
  set X := discriminantHeight K h₁ + S₀ with hX
  set gBound : ℝ := (wedgeHeightBoundConstant cInd C₃ cExp n R d s u : ℝ) with hGBound3
  set auxConst := cInd (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with hAuxConstDef
  have hOneLeD : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have hdNonneg : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hLogPlacesNonneg : 0 ≤ Real.log (placesNormProduct T) := by
    apply Real.log_nonneg
    unfold placesNormProduct
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hOneLeScale : 1 ≤ discriminantHeight K h₁ := by simp only [discriminantHeight]; linarith
  have hh1LeX : h₁ ≤ X := by simp only [hX, discriminantHeight]; linarith
  have hScaleLeX : discriminantHeight K h₁ ≤ X := by simp only [hX]; linarith
  have hS0LeX : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hC3Nonneg : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have hcExpNonneg : (0 : ℝ) ≤ cExp n R d := Nat.cast_nonneg _
  have hAuxConstNonneg : (0 : ℝ) ≤ auxConst := Nat.cast_nonneg _
  have hOneLeFact : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hRNonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hConstLeG2 : ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + auxConst) ≤ gBound := by
    have hsum : (auxConst : ℝ) ≤ ∑ j ∈ Finset.range n,
        (cInd (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (cInd (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + auxConst)
        ≤ ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (cInd (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = gBound := by
          simp only [hGBound3, wedgeHeightBoundConstant]
          push_cast
          ring
  have hOneLeSumC : (1 : ℝ) ≤ (C₃ n R d : ℝ) + cExp n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeSumC h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have hFactAuxLeG : ((n.factorial : ℝ) + 1) * auxConst ≤ gBound := by
    refine le_trans ?_ hConstLeG2
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * auxConst ≤ ((n.factorial : ℝ) + 1) * (1 + auxConst) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + auxConst)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have hConstLeG : ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ gBound := by
    refine le_trans ?_ hConstLeG2
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + auxConst) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + cExp n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + auxConst)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have hFactorLeG : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + cExp n R d + 1) ≤ gBound := by
    refine le_trans ?_ hConstLeG2
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + auxConst) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have hOneLeOneAddAux : (1 : ℝ) ≤ 1 + auxConst := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + cExp n R d + 1)
        = (((C₃ n R d : ℝ) + cExp n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + cExp n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + auxConst)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have hOneLeG : 1 ≤ gBound := le_trans hP2 hConstLeG
  have hGX : gBound * X ≤ h := hG
  have hXLeH : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) hOneLeG) hGX
  have hhPos : 0 < h := by linarith
  have hnPos : 0 < n := by omega
  have hmono : Monotone lam := hBelowFind.monotone3
  have hx0 := (hBelowFind.2 ⟨0, hnPos⟩).1
  have hLamZeroLower := weighted_archimedean_sup_lower_bound hDAux hL hh₁ T fI fF hFApplied.1 b (h + S₀) hb (x ⟨0, hnPos⟩) hx0.1
    (hBelowFind.1.ne_zero _)
  rw [← (hBelowFind.2 ⟨0, hnPos⟩).2.1, hd] at hLamZeroLower
  have hLowerPos : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have hLamZeroPos : 0 < lam ⟨0, hnPos⟩ := lt_of_lt_of_le hLowerPos hLamZeroLower
  have hLamPos : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le hLamZeroPos (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have hLogFactNonneg : 0 ≤ Real.log n.factorial := Real.log_nonneg hOneLeFact
  have hLogLamLower : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, hnPos⟩) := by
    have := Real.log_le_log hLowerPos hLamZeroLower
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have hLogLamGeFirst : ∀ i, Real.log (lam ⟨0, hnPos⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log hLamZeroPos (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set sumLogLam := ∑ i, Real.log (lam i) with hSumIdentity2
  have hMk := hM n R d K hd L h₁ hL hh₁ T fI fF hFApplied a b x lam hBelowFind
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (hLamPos i).ne')] at hMk
  have hSumLogBound : (d : ℝ) * sumLogLam + placeWeightSum (LocalFormMatrices.ofPlacewiseRows L T fI fF) a b ≤
      C₃ n R d * discriminantHeight K h₁ :=
    (abs_le.mp hMk).2
  have hSumLogLamLe : sumLogLam ≤ R * h + S₀ + C₃ n R d * discriminantHeight K h₁ := by
    have h2 : (C₃ n R d : ℝ) * discriminantHeight K h₁ ≤ d * (C₃ n R d * discriminantHeight K h₁) :=
      le_mul_of_one_le_left (mul_nonneg hC3Nonneg (by linarith)) hOneLeD
    have : (d : ℝ) * sumLogLam ≤ d * (R * h + S₀ + C₃ n R d * discriminantHeight K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hkPredLt : k - 1 < n := by omega
  set logGap := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, hkPredLt⟩) with hGapDef
  have hGapLower : Real.log (placesNormProduct T) / d + h / ((s : ℝ) + 1) ≤ logGap := hGapLe
  have hDivLeGap : h / ((s : ℝ) + 1) ≤ logGap := by linarith [div_nonneg hLogPlacesNonneg hdNonneg]
  have hGapNonneg : 0 ≤ logGap := le_trans (div_nonneg hhPos.le (by positivity)) hDivLeGap
  obtain ⟨g, π, hgMem, hgTriang, hMatrixNormBound⟩ := hE n R d K hd L h₁ hL hh₁ T fI fF hFApplied a b x lam hBelowFind
  have hgExpand : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, htZero, hgEq⟩ := hgTriang j
      exact ⟨t, htZero, hgEq⟩
  have hStepK := wedge_initial_vectors_unitriangular hgExpand k hk.le
  obtain ⟨ξ, y, hXiNeZero, hXiYProp, hYCond, hXiYRel, hJAux⟩ :=
    hWLe K n k hk g (linear_independent_of_unitriangular_change hBelowFind.1 hgExpand)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (hgMem j).1 i
  have hyIntegral : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, hIndexJ, -, hyc⟩ := hJAux c
    rw [hyc]
    exact is_integral_det _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, hyIntegral c i⟩
  have hLIntegral : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have hDetInfNeZero : ∀ w, (selectedFormsMatrix L (fI w)).det ≠ 0 := fun w => det_ne_zero_of_linear_independent_rows (hFApplied.1 w)
  have hDetFinNeZero : ∀ v ∈ T, (selectedFormsMatrix L (fF v)).det ≠ 0 :=
    fun v hWitness => det_ne_zero_of_linear_independent_rows (hFApplied.2 v hWitness)
  let tailSet : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (fixedCardSubsetEnumeration n (n - k) I a)) = tailSet
  let rat : ℝ := lam ⟨k - 1, hkPredLt⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let extBound : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (cExp n R d * discriminantHeight K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (fixedCardSubsetEnumeration n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I j))) * F w I)
  have hRatPos : 0 < rat := div_pos (hLamPos _) (hLamPos _)
  have hRatLeOne : rat ≤ 1 := (div_le_one (hLamPos _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact hRatPos
    · exact one_pos
  have hExtBoundPos : ∀ w I, 0 < extBound w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => hLamPos _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (fixedCardSubsetEnumeration n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (constant_family_injective2 n (n - k) I)
  have hwy : ∀ w I c, w ((exteriorPowerMatrix (n - k) (selectedFormsMatrix L (fI w)) *ᵥ y c) I) ≤ extBound w I := by
    intro w I c
    obtain ⟨J, hIndexJ, hJProp, hyc⟩ := hJAux c
    rw [hyc, ← (hCB K n (n - k) (selectedFormsMatrix L (fI w)) (selectedFormsMatrix L (fI w))).2.2]
    have hDetAux4 := hDAux K w.1 (n - k)
      (Matrix.of fun a b' => (selectedFormsMatrix L (fI w) *ᵥ g (J.orderEmbOfFin hIndexJ b')) (fixedCardSubsetEnumeration n (n - k) I a))
      (fun a => Real.exp (b w (fixedCardSubsetEnumeration n (n - k) I a)))
      (fun a => lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin hIndexJ b'))
      (Real.exp (cExp n R d * discriminantHeight K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (hLamPos _).le)
      (fun _ => (hLamPos _).le) (fun a b' => by
        have h1 := hMatrixNormBound w ((π w).symm (fixedCardSubsetEnumeration n (n - k) I a)) (J.orderEmbOfFin hIndexJ b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have hMinProd : min (∏ a, lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin hIndexJ b')) ≤
        (∏ a, lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (fixedCardSubsetEnumeration n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ tailSet, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (fixedCardSubsetEnumeration n (n - k) I a)) = tailSet := hc
        have key := prod_mul_le_of_mem_before_tail hkp hOneLeK8 hp1 lam (fun i => (hLamPos i).le) hmono J hIndexJ
          hJProp
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (hLamPos _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (wedge2 (fun b' => selectedFormsMatrix L (fI w) *ᵥ g (J.orderEmbOfFin hIndexJ b')) I)
        = w.1 (Matrix.of fun a b' =>
            (selectedFormsMatrix L (fI w) *ᵥ g (J.orderEmbOfFin hIndexJ b')) (fixedCardSubsetEnumeration n (n - k) I a)).det := rfl
      _ ≤ _ := hDetAux4
      _ ≤ extBound w I := by
        simp only [extBound]
        gcongr
  have hLogFNonpos : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos hRatPos.le hRatLeOne
    · simp
  have hLogExtBoundEq : ∀ w I, Real.log (extBound w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁) + ∑ j, b w (fixedCardSubsetEnumeration n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hExpPowNeZero : Real.exp (cExp n R d * discriminantHeight K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (fixedCardSubsetEnumeration n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => hLamPos _).ne'
    simp only [extBound]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf hExpPowNeZero) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf hExpPowNeZero) hP1, Real.log_mul hf hExpPowNeZero, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (fixedCardSubsetEnumeration n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I j)))
        (fun j _ => (hLamPos _).ne')]
    simp only [Real.log_exp]
    ring
  have hSumLogFLe : ∀ w, ∑ I, Real.log (F w I) ≤ -logGap := fun w => by
    let S : Finset (Fin n) := tailSet.map (π w).toEmbedding
    have hTailCard : tailSet.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, hTailCard]
    have hr : fixedCardSubsetEnumeration n (n - k) (subsetEquivFin n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [fixedCardSubsetEnumeration]
    have hc : cond w (subsetEquivFin n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (fixedCardSubsetEnumeration n (n - k) (subsetEquivFin n (n - k) ⟨S, hS⟩) a)) = tailSet
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => hLogFNonpos w I
    have h2 : Real.log (F w I₀) = -logGap := by
      simp only [F, hI₀, ↓reduceIte, rat, hGapDef]
      rw [← inv_div, Real.log_inv]
    linarith
  have hSumLogLamSubLe : ∀ w I, ∑ j, Real.log (lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I j))) ≤
      sumLogLam - k * Real.log (lam ⟨0, hnPos⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (fixedCardSubsetEnumeration n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = sumLogLam :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, hnPos⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, hnPos⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, hnPos⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hLogLamGeFirst i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have hSumBLe : ∀ w I, ∑ j, b w (fixedCardSubsetEnumeration n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (fixedCardSubsetEnumeration n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have hLogFactLeFact : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hLogSubFactLe : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have hkLeN : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ cExp n R d * discriminantHeight K h₁ := mul_nonneg hcExpNonneg (by linarith)
  have hC3ScaleNonneg : (0 : ℝ) ≤ C₃ n R d * discriminantHeight K h₁ := mul_nonneg hC3Nonneg (by linarith)
  have hAuxSumLe : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (cExp n R d * discriminantHeight K h₁) +
      C₃ n R d * discriminantHeight K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left hh1LeX (Nat.cast_nonneg _)
    have hFactLe2 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have hFactTermLeX : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have hkMulLeN : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hkLeN (by linarith)
    have hkTermLe : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right hkMulLeN hA) (mul_le_mul_of_nonneg_left hFactTermLeX (by positivity))
    have hConstIneq := factorial_exponent_sum_le_product n d (C₃ n R d) (cExp n R d) (by omega)
    have hExpScaleLeX : (n : ℝ) * (cExp n R d * discriminantHeight K h₁) ≤ n * (cExp n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScaleLeX hcExpNonneg) (Nat.cast_nonneg _)
    have hC3ScaleLeX : (C₃ n R d : ℝ) * discriminantHeight K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left hScaleLeX hC3Nonneg
    have hWidthLe : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left hS0LeX (by positivity)
    have hCoeffSumLe : (((n : ℝ) + 1) + n.factorial + n * cExp n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ gBound * X :=
      mul_le_mul_of_nonneg_right (hConstIneq.trans hConstLeG) (by linarith)
    linarith
  have hJPos : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) hhPos
  have hLogExtBoundLe : ∀ w I, Real.log (extBound w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [hLogExtBoundEq]
    have e2 : ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁) ≤ n * (cExp n R d * discriminantHeight K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have hMulLe34 : (k : ℝ) * (-(Real.log (lam ⟨0, hnPos⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) hkNonneg
    linarith [hSumBLe w I, hSumLogLamSubLe w I, hLogFNonpos w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with hIndexJ
  have hJNeZero : J ≠ 0 := hJPos.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (extBound w I) / J
  have hExpCEq : ∀ w I, Real.exp (c w I * J) = extBound w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ hJNeZero, Real.exp_log (hExtBoundPos w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one hJPos).mpr (hLogExtBoundLe w I)
  have hper : ∀ w, ∑ I, Real.log (extBound w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * sumLogLam - logGap := fun w => by
    rw [Finset.sum_congr rfl fun I _ => hLogExtBoundEq w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sum_sum_constant_family_eq_choose_mul_sum hp1 (b w)
    have hSumEq16 : ∑ r, Real.log (lam ((π w).symm r)) = sumLogLam :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (fixedCardSubsetEnumeration n (n - k) I j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * sumLogLam := by
      rw [← hSumEq16]
      exact sum_sum_constant_family_eq_choose_mul_sum hp1 fun r => Real.log (lam ((π w).symm r))
    have := hSumLogFLe w
    linarith
  have hSumMultEqD : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (fixedCardSubsetEnumeration n (n - k) I j)
  have hFinSumEq : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (placeNorm2 v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (fixedCardSubsetEnumeration n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sum_sum_constant_family_eq_choose_mul_sum hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, placeNorm2]
    rw [hs]
    ring
  have hInfSumMulEq : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (extBound w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ hJNeZero]
  have hInfSumLe : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (extBound w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁)) + ((n - 1).choose (n - k - 1) : ℝ) * sumLogLam - logGap) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (extBound w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁)) + ((n - 1).choose (n - k - 1) : ℝ) * sumLogLam - logGap) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hSumMultEqD] at hsum
    linarith [hsum]
  have hDiffEq : placeWeightSum (LocalFormMatrices.ofPlacewiseRows L T fI fF) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (placeNorm2 v) := rfl
  have hChooseTermLe : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁)) ≤ n.factorial * (1 + cExp n R d * discriminantHeight K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast choose_mul_factorial_le_factorial (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have hSumEq16 : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have hChooseNonneg : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have hChooseLogFactLe : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 hChooseNonneg) e1
    have hChooseSubLe : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left hSumEq16 hChooseNonneg) e1
    have hMulLe34 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁) ≤
        n.factorial * (cExp n R d * discriminantHeight K h₁) := mul_le_mul_of_nonneg_right hChooseSubLe hCs
    linarith
  have hPredChooseLe : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      choose_mul_factorial_le_factorial (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have hSumEq16 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans hSumEq16
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * discriminantHeight K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * discriminantHeight K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + cExp n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left hChooseTermLe hdNonneg
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * discriminantHeight K h₁) ≤
          n.factorial * (C₃ n R d * discriminantHeight K h₁) := mul_le_mul_of_nonneg_right hPredChooseLe hC3ScaleNonneg
      have hFactC3Le : (n.factorial : ℝ) * (C₃ n R d * discriminantHeight K h₁) ≤
          d * (n.factorial * (C₃ n R d * discriminantHeight K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) hC3ScaleNonneg) hOneLeD
      have hScaleSumLe : 1 + cExp n R d * discriminantHeight K h₁ + C₃ n R d * discriminantHeight K h₁ ≤
          ((C₃ n R d : ℝ) + cExp n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left hScaleLeX hcExpNonneg, mul_le_mul_of_nonneg_left hScaleLeX hC3Nonneg]
      have hdFactSumLe : (d : ℝ) * (n.factorial * (1 + cExp n R d * discriminantHeight K h₁ + C₃ n R d * discriminantHeight K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + cExp n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScaleSumLe (by positivity)) hdNonneg
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + cExp n R d + 1) * X))) ≤
        d * (gBound * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFactorLeG (by linarith : (0 : ℝ) ≤ X))
        hdNonneg
      linarith
    have hSumEq16 : (d : ℝ) * (gBound * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX hdNonneg
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have hCastAddOneEq : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have hTotalSumLe : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (placesNormProduct T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [hInfSumMulEq, hFinSumEq, hCastAddOneEq]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [hIndexJ]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have hTwoSPos : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (cExp n R d * discriminantHeight K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * discriminantHeight K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ hTwoSPos]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (placesNormProduct T) ≤ d * logGap := by
      have e1 := mul_le_mul_of_nonneg_left hGapLower hdNonneg
      have e2 : (d : ℝ) * (Real.log (placesNormProduct T) / d) = Real.log (placesNormProduct T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have hDivTwoEq : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have hmMulLe := mul_le_mul_of_nonneg_left hSumLogBound hm0
    rw [hDiffEq] at hmMulLe
    linarith [hInfSumLe, g1, g2, hDivTwoEq, hmMulLe]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - finiteExponentExcessSum T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := sum_exponent_log_norm_le_excess_add_log T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (blockMatrixRow (integralCompoundMatrixFamily L hLIntegral (n - k)) (finFunctionFinEquiv (fF v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v hWitness I c'
    rw [eval_matrix_row_eq_compound_mul_vec hCB L hLIntegral (n - k) (fF v) (hDetFinNeZero v hWitness)]
    obtain ⟨J, hIndexJ, -, hyc⟩ := hJAux c'
    change v ((exteriorPowerMatrix (n - k) (selectedFormsMatrix L (fF v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (selectedFormsMatrix L (fF v)) (selectedFormsMatrix L (fF v))).2.2]
    have hDetAux4 := hUProp K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (selectedFormsMatrix L (fF v) *ᵥ g (J.orderEmbOfFin hIndexJ b')) (fixedCardSubsetEnumeration n (n - k) I i))
      (fun i => placeNorm2 v ^ (-(a v (fixedCardSubsetEnumeration n (n - k) I i) : ℤ)))
      (fun i b' => (hgMem (J.orderEmbOfFin hIndexJ b')).2 v hWitness _)
    calc v (wedge2 (fun b' => selectedFormsMatrix L (fF v) *ᵥ g (J.orderEmbOfFin hIndexJ b')) I)
        = v.1 (Matrix.of fun i b' =>
            (selectedFormsMatrix L (fF v) *ᵥ g (J.orderEmbOfFin hIndexJ b')) (fixedCardSubsetEnumeration n (n - k) I i)).det := rfl
      _ ≤ _ := hDetAux4
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [placeNorm2, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hcIndMulLe : (cInd (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      matrixDiscriminantHeight (integralCompoundMatrixFamily L hLIntegral (n - k)) ≤ J := by
    have hcIndEqAux : (cInd (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = auxConst := by
      rw [Nat.choose_symm hk.le]
    rw [hcIndEqAux]
    have hB : matrixFamilyHouse (integralCompoundMatrixFamily L hLIntegral (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) * h₁) :=
      compound_matrix_family_house_le hL hh₁ (n - k)
    have hB1 : 1 ≤ matrixFamilyHouse (integralCompoundMatrixFamily L hLIntegral (n - k)) := le_max_left _ _
    have hLogExtLe : Real.log (matrixFamilyHouse (integralCompoundMatrixFamily L hLIntegral (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) hh1LeX hh₁ (Nat.cast_nonneg _)
    have hnLeFact : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have hExtScaleLe : matrixDiscriminantHeight (integralCompoundMatrixFamily L hLIntegral (n - k)) ≤ 2 *
        ((n.factorial : ℝ) + 1) * X := by
      unfold matrixDiscriminantHeight
      have hFactLe2 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have hnXLeFactX : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right hnLeFact (by linarith)
      have hDiscrLeX : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, discriminantHeight]
        linarith
      linarith
    calc (auxConst : ℝ) * matrixDiscriminantHeight (integralCompoundMatrixFamily L hLIntegral (n - k)) ≤
        auxConst * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left hExtScaleLe hAuxConstNonneg
      _ = 2 * (((n.factorial : ℝ) + 1) * auxConst) * X := by ring
      _ ≤ 2 * gBound * X := by
          have := mul_le_mul_of_nonneg_right hFactAuxLeG (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [hIndexJ]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this hhPos.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (two_le_choose_sub hk hOneLeK8)
    K hd (integralCompoundMatrixFamily L hLIntegral (n - k)) (compound_matrix_family_det_ne_zero L hLIntegral (n - k)) T
    (fun w => finFunctionFinEquiv (fI w)) (fun v => finFunctionFinEquiv (fF v)) y' hYCond c a' J hc1
    (fun w I c' => by
      rw [hExpCEq, eval_matrix_row_eq_compound_mul_vec hCB L hLIntegral (n - k) (fI w) (hDetInfNeZero w)]
      exact hwy w I c')
    hfin hvol hcIndMulLe ξ hXiNeZero hXiYRel
  rw [hXiYProp, hStepK] at hres
  exact hres

end ArithmeticCore.Roth2.Subspace2
