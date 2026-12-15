/- Reading edition
Uses chart changes and shifted coordinate ratios to bound determinants of logarithmic form
evaluations by tangent logarithmic minors at an absolute value.
-/

module
public import P.Consequences.C.CotangentGeneratorsOnEmptyLocus
public import P.Consequences.T.TangentMinorLocalBoundEstimates
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightEstimates
open NumberField MvPolynomial ArithmeticCore.V.Vojta GeneratedCotangent2 GeneratedCotangent2.LocalHeightEstimates

variable {k : Type} [Field k] {r : ℕ} {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}

theorem tangent_form_eval_change_chart {F : Type} [Field F] [Algebra k F] (ω : importedLogForms ρ)
    (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (hzOne2 : z o = 1) (ho : ω.Λ o = ∅) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : ArithmeticCore.Specialization16.IsTangentData ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) *
        ((y l - z l / z b * y b) / z b) := by
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => (hy.2 i).1
  have hzoNe : z o ≠ 0 := by rw [hzOne2]; exact one_ne_zero
  have hint : Interior2 ω.Λ z := ⟨o, ho, hzoNe⟩
  have hGlue := ω.glue F z y hy hint a o b hzoNe hzb
  have hMemRadical := ω.linearRelation2 F z hz hint a b hzb
  simp only [logValue2, ho, Finset.notMem_empty, if_false, mul_one, hzOne2, one_pow, div_one] at hGlue
  rw [logValue2, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hzb)] at hMemRadical
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) *
        ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) *
          ∑ l, aeval z (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).aeval_const_mul]
    ring
  rw [hGlue, hR, hMemRadical, mul_zero, sub_zero, inv_pow, pow_succ]
  field_simp

private lemma abs_sum_le_of_nonarchimedean2 {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma exists_nonzero_shift_abs_le_two {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have hqLower : q = -1 := by linear_combination h0
      simp [hqLower] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma extended_coord_shifted_ratio {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (z : Fin (r + 1) → F) (b l : Fin (r + 1)) (β : Bool) :
    ratioExtensionPoint T x z (ratioVariable T b l β) = bif β then 1 + z l / z b else z l / z b := by
  cases β <;> rfl

private lemma extended_tangent_shifted_ratio {ι F : Type} [DecidableEq ι] [Field F] (T : Finset ι)
    (v : T → ι → F) (indexedWittVariables : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (s : T) (b l : Fin (r + 1))
    (β : Bool) :
    ratioExtensionTangent T v indexedWittVariables z s (ratioVariable T b l β) = (v s (indexedWittVariables l) - z l / z b * v s (indexedWittVariables b)) / z b := by
  cases β <;> rfl

theorem exists_tangent_log_minor_bound {g : ℕ} [NumberField k] {θ : k} [Fintype Index3] (ω : importedLogForms ρ)
    (hD : LogCotangent2.DataOfSize2 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) (hzOne2 : z o = 1) (ho : ω.Λ o = ∅) (hz : ∀ i, aeval z (ρ i) = 0)
    {ι : Type} [DecidableEq ι] (T : Finset ι) (x : ι → F) (indexedWittVariables : Fin (r + 1) → ι)
    (v : T → ι → F) (hVZero : ∀ s, ArithmeticCore.Specialization16.IsTangentData ρ z (fun l => v s (indexedWittVariables l)))
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (hI₀ : evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν I₀ ≠ 0) (abv : AbsoluteValue F ℝ) :
    ∃ J : T → T ⊕ RatioExtensionIndex ι T r, tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) J ≠ 0 ∧
      (∀ t, ratioExtensionPoint T x z (J t) ≠ 0) ∧ (IsNonarchimedean abv → (∃ t, abv (ratioExtensionPoint T x z (J t)) ≠ 1) →
        ∀ o', ω.Λ o' = ∅ → ∃ j, abv (z o') < abv (z j)) ∧
      ∀ I : Fin n → Fin ω.g,
        abv (evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν I) ≤
            ((r + 1) * 2 ^ (g + 1) * max 1 (abv (algebraMap k F θ)) ^ g) ^ n *
              abv (tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) J) ∧
          (IsNonarchimedean abv → abv (evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν I) ≤
            max 1 (abv (algebraMap k F θ)) ^ (g * n) *
              abv (tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) J)) := by
  classical
  set R := max 1 (abv (algebraMap k F θ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRBound : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨b, hb, hBLambdaNonneg⟩ : ∃ b, (∀ l, abv (z l) ≤ abv (z b)) ∧
      (ω.Λ b ≠ ∅ → ∀ o', ω.Λ o' = ∅ → ∃ j, abv (z o') < abv (z j)) := by
    by_cases h : ∃ b, ω.Λ b = ∅ ∧ ∀ l, abv (z l) ≤ abv (z b)
    · obtain ⟨b, hNonneg6, hb⟩ := h
      exact ⟨b, hb, fun h' => (h' hNonneg6).elim⟩
    · obtain ⟨b, -, hb⟩ :=
        Finset.exists_max_image Finset.univ (fun l => abv (z l)) Finset.univ_nonempty
      refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
      by_contra hc
      push_neg at hc
      exact h ⟨o', ho', hc⟩
  have hZbBound : 1 ≤ abv (z b) := by simpa [hzOne2] using hb o
  have hzb : z b ≠ 0 := abv.pos_iff.mp (one_pos.trans_le hZbBound)
  have hint : Interior2 ω.Λ z := ⟨o, ho, by rw [hzOne2]; exact one_ne_zero⟩
  have hq (l) : abv (z l / z b) ≤ 1 := by
    rw [map_div₀, div_le_one (one_pos.trans_le hZbBound)]
    exact hb l
  have hZetaAux2 (l) : ∃ β : Bool, (bif β then 1 + z l / z b else z l / z b) ≠ 0 ∧
      abv (bif β then 1 + z l / z b else z l / z b) ≤ 2 ∧
      (l ∉ ω.Λ b → IsNonarchimedean abv → abv (bif β then 1 + z l / z b else z l / z b) = 1) ∧
      (l ∈ ω.Λ b → β = false) := by
    by_cases hl : l ∈ ω.Λ b
    · refine ⟨false, ?_, ?_, fun h => (h hl).elim, fun _ => rfl⟩
      · simp only [Bool.cond_false]
        exact div_ne_zero (ω.unit F z hz hint b hzb l hl) hzb
      · simp only [Bool.cond_false]
        linarith [hq l]
    · obtain ⟨β, h1, h2, h3⟩ := exists_nonzero_shift_abs_le_two abv (hq l)
      exact ⟨β, h1, h2, fun _ => h3, fun h => (hl h).elim⟩
  choose β hβ using hZetaAux2
  obtain ⟨U, hU⟩ : ∃ U : Fin (r + 1) → T ⊕ RatioExtensionIndex ι T r, ∀ l, U l = ratioVariable T b l (β l) :=
    ⟨_, fun _ => rfl⟩
  have hEvalU3 (l) : ratioExtensionPoint T x z (U l) = bif β l then 1 + z l / z b else z l / z b := by
    rw [hU, extended_coord_shifted_ratio]
  have hUne (l) : ratioExtensionPoint T x z (U l) ≠ 0 := by
    rw [hEvalU3]
    exact (hβ l).1
  obtain ⟨frame, hframe⟩ : ∃ frame : (Fin n → Fin (r + 1)) → T → T ⊕ RatioExtensionIndex ι T r,
      ∀ J t, frame J t = U (J (ν.symm t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨jac, hJac⟩ : ∃ jac : (Fin n → Fin (r + 1)) → F,
      ∀ J, jac J = tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) (frame J) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coef, hCoeffBound⟩ : ∃ coef : Fin ω.g → Fin (r + 1) → F, ∀ a l, coef a l =
      aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then 1 else ratioExtensionPoint T x z (U l)) :=
    ⟨_, fun _ _ => rfl⟩
  have hExpansion23 (I) : evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν I =
      ∑ J : Fin n → Fin (r + 1), (∏ i, coef (I i) (J i)) * jac J := by
    obtain ⟨logDerivVector, hCardMulBound⟩ : ∃ logDerivVector : Fin (r + 1) → Fin n → F,
        ∀ l s, logDerivVector l s = ratioExtensionTangent T v indexedWittVariables z (ν s) (U l) / ratioExtensionPoint T x z (U l) :=
      ⟨_, fun _ _ => rfl⟩
    have hentry : (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (indexedWittVariables l)) =
        Matrix.of fun i s => ∑ l, coef (I i) l * logDerivVector l s := by
      ext i s
      simp only [Matrix.of_apply]
      rw [tangent_form_eval_change_chart ω z o b hzOne2 ho hzb (fun l => v (ν s) (indexedWittVariables l)) (hVZero (ν s)) (I i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hNonzero := hUne l
      rw [hCoeffBound, hCardMulBound, hU l, extended_tangent_shifted_ratio, ← hU l]
      by_cases hl : l ∈ ω.Λ b
      · have hz4 : z l ≠ 0 := ω.unit F z hz hint b hzb l hl
        rw [if_pos hl, if_pos hl, hEvalU3 l, (hβ l).2.2.2 hl]
        simp only [Bool.cond_false]
        field_simp
      · rw [if_neg hl, if_neg hl]
        field_simp
    unfold evaluatedCotangentMinor
    rw [show (ω.Interface.c) = ω.c from rfl, hentry, det_mul_eq_sum_prod_det]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [hJac, tangentLogMinor, ← Matrix.det_submatrix_equiv_self ν.symm, ← Matrix.det_transpose]
    congr 1
    ext s t
    simp [hCardMulBound, hframe]
  have hEvalCoeffBound (a l) : abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ 2 ^ g * R ^ g ∧
      (IsNonarchimedean abv → abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ R ^ g) := by
    obtain ⟨p, hp, homogeneous_eq_span_variable_pow⟩ := hD.Interface.exists_bounded_specialisation_eq_coeff a b l
    have hy (i : Option (Fin (r + 1))) :
        abv ((fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) i) ≤
          R := by
      rcases i with _ | j
      · exact le_max_right _ _
      · exact (hq j).trans hR1
    have he : aeval (fun j => z j / z b) (ω.c a b l) =
        aeval (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b))
          p := by
      rw [show ω.c a b l = ω.Interface.c a b l from rfl, ← homogeneous_eq_span_variable_pow, aeval_eq_aeval_specialise θ p
        (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) rfl]
      rfl
    rw [he]
    exact ⟨abs_aeval_le_of_bounded abv hp _ hR1 hy,
      fun hna => abs_aeval_le_pow_of_nonarchimedean abv hna hp _ hR1 hy⟩
  have hCoefBound (a l) : abv (coef a l) ≤ 2 ^ (g + 1) * R ^ g ∧
      (IsNonarchimedean abv → abv (coef a l) ≤ R ^ g) := by
    have hc := hEvalCoeffBound a l
    have hgAux : 0 ≤ 2 ^ g * R ^ g := by positivity
    rw [hCoeffBound, map_mul]
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos hl, map_one, mul_one]
      refine ⟨hc.1.trans ?_, hc.2⟩
      rw [pow_succ]
      nlinarith
    · rw [if_neg hl]
      have hu := hβ l
      rw [← hEvalU3] at hu
      refine ⟨?_, fun hna => ?_⟩
      · calc _ ≤ 2 ^ g * R ^ g * 2 :=
              mul_le_mul hc.1 hu.2.1 (abv.nonneg _) hgAux
          _ = _ := by ring
      · rw [hu.2.2.1 hl hna, mul_one]
        exact hc.2 hna
  obtain ⟨maxJacIndex, -, hJMax⟩ :=
    Finset.exists_max_image Finset.univ (fun J => abv (jac J)) Finset.univ_nonempty
  have hbound (I : Fin n → Fin ω.g) :
      abv (evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν I) ≤
          ((r + 1) * 2 ^ (g + 1) * R ^ g) ^ n * abv (jac maxJacIndex) ∧
        (IsNonarchimedean abv →
          abv (evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν I) ≤ R ^ (g * n) * abv (jac maxJacIndex)) := by
    rw [hExpansion23]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ J : Fin n → Fin (r + 1), abv ((∏ i, coef (I i) (J i)) * jac J) :=
            abv.sum_le _ _
        _ ≤ ∑ _J : Fin n → Fin (r + 1), (2 ^ (g + 1) * R ^ g) ^ n * abv (jac maxJacIndex) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [map_mul, map_prod]
          refine mul_le_mul ?_ (hJMax J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
          calc _ ≤ ∏ _i : Fin n, 2 ^ (g + 1) * R ^ g :=
                Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (hCoefBound _ _).1)
            _ = _ := by simp
        _ = ((r + 1 : ℕ) : ℝ) ^ n * (2 ^ (g + 1) * R ^ g) ^ n * abv (jac maxJacIndex) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
        _ = _ := by
          rw [← mul_pow]
          congr 2
          push_cast
          ring
    · refine abs_sum_le_of_nonarchimedean2 hna _ _ (by positivity) fun J _ => ?_
      rw [map_mul, map_prod, pow_mul]
      refine mul_le_mul ?_ (hJMax J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
      calc _ ≤ ∏ _i : Fin n, R ^ g :=
            Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (hCoefBound _ _).2 hna)
        _ = _ := by simp
  refine ⟨frame maxJacIndex, fun h0 => ?_, fun t => ?_, fun hna ⟨t, ht⟩ o' ho' => ?_, fun I => ?_⟩
  · have h1 := (hbound I₀).1
    rw [hJac, h0, map_zero, mul_zero] at h1
    exact hI₀ (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  · rw [hframe]
    exact hUne _
  · by_cases hNonneg6 : ω.Λ b = ∅
    · refine (ht ?_).elim
      rw [hframe, hEvalU3]
      exact (hβ _).2.2.1 (by rw [hNonneg6]; exact Finset.notMem_empty _) hna
    · exact hBLambdaNonneg hNonneg6 o' ho'
  · rw [← hJac]
    exact hbound I

end ArithmeticResults.LogCotangent2.LocalHeightEstimates
