/- Reading edition
Gives local absolute-value bounds for tangent minors in chart coordinates. It uses
nonarchimedean sum bounds, a nonzero shift q or 1+q of bounded size, and explicit
evaluations of chart coordinate formulas.
-/

module
public import P.Consequences.C.ChartChangeOfTangentForms
public import P.Consequences.D.DeterminantOfProductExpansion
public import P.Consequences.L.LocalPolynomialEvaluationBounds
public import P.Consequences.T.TangentExtensionByCoordinateRatios
public import P.Consequences.E.EvaluatedCotangentTangentMinor
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import P.Consequences.E.EvaluationAfterParameterSpecialization
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField MvPolynomial ArithmeticCore.V.Vojta

private lemma abs_sum_le_of_nonarchimedean5 {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma exists_nonzero_bounded_shift {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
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

private lemma extended_point_ratio_coord {ι F : Type} [Field F] (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (b l : Fin (r + 1)) (β : Bool) :
    ratioExtensionPoint T x z (ratioVariable T b l β) = bif β then 1 + z l / z b else z l / z b := by
  cases β <;> rfl

private lemma extended_tangent_ratio_coord {ι F : Type} [DecidableEq ι] [Field F] (T : Finset ι) {r : ℕ}
    (v : T → ι → F) (indexedWittVariables : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (s : T) (b l : Fin (r + 1))
    (β : Bool) :
    ratioExtensionTangent T v indexedWittVariables z s (ratioVariable T b l β) = (v s (indexedWittVariables l) - z l / z b * v s (indexedWittVariables b)) / z b := by
  cases β <;> rfl

theorem exists_tangent_log_minor_bound {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {Index3 : Type} [Fintype Index3] {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} {deg : Index3 → ℕ}
    (hRhoHeight : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : CotangentGenerators ρ) (hD : DataOfSize2 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzOne2 : z o = 1)
    {ι : Type} [DecidableEq ι] (T : Finset ι) (x : ι → F) (indexedWittVariables : Fin (r + 1) → ι)
    (v : T → ι → F) (hVZero : ∀ s, ArithmeticCore.Specialization16.IsTangentData ρ z (fun l => v s (indexedWittVariables l)))
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g) (hI₀ : evaluatedCotangentMinor ω z o v indexedWittVariables ν I₀ ≠ 0)
    (abv : AbsoluteValue F ℝ) :
    ∃ J : T → T ⊕ RatioExtensionIndex ι T r, tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) J ≠ 0 ∧
      (IsNonarchimedean abv → ∀ t, abv (ratioExtensionPoint T x z (J t)) = 1) ∧
      ∀ I : Fin n → Fin ω.g,
        abv (evaluatedCotangentMinor ω z o v indexedWittVariables ν I) ≤
            ((r + 1) * 2 ^ (g + 1) * max 1 (abv (algebraMap k F θ)) ^ g) ^ n *
              abv (tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) J) ∧
          (IsNonarchimedean abv → abv (evaluatedCotangentMinor ω z o v indexedWittVariables ν I) ≤
            max 1 (abv (algebraMap k F θ)) ^ (g * n) *
              abv (tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) J)) := by
  set R := max 1 (abv (algebraMap k F θ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRBound : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun l => abv (z l)) Finset.univ_nonempty
  have hZbBound : 1 ≤ abv (z b) := by simpa [hzOne2] using hb o (Finset.mem_univ o)
  have hzb : z b ≠ 0 := abv.pos_iff.mp (one_pos.trans_le hZbBound)
  have hq (l) : abv (z l / z b) ≤ 1 := by
    rw [map_div₀, div_le_one (one_pos.trans_le hZbBound)]
    exact hb l (Finset.mem_univ l)
  choose β hβ using fun l => exists_nonzero_bounded_shift abv (hq l)
  obtain ⟨U, hU⟩ : ∃ U : Fin (r + 1) → T ⊕ RatioExtensionIndex ι T r, ∀ l, U l = ratioVariable T b l (β l) :=
    ⟨_, fun _ => rfl⟩
  have hEvalU3 (l) : ratioExtensionPoint T x z (U l) = bif β l then 1 + z l / z b else z l / z b := by
    rw [hU, extended_point_ratio_coord]
  have hUne (l) : ratioExtensionPoint T x z (U l) ≠ 0 := by
    rw [hEvalU3]
    exact (hβ l).1
  obtain ⟨frame, hframe⟩ : ∃ frame : (Fin n → Fin (r + 1)) → T → T ⊕ RatioExtensionIndex ι T r,
      ∀ J t, frame J t = U (J (ν.symm t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨jac, hJac⟩ : ∃ jac : (Fin n → Fin (r + 1)) → F,
      ∀ J, jac J = tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) (frame J) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coef, hCoeffBound⟩ : ∃ coef : Fin ω.g → Fin (r + 1) → F,
      ∀ a l, coef a l = aeval (fun j => z j / z b) (ω.c a b l) * ratioExtensionPoint T x z (U l) :=
    ⟨_, fun _ _ => rfl⟩
  have hExpansion23 (I) : evaluatedCotangentMinor ω z o v indexedWittVariables ν I =
      ∑ J : Fin n → Fin (r + 1), (∏ i, coef (I i) (J i)) * jac J := by
    obtain ⟨logDerivVector, hCardMulBound⟩ : ∃ logDerivVector : Fin (r + 1) → Fin n → F,
        ∀ l s, logDerivVector l s = ratioExtensionTangent T v indexedWittVariables z (ν s) (U l) / ratioExtensionPoint T x z (U l) :=
      ⟨_, fun _ _ => rfl⟩
    have hentry : (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (indexedWittVariables l)) =
        Matrix.of fun i s => ∑ l, coef (I i) l * logDerivVector l s := by
      ext i s
      simp only [Matrix.of_apply]
      rw [tangent_form_eval_change_chart hRhoHeight ω z o b hzOne2 hzb (fun l => v (ν s) (indexedWittVariables l)) (hVZero (ν s)) (I i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hNonzero := hUne l
      rw [hCoeffBound, hCardMulBound, hU l, extended_tangent_ratio_coord, ← hU l]
      field_simp
    unfold evaluatedCotangentMinor
    rw [hentry, det_mul_eq_sum_prod_det]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [hJac, tangentLogMinor, ← Matrix.det_submatrix_equiv_self ν.symm, ← Matrix.det_transpose]
    congr 1
    ext s t
    simp [hCardMulBound, hframe]
  have hEvalCoeffBound (a l) : abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ 2 ^ g * R ^ g ∧
      (IsNonarchimedean abv → abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ R ^ g) := by
    obtain ⟨p, hp, homogeneous_eq_span_variable_pow⟩ := hD.exists_bounded_specialisation_eq_coeff a b l
    have hy (i : Option (Fin (r + 1))) :
        abv ((fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) i) ≤
          R := by
      rcases i with _ | j
      · exact le_max_right _ _
      · exact (hq j).trans hR1
    have he : aeval (fun j => z j / z b) (ω.c a b l) =
        aeval (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b))
          p := by
      rw [← homogeneous_eq_span_variable_pow, aeval_eq_aeval_specialise θ p
        (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) rfl]
      rfl
    rw [he]
    exact ⟨abs_aeval_le_of_bounded abv hp _ hR1 hy,
      fun hna => abs_aeval_le_pow_of_nonarchimedean abv hna hp _ hR1 hy⟩
  have hCoefBound (a l) : abv (coef a l) ≤ 2 ^ (g + 1) * R ^ g ∧
      (IsNonarchimedean abv → abv (coef a l) ≤ R ^ g) := by
    have hu := hβ l
    rw [← hEvalU3] at hu
    rw [hCoeffBound, map_mul]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ 2 ^ g * R ^ g * 2 :=
            mul_le_mul (hEvalCoeffBound a l).1 hu.2.1 (abv.nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hu.2.2 hna, mul_one]
      exact (hEvalCoeffBound a l).2 hna
  obtain ⟨maxJacIndex, -, hJMax⟩ :=
    Finset.exists_max_image Finset.univ (fun J => abv (jac J)) Finset.univ_nonempty
  have hbound (I : Fin n → Fin ω.g) :
      abv (evaluatedCotangentMinor ω z o v indexedWittVariables ν I) ≤ ((r + 1) * 2 ^ (g + 1) * R ^ g) ^ n * abv (jac maxJacIndex) ∧
        (IsNonarchimedean abv →
          abv (evaluatedCotangentMinor ω z o v indexedWittVariables ν I) ≤ R ^ (g * n) * abv (jac maxJacIndex)) := by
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
    · refine abs_sum_le_of_nonarchimedean5 hna _ _ (by positivity) fun J _ => ?_
      rw [map_mul, map_prod, pow_mul]
      refine mul_le_mul ?_ (hJMax J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
      calc _ ≤ ∏ _i : Fin n, R ^ g :=
            Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (hCoefBound _ _).2 hna)
        _ = _ := by simp
  refine ⟨frame maxJacIndex, fun h0 => ?_, fun hna t => ?_, fun I => ?_⟩
  · have h1 := (hbound I₀).1
    rw [hJac, h0, map_zero, mul_zero] at h1
    exact hI₀ (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  · rw [hframe, hEvalU3]
    exact (hβ _).2.2 hna
  · rw [← hJac]
    exact hbound I

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
