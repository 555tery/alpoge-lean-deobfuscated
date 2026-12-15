/- Reading edition
Packages residue and point evaluations as algebra homomorphisms, relates them on
homogeneous polynomials to discriminant scaled coordinates, and combines these to prove
homogeneous quotient decay bounds along a period locus.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds
import P.Hyperbolicity.P.PeriodPointPolynomialSpecialization
import P.Hyperbolicity.V.ValuativeDominationAndHomogeneousRelationsPart2
import P.Hyperbolicity.H.HomogenizedSubstitutionPolynomials

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.HomogeneousDecayBounds

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem alg_hom_map_aeval2 {R L : Type} [CommRing R] [Algebra k R] [CommRing L] [Algebra k L] (φ : R →ₐ[k]
    L)
    {N : ℕ} (S : Fin N → R) (P : MvPolynomial (Fin N) k) : φ (aeval S P) = aeval (fun i => φ (S i))
        P := by
  rw [← AlgHom.comp_apply, comp_aeval]

def residueEvalAlgHom (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] K :=
  { evalParamsVarsHom ξ t with
    commutes' := fun c => by
      change evalParamsVarsHom ξ t (algebraMap k _ c) = _
      rw [Polynomial.algebraMap_apply, residue_hom_eq_fraction_value, fraction_value_C]
      exact AlgHom.commutes _ _ }

theorem residueEvalAlgHom_apply (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    residueEvalAlgHom ξ t S = evalParamsVarsHom ξ t S := rfl

theorem residueHom_C (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    evalParamsVarsHom ξ t (Polynomial.C h) = aeval ξ h := fraction_value_C ξ t h

def lift {ι : Type} (a : Fin n → ι) (b : ι) (S : Polynomial (MvPolynomial (Fin n) k)) : MvPolynomial
    ι k :=
  S.eval₂ (rename a).toRingHom (X b)

theorem aeval_lift_eq_eval_two {ι L : Type} [CommRing L] [Algebra k L] (f : ι → L) (a : Fin n → ι) (b : ι)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    aeval f (lift a b S) = S.eval₂ (aeval (f ∘ a)).toRingHom (f b) := by
  change (aeval f).toRingHom (S.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun q => by simp [aeval_rename]
  · simp

variable [Algebra k ℂ]

def pointEvalAlgHom2 (p : ComplexVec n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] ℂ :=
  { evalAtPointHom p with
    commutes' := fun c => by
      change evalAtPointHom p (algebraMap k _ c) = _
      simp [evalAtPointHom, Polynomial.algebraMap_apply] }

theorem pointEvalAlgHom_apply (p : ComplexVec n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    pointEvalAlgHom2 p S = evalAtPointHom p S := rfl

theorem variable_change_point_hom_const (p : ComplexVec n × ℂ) (h : MvPolynomial (Fin n) k) :
    evalAtPointHom p (Polynomial.C h) = aeval p.1 h := by
  simp [evalAtPointHom]

theorem eval_map_algebra_map_eq_aeval {N : ℕ} (y : ComplexVec N) (P : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) P) = aeval y P := by
  rw [eval_map, aeval_def]

theorem eval_ne_zero2 {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}
    (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, hdvd⟩, -⟩ := hDataZ
  intro h0
  have hΔ : Δ ≠ 0 := by
    rintro rfl
    exact Z.hDisc7 (by rw [hdisc, map_zero])
  have hd : P ∣ Polynomial.C Δ := (hdvd _).1 (by rw [fraction_value_C]; exact h0)
  have hdeg : P.natDegree = Z.eqn.natDegree := by
    rw [hP, complexifyPolynomial, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)]
  have h := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hΔ)
  rw [Polynomial.natDegree_C, hdeg] at h
  exact Z.degree_pos.ne' (Nat.le_zero.mp h)

section ValuationLogChartInputs

variable {M : ℕ} {C : Cone (M + 1) n} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z :
    PeriodRepresentation n}
  {u : PeriodFrame C Z} {x : Fin (M + 1) → K} {S : Fin (M + 1) → Polynomial (MvPolynomial (Fin n)
      k)}

omit [Algebra k ℂ] in
theorem residueHom_numerator_eq (hS : ∀ i, evalPolynomialAtParams ξ t (S i) = aeval ξ Δ * x i) (i : Fin (M + 1)) :
    evalParamsVarsHom ξ t (S i) = aeval ξ Δ * x i := hS i

omit [Algebra k ℂ] in
theorem residueHom_aeval_homogeneous (hS : ∀ i, evalPolynomialAtParams ξ t (S i) = aeval ξ Δ * x i) {e : ℕ} {P : MvPolynomial
    (Fin (M + 1)) k}
    (hP : P.IsHomogeneous e) : evalParamsVarsHom ξ t (aeval S P) = aeval ξ Δ ^ e * aeval x P := by
  rw [← residueEvalAlgHom_apply, alg_hom_map_aeval2]
  simp only [residueEvalAlgHom_apply, residueHom_numerator_eq hS]
  exact aeval_mul_of_is_homogeneous12 hP _ x

theorem pointEval_numerator_eq (he : u.e = 1) (hnum : ∀ i, u.num 0 i = complexifyPolynomial (S i)) {p : ComplexVec n × ℂ} (hp :
    p ∈ Z.periodPoints2)
    (i : Fin (M + 1)) : evalAtPointHom p (S i) = eval p.1 Z.additional_joint_input_proof * u.trivialAbelianVariety p i := by
  have h : u.trivialAbelianVariety p i = evalAtPointHom p (S i) / eval p.1 Z.additional_joint_input_proof := by
    simp only [PeriodFrame.trivialAbelianVariety, PeriodRepresentation.ratio_const_of_sq_eq, he, pow_one, hnum, point_eval_eq_eval_complexification]
  rw [h, mul_div_cancel₀ _ hp.2]

theorem pointEval_aeval_homogeneous (he : u.e = 1) (hnum : ∀ i, u.num 0 i = complexifyPolynomial (S i)) {p : ComplexVec n × ℂ}
    (hp : p ∈ Z.periodPoints2) {e : ℕ} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous e) :
    evalAtPointHom p (aeval S P) = eval p.1 Z.additional_joint_input_proof ^ e * eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ) P) := by
  rw [← pointEvalAlgHom_apply, alg_hom_map_aeval2]
  simp only [pointEvalAlgHom_apply, pointEval_numerator_eq he hnum hp, eval_map_algebra_map_eq_aeval]
  exact aeval_mul_of_is_homogeneous12 hP _ _

end ValuationLogChartInputs

theorem homogeneous_decay_of_model_data (Y : ImportedModel k K) {C : Cone (Y.M + 1) n} {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n} {u : PeriodFrame C Z} (hC : IsHomogeneousRelationLocus (k := k) Y.x
        C.periodPoints2)
    (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
             k))
    (hnum : ∀ i, u.num 0 i = complexifyPolynomial (S i)) (hS : ∀ i, evalPolynomialAtParams ξ t (S i) = aeval ξ Δ * Y.x i)
    {e : ℕ} {B : MvPolynomial (Fin (Y.M + 1)) k} {F : Fin n ⊕ Fin 3 → MvPolynomial (Fin (Y.M + 1))
        k}
    (hB : B.IsHomogeneous e) (hF : ∀ l, (F l).IsHomogeneous (e + 1)) (hEval54 : aeval Y.x B ≠ 0)
    (hξ : ∀ i, ξ i * aeval Y.x B = aeval Y.x (F (.inl i))) (ht : t * aeval Y.x B = aeval Y.x (F
        (.inr 0)))
    (hd : (aeval ξ Δ)⁻¹ * aeval Y.x B = aeval Y.x (F (.inr 1))) (y : ComplexVec (Y.M + 1)) (hy : y ∈
        C.periodPoints2)
    (hNonzero43 : eval y (map (algebraMap k ℂ) (X 0 * B)) ≠ 0) : ∃ p ∈ Z.periodPoints2, y = y 0 • u.trivialAbelianVariety p := by
  rw [eval_map_algebra_map_eq_aeval] at hNonzero43
  have hy0 : y 0 ≠ 0 := fun h => hNonzero43 (by simp [h])
  have hBAux12 : aeval y B ≠ 0 := fun h => hNonzero43 (by simp [h])
  have hFactorAux5 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  let G : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := Sum.elim F fun i => X
      i * B
  have hG : ∀ l, (G l).IsHomogeneous (e + 1) := by
    rintro (l | i)
    · exact hF l
    · simpa [G, add_comm] using (isHomogeneous_X k i).mul hB
  let w : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → K := fun l => aeval Y.x (G l) / aeval Y.x (X 0 * B)
  let w' : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → ℂ := fun l => aeval y (G l) / aeval y (X 0 * B)
  have tr : ∀ Q₁ Q₂ : MvPolynomial ((Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1)) k,
      aeval w Q₁ = aeval w Q₂ → aeval w' Q₁ = aeval w' Q₂ := by
    intro Q₁ Q₂ h
    have h' := homogenizedSubst_vanishes_on_locus (Q₁ - Q₂) hG hB1 hC hy (by rw [hFactorAux5]; exact hEval54) hNonzero43
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rwa [map_sub, sub_eq_zero] at h'
  let a : Fin n → (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := fun i => .inl (.inl i)
  let b : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 0)
  let d : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 1)
  let p : ComplexVec n × ℂ := (w' ∘ a, w' b)
  have hwa : w ∘ a = ξ := by
    funext i
    change aeval Y.x (F (.inl i)) / aeval Y.x (X 0 * B) = ξ i
    rw [hFactorAux5, ← hξ i, mul_div_cancel_right₀ _ hEval54]
  have hwb : w b = t := by
    change aeval Y.x (F (.inr 0)) / aeval Y.x (X 0 * B) = t
    rw [hFactorAux5, ← ht, mul_div_cancel_right₀ _ hEval54]
  have hVariance : w d = (aeval ξ Δ)⁻¹ := by
    change aeval Y.x (F (.inr 1)) / aeval Y.x (X 0 * B) = _
    rw [hFactorAux5, ← hd, mul_div_cancel_right₀ _ hEval54]
  have hValEq14 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w (lift a b P) = evalPolynomialAtParams ξ t P := fun
      P => by rw [aeval_lift_eq_eval_two, hwa, hwb]; rfl
  have hEval53 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w' (lift a b P) = evalAtPointHom p P := fun
      P => by rw [aeval_lift_eq_eval_two]; rfl
  obtain ⟨P, hP, -, hdvd⟩ := hDataZ.2.1
  have hD := eval_ne_zero2 hDataZ
  have ha : evalAtPointHom p P = 0 := by
    have h := tr (lift a b P) 0 (by rw [hValEq14, map_zero]; exact (hdvd P).2 dvd_rfl)
    rwa [map_zero, hEval53] at h
  have hb' : evalAtPointHom p (Polynomial.C Δ) * w' d = 1 := by
    have h := tr (lift a b (Polynomial.C Δ) * X d) 1
      (by rw [map_mul, hValEq14, aeval_X, hVariance, fraction_value_C, map_one, mul_inv_cancel₀ hD])
    rwa [map_mul, hEval53, aeval_X, map_one] at h
  have hdisc : eval p.1 Z.additional_joint_input_proof ≠ 0 := by
    rw [← hDataZ.point_eval_C_delta]
    exact left_ne_zero_of_mul_eq_one hb'
  have hc : ∀ i, evalAtPointHom p (S i) = evalAtPointHom p (Polynomial.C Δ) * (y i / y 0) := by
    intro i
    have hwx : w (.inr i) = Y.x i := by
      change aeval Y.x (X i * B) / aeval Y.x (X 0 * B) = _
      rw [hFactorAux5, map_mul, aeval_X, mul_div_cancel_right₀ _ hEval54]
    have hInrRatio : w' (.inr i) = y i / y 0 := by
      change aeval y (X i * B) / aeval y (X 0 * B) = _
      simp only [map_mul, aeval_X]
      exact mul_div_mul_right _ _ hBAux12
    have h := tr (lift a b (S i)) (lift a b (Polynomial.C Δ) * X (.inr i))
      (by rw [hValEq14, map_mul, hValEq14, aeval_X, hwx, fraction_value_C, hS i])
    rwa [hEval53, map_mul, hEval53, aeval_X, hInrRatio] at h
  refine ⟨p, ?_, ?_⟩
  · change evalAt4 Z.eqn p = 0 ∧ eval p.1 Z.additional_joint_input_proof ≠ 0
    exact ⟨by rw [hP, ← point_eval_eq_eval_complexification]; exact ha, hdisc⟩
  · funext i
    have hu : u.trivialAbelianVariety p i = y i / y 0 := by
      simp only [PeriodFrame.trivialAbelianVariety, PeriodRepresentation.ratio_const_of_sq_eq, he, pow_one, hnum, ← point_eval_eq_eval_complexification, ←
          hDataZ.point_eval_C_delta]
      rw [hc i, mul_div_cancel_left₀ _ (by rwa [hDataZ.point_eval_C_delta])]
    rw [Pi.smul_apply, smul_eq_mul, hu, mul_div_cancel₀ _ hy0]

theorem sq_norm_cons_one_le (z : ComplexVec n) (i : Fin (n + 1)) :
    ‖(Fin.cons 1 z : Fin (n + 1) → ℂ) i‖ ^ 2 ≤ 1 + normSq2 z := by
  have h0 : 0 ≤ normSq2 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa using h0
  · have h := Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
    simp only [Fin.cons_succ]
    exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem homogeneous_decay_bound_of_degree_one (hBD : EvaluationBoundOfDomination) (Y : ImportedModel k K) {C : Cone (Y.M + 1) n}
    {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n} {u : PeriodFrame C Z}
    (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
             k))
    (hnum : ∀ i, u.num 0 i = complexifyPolynomial (S i)) (hS : ∀ i, evalPolynomialAtParams ξ t (S i) = aeval ξ Δ * Y.x i)
    {E j e : ℕ} {s : K} (hRank7 : CoordinateDomination k Y.x ξ E j s) {A B : MvPolynomial (Fin (Y.M + 1)) k}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hsA : s * aeval Y.x B = aeval Y.x A) :
    ∃ c : ℝ, ∀ p ∈ Z.periodPoints2, ‖eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ) A)‖ ^ 2 * normSq2 (u.trivialAbelianVariety p) ^ E ≤
      c * ‖eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ) B)‖ ^ 2 * (1 + normSq2 p.1) ^ j := by
  classical
  let affineVars : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun l => X l
  let stepFiber : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k) := fun b => aeval S A * S b ^ E
  let G : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
    fun i => aeval S B * Polynomial.C (Δ ^ E * affineVars i ^ j)
  have hcons : ∀ i, aeval ξ (affineVars i) = (Fin.cons 1 ξ : Fin (n + 1) → K) i := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [affineVars]
  have hEvalAffineVars : ∀ (z : ComplexVec n) i, aeval z (affineVars i) = (Fin.cons 1 z : Fin (n + 1) → ℂ) i := by
    intro z i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [affineVars]
  have hdom : ∀ b, Dominates2 k (fun i => evalParamsVarsHom ξ t (G i)) (evalParamsVarsHom ξ t (stepFiber b)) := by
    intro b
    have h := (hRank7 b).mul_left2 (aeval ξ Δ ^ (e + E) * aeval Y.x B)
    convert h using 1
    · funext i
      simp only [G, map_mul, residueHom_aeval_homogeneous hS hB, residueHom_C, map_pow, hcons]
      ring
    · simp only [stepFiber, map_mul, map_pow, residueHom_aeval_homogeneous hS hA, residueHom_numerator_eq hS, ← hsA]
      ring
  choose c hc using fun b => hBD k K (Fin (n + 1)) n ξ t Δ Z (stepFiber b) G hDataZ (hdom b)
  refine ⟨(Y.M + 1 : ℝ) ^ E * (n + 1) * ∑ b, |c b|, fun p hp => ?_⟩
  have hD : eval p.1 Z.additional_joint_input_proof ≠ 0 := hp.2
  have hPowAux3 : aeval p.1 Δ = eval p.1 Z.additional_joint_input_proof := by rw [hDataZ.1, eval_map_algebra_map_eq_aeval]
  have hEvalAux3 : ∀ b, evalAtPointHom p (stepFiber b) = eval p.1 Z.additional_joint_input_proof ^ e * eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ)
      A) *
      (eval p.1 Z.additional_joint_input_proof * u.trivialAbelianVariety p b) ^ E := by
    intro b
    simp only [stepFiber, map_mul, map_pow, pointEval_aeval_homogeneous he hnum hp hA, pointEval_numerator_eq he hnum hp]
  have hPowPos : ∀ i, evalAtPointHom p (G i) = eval p.1 Z.additional_joint_input_proof ^ e * eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ) B)
      *
      (eval p.1 Z.additional_joint_input_proof ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j) := by
    intro i
    simp only [G, map_mul, pointEval_aeval_homogeneous he hnum hp hB, variable_change_point_hom_const, map_pow, hEvalAffineVars, hPowAux3]
  obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => ‖u.trivialAbelianVariety p b‖ ^ 2)
      Finset.univ_nonempty
  have hNormSqNonneg : 0 ≤ normSq2 (u.trivialAbelianVariety p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSqAux : normSq2 (u.trivialAbelianVariety p) ≤ (Y.M + 1 : ℝ) * ‖u.trivialAbelianVariety p b‖ ^ 2 := by
    calc normSq2 (u.trivialAbelianVariety p) ≤ ∑ _i : Fin (Y.M + 1), ‖u.trivialAbelianVariety p b‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hbmax i (Finset.mem_univ i)
      _ = _ := by simp
  set a := ‖eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ) A)‖ ^ 2
  set β := ‖eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ) B)‖ ^ 2
  set W := ∑ i, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i‖ ^ 2) ^ j
  have h1 := hc b p hp
  simp only [← point_eval_eq_eval_complexification, hEvalAux3, hPowPos, normSq2] at h1
  have hX : ‖eval p.1 Z.additional_joint_input_proof ^ e * eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ) A) * (eval p.1 Z.additional_joint_input_proof *
      u.trivialAbelianVariety p b) ^ E‖ ^ 2
      = (‖eval p.1 Z.additional_joint_input_proof‖ ^ 2) ^ (e + E) * (a * (‖u.trivialAbelianVariety p b‖ ^ 2) ^ E) := by
    simp only [a, norm_mul, norm_pow]; ring
  have hY : ∑ i, ‖eval p.1 Z.additional_joint_input_proof ^ e * eval (u.trivialAbelianVariety p) (map (algebraMap k ℂ) B) *
      (eval p.1 Z.additional_joint_input_proof ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j)‖ ^ 2 =
        (‖eval p.1 Z.additional_joint_input_proof‖ ^ 2) ^ (e + E) * (β * W) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, norm_mul, norm_pow]; ring
  rw [hX, hY] at h1
  have hpos : 0 < (‖eval p.1 Z.additional_joint_input_proof‖ ^ 2) ^ (e + E) := by positivity
  have h2 : a * (‖u.trivialAbelianVariety p b‖ ^ 2) ^ E ≤ c b * (β * W) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ c b * ((‖eval p.1 Z.additional_joint_input_proof‖ ^ 2) ^ (e + E) * (β * W)) := h1
      _ = _ := by ring
  have hW : W ≤ (n + 1) * (1 + normSq2 p.1) ^ j := by
    calc W ≤ ∑ _i : Fin (n + 1), (1 + normSq2 p.1) ^ j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (sq_norm_cons_one_le p.1 i) j
      _ = _ := by simp
  have hβ : 0 ≤ β := sq_nonneg _
  have hWNeZero : 0 ≤ W := Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  have hcb : |c b| ≤ ∑ b, |c b| := Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg
      _)
    (Finset.mem_univ b)
  have h3 : c b * (β * W) ≤ |c b| * (β * ((n + 1) * (1 + normSq2 p.1) ^ j)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hβ hWNeZero)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hβ) (abs_nonneg _))
  have hNormSqNonneg2 : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 0 ≤ (1 + normSq2 p.1) ^ j := pow_nonneg (by linarith) _
  calc a * normSq2 (u.trivialAbelianVariety p) ^ E ≤ a * ((Y.M + 1 : ℝ) * ‖u.trivialAbelianVariety p b‖ ^ 2) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNormSqNonneg hSqAux E) (sq_nonneg _)
    _ = (Y.M + 1 : ℝ) ^ E * (a * (‖u.trivialAbelianVariety p b‖ ^ 2) ^ E) := by rw [mul_pow]; ring
    _ ≤ (Y.M + 1 : ℝ) ^ E * (|c b| * (β * ((n + 1) * (1 + normSq2 p.1) ^ j))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + normSq2 p.1) ^ j) * |c b| := by ring
    _ ≤ ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + normSq2 p.1) ^ j) * ∑ b, |c b| :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg (mul_nonneg (by positivity) hβ) hnp)
    _ = _ := by ring

end ArithmeticCore.Hyperbolic2.HomogeneousDecayBounds

namespace ArithmeticCore.Hyperbolic2

open HomogeneousDecayBounds in
theorem homogeneous_decay_bound_step : LeftTerminalInput := by
  intro hBD hLogLeS k K _ _ _ _ n Y C ξ t Δ Z u m j s δ hC hExistsX hm hj hs hRank7
  classical
  obtain ⟨hDataZ, he, hnum⟩ := hExistsX
  choose S hSData hS using hnum
  obtain ⟨e, B, F, hB, hF, hEval54, hz⟩ := exists_dual_of_linearIndependent Y
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, s] : Fin n ⊕ Fin 3 → K)
  have hFactorAux5 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  have hsA : s * aeval Y.x (X 0 * B) = aeval Y.x (F (.inr 2)) := by
    rw [hFactorAux5]; simpa using hz (.inr 2)
  obtain ⟨c, hc⟩ := homogeneous_decay_bound_of_degree_one hBD Y hDataZ he S hSData hS hRank7 (hF (.inr 2)) hB1 hsA
  have hEval53 := homogeneous_decay_of_model_data Y hC hDataZ he S hSData hS hB hF hEval54 (fun i => by simpa using hz (.inl i))
    (by simpa using hz (.inr 0)) (by simpa using hz (.inr 1))
  have hAB : aeval Y.x (F (.inr 2) * (X 0 * B)) ≠ 0 := by
    rw [map_mul, ← hsA, hFactorAux5]
    exact mul_ne_zero (mul_ne_zero hs hEval54) hEval54
  obtain ⟨S₀, h₀, hh₀, hSZero⟩ := hDataZ.2.2 (aeval Y.x (F (.inr 2) * (X 0 * B)))⁻¹
  have hProductHomogeneous : (F (.inr 2) * (X 0 * B)).IsHomogeneous ((e + 1) + (e + 1)) := (hF _).mul hB1
  refine ⟨map (algebraMap k ℂ) h₀, fun h => hh₀ (map_injective _ (algebraMap k ℂ).injective (by
      simpa using h)),
    fun p hp hph => hLogLeS Y.M n (e + 1) m j C Z u _ _ δ c ((hF _).map _) (hB1.map _) hm hj hEval53 hc p hp
        ?_⟩
  have hValEq14 : evalParamsVarsHom ξ t (aeval S (F (.inr 2) * (X 0 * B)) * S₀) =
      evalParamsVarsHom ξ t (Polynomial.C (Δ ^ ((e + 1) + (e + 1)) * h₀)) := by
    rw [map_mul, residueHom_aeval_homogeneous hS hProductHomogeneous, residue_hom_eq_fraction_value ξ t S₀, ← hSZero, residueHom_C, mul_assoc,
      mul_inv_cancel_left₀ hAB, map_mul, map_pow]
  have hPoint3 := hDataZ.point_eval_eq_of_residue_eq hValEq14 hp
  rw [map_mul (evalAtPointHom p), pointEval_aeval_homogeneous he hSData hp hProductHomogeneous, variable_change_point_hom_const, map_mul (aeval p.1),
      map_pow (aeval p.1),
    show aeval p.1 Δ = eval p.1 Z.additional_joint_input_proof by rw [hDataZ.1, eval_map_algebra_map_eq_aeval], ← eval_map_algebra_map_eq_aeval p.1 h₀,
    map_mul (map (algebraMap k ℂ))] at hPoint3
  intro h0
  rw [h0, mul_zero, zero_mul] at hPoint3
  exact mul_ne_zero (pow_ne_zero _ hp.2) hph hPoint3.symm

end ArithmeticCore.Hyperbolic2
