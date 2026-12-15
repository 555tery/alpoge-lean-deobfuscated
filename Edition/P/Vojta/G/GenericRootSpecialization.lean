/- Reading edition
Transfers vanishing from a generic algebraically independent point and minimal root to
arbitrary specializations, evaluates homogenized compositions, and lifts regular systems
through subrings with rational specializations.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatements
public import P.Vojta.C.CoordinateRelationsFromPolynomialKernels

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension)

namespace GenericSpecialization

theorem eval_params_vars_eq_aeval_subst2 {γ ι S : Type} [CommRing S] [Algebra ℚ S] (c : γ → ℚ) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evaluationHom2 (algebraMap ℚ S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evaluationHom2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evaluationHom2, subst] at hp ⊢ <;> rw [hp]

theorem evalParamsVars_eq_zero_of_algIndependent {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} (hT : AlgebraicIndependent ℚ T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : evaluationHom2 (algebraMap ℚ K ∘ c) T f = 0) : evaluationHom2 (algebraMap ℚ S ∘ c) t f = 0 := by
  rw [eval_params_vars_eq_aeval_subst2] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem evalCoeffPoly_eq_zero_of_coeff_eval_eq_zero {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, evaluationHom2 c t (P.coeff k) = 0) : evalCoeffPoly c t θ P = 0 := by
  rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

theorem eval_zero_of_minimal_root_specialization {γ ι K S : Type} [Field K] [Algebra ℚ K] [CommRing S] [Algebra ℚ S] (c : γ → ℚ)
    {T : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hT : AlgebraicIndependent ℚ T) (hW : W.Monic)
    (hBelowFind : ArithmeticCore.V.Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ c) T ϑ W) (hEvalZero38 : evalCoeffPoly (algebraMap ℚ K ∘ c) T ϑ W = 0)
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : evalCoeffPoly (algebraMap ℚ K ∘ c) T ϑ P = 0) (t : ι → S) (θ : S)
    (hθ : evalCoeffPoly (algebraMap ℚ S ∘ c) t θ W = 0) : evalCoeffPoly (algebraMap ℚ S ∘ c) t θ P = 0 := by
  have hsplit := Polynomial.modByMonic_add_div P W
  have hEvalZeroImp : ∀ {R : Type} [CommRing R] (c' : γ → R) (t' : ι → R) (θ' : R), evalCoeffPoly c' t' θ' W = 0 →
      evalCoeffPoly c' t' θ' P = evalCoeffPoly c' t' θ' (P %ₘ W) := by
    intro R _ c' t' θ' h0
    conv_lhs => rw [← hsplit]
    simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
    rw [h0, zero_mul, add_zero]
  have hR := hBelowFind (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW) (by rw [← hEvalZeroImp _ _ _ hEvalZero38]; exact hP)
  rw [hEvalZeroImp _ _ _ hθ]
  exact evalCoeffPoly_eq_zero_of_coeff_eval_eq_zero _ _ _ _ fun k => evalParamsVars_eq_zero_of_algIndependent c hT t (hR k)

theorem totalDegree_subst_le2 {γ ι F : Type} [CommRing F] (c : γ → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c q).totalDegree ≤ q.totalDegree := by
  have hf : ∀ i, (Sum.elim (fun k => C (c k)) X i : MvPolynomial ι F).totalDegree ≤ 1 := by
    rintro (k | k)
    · simp
    · exact (totalDegree_monomial_le _ _).trans (by simp)
  unfold subst
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι F)) (q.coeff m) = C ((q.coeff m : F)) by simp, totalDegree_C, zero_add,
    Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (Sum.elim (fun k => C (c k)) X i ^ m i : MvPolynomial ι F).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ = m.degree := rfl
    _ ≤ q.totalDegree := le_totalDegree hm

open ArithmeticCore.V.Main7.SubstMap.RegularPointHeightFromSmallSolutions in
theorem small_aux_polynomial_of_specialized_zero {γ K : Type} {s : ℕ} [Fintype γ] [Field K] [Algebra ℚ K] {G : ℕ → ℕ} (hQ : QuotientHeightBound G)
    (c : γ → ℚ) {T : Fin s → K} {q : MvPolynomial (γ ⊕ Fin s) ℤ} {N : ℕ} (hq : Bounded2 N q)
    (hgen : evaluationHom2 (algebraMap ℚ K ∘ c) T q ≠ 0) {t : Fin s → ℚ} (hz : evaluationHom2 c t q = 0) :
    HasBoundedRelation N (G N * (1 + ∑ k, ht (c k))) t := by
  refine ⟨subst c q, fun h => hgen ?_, (totalDegree_subst_le2 c q).trans hq.1, fun α => ?_, ?_⟩
  · rw [eval_params_vars_eq_aeval_subst2, h, map_zero]
  · rw [coeff_subst_eq_aeval_coeff]
    refine hQ N ℚ γ c _ ⟨_, 1, bounded_coeff_splitVariables hq α, ?_, by simp, by simp⟩
    exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩
  · have := eval_params_vars_eq_aeval_subst2 (S := ℚ) c t q
    rw [← hz, ← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm

def homogeneousSubstitution2 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (f : MvPolynomial ι ℤ) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  ∑ α ∈ f.support, Polynomial.C (MvPolynomial.C (f.coeff α)) * (∏ l ∈ α.support, A l ^ α l) *
    B ^ (f.totalDegree - α.degree)

theorem eval_homogenized_comp {γ ι S : Type} {s : ℕ} [Field S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : evalCoeffPoly c t θ B ≠ 0) :
    evalCoeffPoly c t θ (homogeneousSubstitution2 B A f) =
      evalCoeffPoly c t θ B ^ f.totalDegree * aeval (fun l => evalCoeffPoly c t θ (A l) / evalCoeffPoly c t θ B) f := by
  simp only [homogeneousSubstitution2, evalCoeffPoly, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    div_pow, Finset.prod_div_distrib]
  simp only [evalCoeffPoly] at hB
  rw [pow_sub₀ _ hB hle]
  simp only [evaluationHom2, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp
  rw [Finset.prod_pow_eq_pow_sum]
  change _ = _ / _ ^ α.degree
  ring

theorem is_standard_of_generic_chart {γ σ K : Type} [Fintype σ] [DecidableEq σ] {s r : ℕ} [Field K] [Algebra ℚ K]
    (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (x' : σ ⊕ Fin r → K) (outerShift : K) (hT : AlgebraicIndependent ℚ fun j => x' (.inl (e j)))
    (hBelowFind : ArithmeticCore.V.Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.W)
    (hEvalZero38 : evalCoeffPoly (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.W = 0)
    (hB : evalCoeffPoly (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.B ≠ 0)
    (hA : ∀ l, evalCoeffPoly (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.B * x' l =
      evalCoeffPoly (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift (𝒮.A l))
    (hρ : ∀ i, aeval x' (ρ i) = 0) : 𝒮.IsStandard ρ c e := by
  intro S' _ _ t ϑ hreg
  obtain ⟨hW, -, hRegularityAux⟩ := hreg
  have hBs : ∀ l, evalCoeffPoly (algebraMap ℚ S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    hRegularityAux l (by rw [ScaledEmbedding.coord2, h, div_zero])
  have hx' : (fun l => evalCoeffPoly (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift (𝒮.A l) /
      evalCoeffPoly (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : evalCoeffPoly (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift (homogeneousSubstitution2 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [eval_homogenized_comp _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := eval_zero_of_minimal_root_specialization c hT 𝒮.monic hBelowFind hEvalZero38 hgen t ϑ hW
    rw [eval_homogenized_comp _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : evalCoeffPoly (algebraMap ℚ K ∘ c) (fun j => x' (.inl (e j))) outerShift
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [evaluationHom2]
    have h := eval_zero_of_minimal_root_specialization c hT 𝒮.monic hBelowFind hEvalZero38 hgen t ϑ hW
    simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [ScaledEmbedding.coord2, div_eq_iff (hBs (.inl (e j))), evalCoeffPoly, evalCoeffPoly, sub_eq_zero.1 h]
    simp [evaluationHom2, mul_comm]

theorem map_evalParamsVars4 {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : f (evaluationHom2 c t P) = evaluationHom2 (f ∘ c) (f ∘ t) P := by
  have h : f.comp (evaluationHom2 c t) = evaluationHom2 (f ∘ c) (f ∘ t) :=
    MvPolynomial.ringHom_ext (fun a => by simp [evaluationHom2]) (by rintro (k | k) <;> simp [evaluationHom2])
  exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* S => φ P) h

theorem map_evalCoeffPoly5 {γ ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (t : ι → R) (θ : R)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : f (evalCoeffPoly c t θ P) = evalCoeffPoly (f ∘ c) (f ∘ t) (f θ) P := by
  rw [evalCoeffPoly, evalCoeffPoly, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => map_evalParamsVars4 f c t P

theorem subst_pderiv_inr {γ ι F : Type} [CommRing F] (c : γ → F) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (pderiv (.inr l) P) = pderiv l (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k
    · simp [subst, Derivation.leibniz, hp, mul_comm]
    · simp only [subst] at *
      simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, aeval_X, Sum.elim_inr]
      by_cases h : k = l
      · subst h; simpa [mul_comm] using hp
      · simpa [h, Ne.symm h, mul_comm] using hp


theorem regular_system_of_subring_specialization {γ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Algebra ℚ K] (A : Subring K)
    (φ : A →+* ℚ) (c : γ → ℚ) (growthBound5 : γ → A) (hOffsetCast : ∀ k, (growthBound5 k : K) = algebraMap ℚ K (c k)) (hφc : ∀ k, φ (growthBound5 k) = c k)
    (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → ℚ) (hPhiXA : ∀ l, φ (xA l) = x l)
    (hZeroTerm : ∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0)
    (hx : IsRegularSystemAt T (fun i => subst c (ρ i)) x) : IsRegularSystemAt T (fun i => subst c (ρ i)) fun l => (xA l : K) := by
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => evaluationHom2 growthBound5 xA (pderiv (.inr l.1) (ρ i.1))
  have hFieldEvalRelation : ∀ {S : Type} [Field S] [Algebra ℚ S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = evaluationHom2 (algebraMap ℚ S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [eval_params_vars_eq_aeval_subst2, subst_pderiv_inr]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hFieldEvalRelation, map_evalParamsVars4]
    have e1 : (A.subtype ∘ growthBound5) = algebraMap ℚ K ∘ c := funext hOffsetCast
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hFieldEvalRelation, map_evalParamsVars4]
    have e1 : (φ ∘ growthBound5) = algebraMap ℚ ℚ ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext hPhiXA
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → ℚ) (a : ι → ℚ),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have hVanishOnTImp : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a hZeroOnT
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hZeroOnT i i.2, zero_mul]), zero_add]
  have hMappedJDetNeZero : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hWitness, hMulVec⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hExtendedVecConclusion := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun hMulVec ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply hWitness; funext l
    simpa [dite_eq_right l.2] using congrFun hExtendedVecConclusion l.1
  have hCastJDetNeZero : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply hMappedJDetNeZero; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨hZeroTerm, fun v hZeroOnT hWitness => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hCastJDetNeZero (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := hWitness i.1 i.2
    rw [hVanishOnTImp v _ hZeroOnT] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact hZeroOnT l hl
  · exact congrFun hw ⟨l, hl⟩

end GenericSpecialization
end ArithmeticCore.V.FourPointHypotheses
