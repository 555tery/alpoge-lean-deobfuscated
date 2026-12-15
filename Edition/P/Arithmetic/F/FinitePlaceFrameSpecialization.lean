/- Reading edition
Establishes compatibility of polynomial specialization with parameter substitution and
transports splitting data, general position and admissibility to obtain the finite-place
frame reduction.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial NumberField ArithmeticCore.UniformSelection.Core

theorem comp_parameterEval {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → ℤ) (x : ι → S) :
    f.comp (evalParameters c x) = evalParameters c (f ∘ x) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [evalParameters]
  · rcases i with g | l <;> simp [evalParameters]

private theorem algebra_map_comp_eval_parameters {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (evalParameters c t) = evalParameters c (fun l => (t l : L)) := by
  rw [comp_parameterEval]; congr 1

theorem algebraMap_parameterEval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : algebraMap ℚ L (evalParameters c t P) = evalParameters c (fun l => (t l : L)) P := by
  rw [← RingHom.comp_apply, algebra_map_comp_eval_parameters]

private theorem eval_map_eval_parameters {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (evalParameters c t)).eval₂ (algebraMap ℚ L) x = evalConstraintExpr c (fun l => (t l : L)) x P := by
  rw [eval₂_map, algebra_map_comp_eval_parameters]; rfl

theorem aeval_map_div_parameterEval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (D : MvPolynomial (γ ⊕ ι) ℤ) (x : L) :
    aeval x (P.map (evalParameters c t)) / ((evalParameters c t D : ℚ) : L) =
      evalConstraintExpr c (fun l => (t l : L)) x P / evalParameters c (fun l => (t l : L)) D := by
  rw [aeval_def, eval_map_eval_parameters, ← algebraMap_parameterEval, eq_ratCast]

private theorem eval_parameters_comp_rename_primary {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ) (ht : t' ∘ to_combined_input = t) :
    (evalParameters c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (to_combined_input (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (evalParameters c t) := by
  subst ht
  rw [algebra_map_comp_eval_parameters]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [evalParameters]
  · rcases i with g | l <;> simp [evalParameters, to_combined_input]

theorem map_rename_primary_parameterEval {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ) (ht : t' ∘ to_combined_input = t) (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    (P.map (MvPolynomial.rename (R := ℤ) (Sum.map id (to_combined_input (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom).map
      (evalParameters c fun l => (t' l : L)) = (P.map (evalParameters c t)).map (algebraMap ℚ L) := by
  rw [Polynomial.map_map, Polynomial.map_map, eval_parameters_comp_rename_primary c t t' ht]

theorem parameterEval_frame_variable {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ) (f : Option φ) (v : AuxiliaryIndex ζ δ) :
    evalParameters c (fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (auxiliaryVariable f v))) = algebraMap ℚ L (t' (auxiliaryVariable f v)) := by
  rw [eq_ratCast]; simp [evalParameters]

theorem map_sum_coeff_mul_pow_eq_map {B R : Type} [CommRing B] [CommRing R] (χ : B →+* R) (f : ℚ →+* R) {δ : ℕ}
    (u : Fin δ → B) (p : ℚ[X]) (hp : p.degree < δ) (hu : ∀ k, χ (u k) = f (p.coeff k)) :
    (∑ k : Fin δ, C (u k) * X ^ (k : ℕ)).map χ = p.map f := by
  ext n
  rw [coeff_map, coeff_map, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < δ
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, hu]
  · rw [Finset.sum_eq_zero fun (k : Fin δ) _ => ite_eq_right fun h : n = (k : ℕ) => hn (by rw [h]; exact k.2), map_zero,
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.mp hn)), map_zero]

theorem eval2_eq_of_map_eq {B B' R : Type} [CommRing B] [CommRing B'] [CommRing R] {χ : B →+* R}
    {χ' : B' →+* R} {p : B[X]} {p' : B'[X]} (hp : p.map χ = p'.map χ') (x : R) :
    p.eval₂ χ x = p'.eval₂ χ' x := by
  rw [← eval_map, hp, eval_map]

structure LocalPolynomialData.SchemeMapAgreement {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : LocalPolynomialData B η ζ)
    (χ : B →+* R) (𝒞' : LocalPolynomialData B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  be : 𝒞.be.map χ = 𝒞'.be.map χ'
  e : 𝒞.e.map χ = 𝒞'.e.map χ'
  y : ∀ j, (𝒞.y j).map χ = (𝒞'.y j).map χ'
  exceptionRateNNReal : ∀ i, (𝒞.exceptionRateNNReal i).map χ = (𝒞'.exceptionRateNNReal i).map χ'
  secondaryRate : ∀ i, (𝒞.secondaryRate i).map χ = (𝒞'.secondaryRate i).map χ'
  extraSets : ∀ i, (𝒞.extraSets i).map χ = (𝒞'.extraSets i).map χ'
  θ : ∀ i, (𝒞.θ i).map χ = (𝒞'.θ i).map χ'
  e' : ∀ i, (𝒞.e' i).map χ = (𝒞'.e' i).map χ'

section
variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : LocalPolynomialData B η ζ} {χ : B →+* R} {𝒞' : LocalPolynomialData B' η ζ} {χ' : B' →+* R}

def LocalPolynomialData.SplittingData.transportSplitting (h : 𝒞.SchemeMapAgreement χ 𝒞' χ') (S : 𝒞'.SplittingData χ' A E) : 𝒞.SplittingData χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  exists_iterated_contraction := ⟨by rw [h.W]; exact S.exists_iterated_contraction.1, fun i => by rw [h.secondaryRate i]; exact S.exists_iterated_contraction.2 i⟩
  exceptionRateNNReal i a := (eval2_eq_of_map_eq (h.exceptionRateNNReal i) _).trans (S.exceptionRateNNReal i a)

theorem LocalPolynomialData.SplittingData.generalPosition_transportSplitting (h : 𝒞.SchemeMapAgreement χ 𝒞' χ') (S : 𝒞'.SplittingData χ' A E) {k₂ : ℕ}
    (hS : S.GeneralPosition2 k₂) : (S.transportSplitting h).GeneralPosition2 k₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  refine ⟨by rw [h.D]; exact h1, by rw [h.vp]; exact h2, by rw [h.β]; exact h3,
    fun i x y hxy => h4 i ?_, fun i σ => ?_, ?_⟩
  · simp only [eval2_eq_of_map_eq (h.θ i)] at hxy; exact hxy
  · rw [eval2_eq_of_map_eq (h.e' i)]; exact h5 i σ
  · simp only [eval2_eq_of_map_eq h.e]; exact h6

theorem LocalPolynomialData.SplittingData.admissible_of_transportSplitting (h : 𝒞.SchemeMapAgreement χ 𝒞' χ') (S : 𝒞'.SplittingData χ' A E) {T : LocalFrame R η ζ A E}
    (hT : (S.transportSplitting h).AdmissibleScale T) : S.AdmissibleScale T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  refine ⟨h1, h2.trans h.vp, h3.trans h.β, fun i σ => ⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact (h4 i σ).1.trans (eval2_eq_of_map_eq (h.θ i) _)
  · exact (h4 i σ).2.1.trans (eval2_eq_of_map_eq (h.e' i) _)
  · rw [← h.D]; exact (h4 i σ).2.2.trans (eval2_eq_of_map_eq (h.extraSets i) _)
  · exact (h5 a).1.trans (eval2_eq_of_map_eq h.e _)
  · rw [← h.D]; exact (h5 a).2.1.trans (eval2_eq_of_map_eq h.be _)
  · rw [← h.D]; exact ((h5 a).2.2 j).trans (eval2_eq_of_map_eq (h.y j) _)
end

def finitePlaceFrameAssignment {ζ : Type} (δ : ℕ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : AuxiliaryIndex ζ δ → ℚ
  | .inl (i, j, k) => (![θ i, e' i] j).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => ![vp, β] j

theorem finite_place_frame_reduction : finitePlaceFrameReduction := by
  intro hApproximation11 exists_uniform_constant2 hConstruction8 hConstructionAux3 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N g D' b hk₂ hExistsHom
  obtain ⟨hEqS, hS⟩ := hApproximation11 γ σ ν η ζ φ 𝒜 δ k g
  obtain ⟨cN, hN⟩ := exists_uniform_constant2 δ k₁ k₂ hk₂
  refine ⟨cN * (1 + hEqS + k), fun J c t L _ _ _ ϑ Ps w hPoint4 hProdEq hPs => ?_⟩
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, hVJBound, hfin, -⟩ := hS J c t L ϑ hPoint4
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → pairConsistencyIndicator L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.evaluatedRoot c t ϑ g i := fun i => by
    rw [← S.exceptionRateNNReal i a₀, hΘ]; exact eval_map_eval_parameters c t (𝒜.exceptionRateNNReal g i) ϑ
  obtain ⟨θ, e', e, vp, β, hS3, hRepr2, hq⟩ := hN L η ζ A E (specializeLocalPolynomialData 𝒜 g c t) S a₀ (𝒜.isActive2 g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) hPoint4.field.1 hA hE
    hPoint4.published_result.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hValuationCriterion, hyv, hValNe, hUpper2⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p hValuationCriterion
      rw [hw' p]
      refine ⟨hValuationCriterion, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(hUpper2 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (evalParameters c t)) / ((evalParameters c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, aeval_map_div_parameterEval, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.extraSets g i).map (evalParameters c t)) /
          ((evalParameters c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, aeval_map_div_parameterEval, zpow_zero, map_one]; exact hValNe i
      · rw [hx i]; exact (hUpper2 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + hEqS + k) : ℕ) : ℝ) * J := by
    have hLogLeS := hConstruction8 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact hProdEq
    rw [← sub_nonneg]
    have hIndexJ := hPoint4.size.1
    have hLeading : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hLogLeS.trans hVJBound) hsum) hLeading,
      mul_le_mul_of_nonneg_left hIndexJ hLeading]
  refine ⟨finitePlaceFrameAssignment δ θ e' e vp β, fun v => ?_,
    fun h0 => hRepr2.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((hS3.1 (θ i) (by simp)).2 k).trans hH
      · exact ((hS3.1 (e' i) (by simp)).2 k).trans hH
    · exact ((hS3.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact hS3.2.1.trans hH
      · exact hS3.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (evalParameters c t)) / ((evalParameters c t 𝒜.D : ℚ) : L) = 𝒜.normalizedBe c t ϑ g := by
      rw [hΘ]; exact aeval_map_div_parameterEval c t (𝒜.be g) 𝒜.D ϑ
    have hOBound := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at hOBound
    rw [← hbv]; exact hOBound
  · have hdeg : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (hS3.1 a ha).1
    have hSI : (universalFrameScheme 𝒜 δ (some g)).SchemeMapAgreement (evalParameters c fun l => (t' l : L))
        ((specializeLocalPolynomialData 𝒜 g c t).fillSegmentVertices θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (eval_parameters_comp_rename_primary c t t' ht) 𝒜.D
        vp := (parameterEval_frame_variable c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (parameterEval_frame_variable c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := map_rename_primary_parameterEval c t t' ht 𝒜.W
        be := map_rename_primary_parameterEval c t t' ht (𝒜.be g)
        e := map_sum_coeff_mul_pow_eq_map _ _ (fun k => MvPolynomial.X (Sum.inr (auxiliaryVariable (σ := σ) (some g) (.inr (.inl k)))))
          e (hdeg e (by simp)) fun k => (parameterEval_frame_variable c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => map_rename_primary_parameterEval c t t' ht (𝒜.y g j)
        exceptionRateNNReal := fun i => map_rename_primary_parameterEval c t t' ht (𝒜.exceptionRateNNReal g i)
        secondaryRate := fun i => map_rename_primary_parameterEval c t t' ht (𝒜.secondaryRate g i)
        extraSets := fun i => map_rename_primary_parameterEval c t t' ht (𝒜.extraSets g i)
        θ := fun i => map_sum_coeff_mul_pow_eq_map _ _
          (fun k => MvPolynomial.X (Sum.inr (auxiliaryVariable (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (hdeg _ (by simp))
          fun k => (parameterEval_frame_variable c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => map_sum_coeff_mul_pow_eq_map _ _
          (fun k => MvPolynomial.X (Sum.inr (auxiliaryVariable (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (hdeg _ (by simp))
          fun k => (parameterEval_frame_variable c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := hExistsHom L (evalParameters c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.fillSegmentVertices θ e' e vp β).transportSplitting hSI)
    have hMapAux18 := hgen (LocalPolynomialData.SplittingData.generalPosition_transportSplitting hSI _ hRepr2)
    have hχ : ∀ P, evalParameters c (fun l => (t' l : L)) P = ((evalParameters c t' P : ℚ) : L) := fun P => by
      rw [← algebraMap_parameterEval, eq_ratCast]
    have hDAuxiliary : evalParameters c t' D' ≠ 0 := fun h => hMapAux18 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, hSizeP, hWithin2, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr hMapAux18)
    refine ⟨hDAuxiliary, fun p hp a => ?_⟩
    have hGDivE := (hq p (Finset.mem_image_of_mem _ hp)).1 T (LocalPolynomialData.SplittingData.admissible_of_transportSplitting hSI _ hSizeP) hWithin2 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at hGDivE
    have hra : r a = ((evalParameters c t' (b a) / evalParameters c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast hDAuxiliary)), mul_comm]
      exact h1
    rw [hra] at hGDivE
    by_cases hx0 : evalParameters c t' (b a) / evalParameters c t' D' ^ N = 0
    · simp [hx0]
    · exact (hConstructionAux3 L (w p) p 0 _ (hPs p hp).1 hx0).mp hGDivE

end ArithmeticCore.UniformSelection.Loc
