/- Reading edition
Builds a weight grading into polynomials over the fraction field and a presentation of the
integral closure, proving its kernel is prime, weighted homogeneous and integral, yielding
a weighted normalization presentation.
-/

module
public import P.AbelianHeights.W.WeightedNormalizationStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

open MvPolynomial

variable {τ : Type*}

private noncomputable def weightGrading (W : τ → ℕ) :
    MvPolynomial τ ℚ →ₐ[ℚ] Polynomial (MvPolynomial τ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ W i

private lemma weightGrading_monomial (W : τ → ℕ) (μ : τ →₀ ℕ) (a : ℚ) :
    weightGrading W (monomial μ a) =
      Polynomial.C (monomial μ a) * Polynomial.X ^ Finsupp.weight W μ := by
  rw [weightGrading, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, Polynomial.algebraMap_apply, algebraMap_eq,
    smul_eq_mul, mul_comm (W _)]
  ring

private lemma weightGrading_coeff (W : τ → ℕ) (P : MvPolynomial τ ℚ) (m : ℕ) :
    (weightGrading W P).coeff m = weightedHomogeneousComponent W m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [weightGrading_monomial, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial W μ a rfl)]
  | add P Q hP hQ => simp [hP, hQ]

private lemma weightGrading_of_homogeneous (W : τ → ℕ) {F : MvPolynomial τ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous W n) :
    weightGrading W F = Polynomial.C F * Polynomial.X ^ n := by
  ext1 m
  rw [weightGrading_coeff, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hF.weightedHomogeneousComponent_same
  · exact hF.weightedHomogeneousComponent_ne m h

private lemma weightGrading_eval_one (W : τ → ℕ) (P : MvPolynomial τ ℚ) :
    (weightGrading W P).eval 1 = P := by
  have : (Polynomial.evalRingHom 1).comp (weightGrading W).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [weightGrading]) (fun i => by simp [weightGrading])
  exact DFunLike.congr_fun this P

section Twist

variable {σ : Type} (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ))

private noncomputable abbrev quotientFractionMap2 :
    MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)

private lemma toFrac_eq_zero_iff (P : MvPolynomial σ ℚ) : quotientFractionMap2 𝔭 P = 0 ↔ P ∈ 𝔭 := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hhom

private noncomputable def quotientGrading :
    (MvPolynomial σ ℚ ⧸ 𝔭) →+* Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  Ideal.Quotient.lift 𝔭 ((Polynomial.mapRingHom (quotientFractionMap2 𝔭)).comp (weightGrading w).toRingHom)
    fun P hP => by
      ext1 m
      simp [Polynomial.coeff_map, weightGrading_coeff,
        (toFrac_eq_zero_iff 𝔭 _).mpr (hhom P hP m)]

private lemma quotientGrading_mk (P : MvPolynomial σ ℚ) :
    quotientGrading w 𝔭 hhom (Ideal.Quotient.mk 𝔭 P) = (weightGrading w P).map (quotientFractionMap2 𝔭) :=
  rfl

private lemma quotientGrading_injective : Function.Injective (quotientGrading w 𝔭 hhom) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congr_arg (Polynomial.eval 1) hx
  rw [quotientGrading_mk, Polynomial.eval_map, Polynomial.eval₂_at_one, weightGrading_eval_one,
    Polynomial.eval_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((toFrac_eq_zero_iff 𝔭 P).mp this)

variable [𝔭.IsPrime]

private noncomputable def fracGrading : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+*
    FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (quotientGrading w 𝔭 hhom))
    ((IsFractionRing.injective _ _).comp (quotientGrading_injective w 𝔭 hhom))

private lemma fracGrading_algebraMap (x : MvPolynomial σ ℚ ⧸ 𝔭) :
    fracGrading w 𝔭 hhom (algebraMap _ _ x) = algebraMap _ _ (quotientGrading w 𝔭 hhom x) :=
  IsFractionRing.lift_algebraMap _ x

private lemma fracGrading_homogeneous {F : MvPolynomial σ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) :
    fracGrading w 𝔭 hhom (quotientFractionMap2 𝔭 F) =
      algebraMap _ _ (Polynomial.C (quotientFractionMap2 𝔭 F) * Polynomial.X ^ n) := by
  rw [RingHom.comp_apply, fracGrading_algebraMap, quotientGrading_mk,
    weightGrading_of_homogeneous w hF, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

end Twist

section Weights

variable {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)} [𝔭.IsPrime]

private lemma weight_le_of_integral_ratio
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (hNotMem8 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (quotientFractionMap2 𝔭 s / quotientFractionMap2 𝔭 h))
    (hImageNeZero : quotientFractionMap2 𝔭 s ≠ 0) : d ≤ m := by
  set G := fracGrading w 𝔭 hhom
  have hcomp : (algebraMap _ _).comp (quotientGrading w 𝔭 hhom) = G.comp (algebraMap _ _) :=
    RingHom.ext fun x => (fracGrading_algebraMap w 𝔭 hhom x).symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.map_of_comp_eq _ G hcomp)
  have hLiftNe2 : quotientFractionMap2 𝔭 h ≠ 0 := fun h0 => hNotMem8 ((toFrac_eq_zero_iff 𝔭 h).mp h0)
  have hMonomialNe : Polynomial.C (quotientFractionMap2 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hLiftNe2) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, fracGrading_homogeneous w 𝔭 hhom hs,
    fracGrading_homogeneous w 𝔭 hhom hh,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hMonomialNe), ← map_mul] at hz
  have hdvd : Polynomial.X ^ d ∣ Polynomial.C (quotientFractionMap2 𝔭 s) * Polynomial.X ^ m :=
    ⟨z * Polynomial.C (quotientFractionMap2 𝔭 h), by
      rw [← IsFractionRing.injective _ _ hz]
      ring⟩
  by_contra hlt
  have := Polynomial.X_pow_dvd_iff.mp hdvd m (not_le.mp hlt)
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
  exact hImageNeZero this

private lemma fracGrading_integral_ratio
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (hNotMem8 : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (quotientFractionMap2 𝔭 s / quotientFractionMap2 𝔭 h)) :
    fracGrading w 𝔭 hhom (quotientFractionMap2 𝔭 s / quotientFractionMap2 𝔭 h) = algebraMap _ _
      (Polynomial.C (quotientFractionMap2 𝔭 s / quotientFractionMap2 𝔭 h) * Polynomial.X ^ (m - d)) := by
  by_cases hImageNeZero : quotientFractionMap2 𝔭 s = 0
  · simp [hImageNeZero]
  have hLiftNe2 : quotientFractionMap2 𝔭 h ≠ 0 := fun h0 => hNotMem8 ((toFrac_eq_zero_iff 𝔭 h).mp h0)
  have hMonomialNe : Polynomial.C (quotientFractionMap2 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hLiftNe2) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, fracGrading_homogeneous w 𝔭 hhom hs,
    fracGrading_homogeneous w 𝔭 hhom hh,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hMonomialNe), ← map_mul]
  congr 1
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ hLiftNe2, ← pow_add,
    Nat.sub_add_cancel (weight_le_of_integral_ratio hhom hs hh hNotMem8 hint hImageNeZero)]

end Weights

private lemma component_zero_of_grading {τ A B : Type*} [CommRing A] [CommRing B] (W : τ → ℕ)
    (f : MvPolynomial τ ℚ →+* A) (G : A →+* B) (ι : Polynomial A →+* B)
    (hι : Function.Injective ι)
    (hG : G.comp f = ι.comp ((Polynomial.mapRingHom f).comp (weightGrading W).toRingHom))
    {P : MvPolynomial τ ℚ} (hP : f P = 0) (m : ℕ) :
    f (weightedHomogeneousComponent W m P) = 0 := by
  have hEvalP := DFunLike.congr_fun hG P
  simp only [RingHom.comp_apply, hP, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at hEvalP
  have : (weightGrading W P).map f = 0 := hι (by rw [← hEvalP, map_zero])
  rw [← weightGrading_coeff, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

section Presentation

variable {σ η : Type} (𝔭 : Ideal (MvPolynomial σ ℚ))
  (genMap2 : η → integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))

private noncomputable def evalIntegralClosure : MvPolynomial (σ ⊕ η) ℚ →+*
    integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  eval₂Hom ((algebraMap _ _).comp ((Ideal.Quotient.mk 𝔭).comp C))
    (Sum.elim (fun i => algebraMap _ _ (Ideal.Quotient.mk 𝔭 (X i))) genMap2)

private lemma presentation_rename_inl (P : MvPolynomial σ ℚ) :
    evalIntegralClosure 𝔭 genMap2 (rename Sum.inl P) = algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, evalIntegralClosure, eval₂Hom_C, RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, rename_X, map_mul, map_mul]
    simp only [evalIntegralClosure, eval₂Hom_X', Sum.elim_inl]

private lemma presentation_C (a : ℚ) :
    (evalIntegralClosure 𝔭 genMap2 (C a) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = quotientFractionMap2 𝔭 (C a) := by
  rw [← rename_C Sum.inl, presentation_rename_inl, Subalgebra.coe_algebraMap]
  rfl

private lemma presentation_X_inl (i : σ) :
    (evalIntegralClosure 𝔭 genMap2 (X (Sum.inl i)) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) =
      quotientFractionMap2 𝔭 (X i) := by
  rw [← rename_X Sum.inl, presentation_rename_inl, Subalgebra.coe_algebraMap]
  rfl

private lemma presentation_X_inr (y : η) : evalIntegralClosure 𝔭 genMap2 (X (Sum.inr y)) = genMap2 y := by
  simp only [evalIntegralClosure, eval₂Hom_X', Sum.elim_inr]

private lemma presentation_ker_comap :
    (RingHom.ker (evalIntegralClosure 𝔭 genMap2)).comap (rename Sum.inl) = 𝔭 := by
  ext P
  rw [Ideal.mem_comap, RingHom.mem_ker, presentation_rename_inl, ← ZeroMemClass.coe_eq_zero,
    Subalgebra.coe_algebraMap]
  exact toFrac_eq_zero_iff 𝔭 P

private lemma exists_monic_in_presentation_ker (y : η) :
    ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ RingHom.ker (evalIntegralClosure 𝔭 genMap2) := by
  obtain ⟨p, hpLifts, hpe⟩ := (genMap2 y).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective p) hpLifts
  refine ⟨q, hqm, ?_⟩
  have hcomp : (evalIntegralClosure 𝔭 genMap2).comp (rename Sum.inl).toRingHom =
      (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭) := RingHom.ext (presentation_rename_inl 𝔭 genMap2)
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq,
    presentation_X_inr, ← Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
    Polynomial.aeval_subalgebra_coe]
  exact hpe

private lemma fraction_relation_mem_ker [𝔭.IsPrime] {y : η} {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭)
    (hy : (genMap2 y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = quotientFractionMap2 𝔭 P / quotientFractionMap2 𝔭 Q) :
    X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ RingHom.ker (evalIntegralClosure 𝔭 genMap2) := by
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero, map_sub, map_mul, presentation_X_inr,
    presentation_rename_inl, presentation_rename_inl, AddSubgroupClass.coe_sub,
    MulMemClass.coe_mul, hy, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ fun h0 => hQ ((toFrac_eq_zero_iff 𝔭 Q).mp h0))

private lemma presentation_surjective {generators7 : Finset
      (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))}
    (hSpanTop10 : Submodule.span (MvPolynomial σ ℚ ⧸ 𝔭) (generators7 : Set (integralClosure
      (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))) = ⊤)
    (hmem : ∀ g ∈ generators7, g ∈ (evalIntegralClosure 𝔭 genMap2).range) :
    Function.Surjective (evalIntegralClosure 𝔭 genMap2) := by
  intro x
  have hx := hSpanTop10 ▸ Submodule.mem_top (x := x)
  induction hx using Submodule.span_induction with
  | mem g hg => exact hmem g hg
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨rename Sum.inl Q * P, by rw [map_mul, presentation_rename_inl, Algebra.smul_def]⟩

private lemma presentation_ker_homogeneous [𝔭.IsPrime] (w : σ → ℕ) (wt : η → ℕ)
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    (hHomGen : ∀ y, fracGrading w 𝔭 hhom (genMap2 y) = algebraMap _ _
      (Polynomial.C (genMap2 y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) * Polynomial.X ^ wt y))
    {P : MvPolynomial (σ ⊕ η) ℚ} (hP : P ∈ RingHom.ker (evalIntegralClosure 𝔭 genMap2)) (m : ℕ) :
    weightedHomogeneousComponent (Sum.elim w wt) m P ∈ RingHom.ker (evalIntegralClosure 𝔭 genMap2) := by
  let ψ := (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).val.toRingHom.comp (evalIntegralClosure 𝔭 genMap2)
  have hG : (fracGrading w 𝔭 hhom).comp ψ =
      (algebraMap _ (FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))))).comp
        ((Polynomial.mapRingHom ψ).comp (weightGrading (Sum.elim w wt)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        weightGrading_of_homogeneous _ (isWeightedHomogeneous_C (Sum.elim w wt) a),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [presentation_C,
        fracGrading_homogeneous w 𝔭 hhom (isWeightedHomogeneous_C w a)]
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        weightGrading_of_homogeneous _ (isWeightedHomogeneous_X ℚ (Sum.elim w wt) v),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rcases v with i | y
      · rw [presentation_X_inl,
          fracGrading_homogeneous w 𝔭 hhom (isWeightedHomogeneous_X ℚ w i),
          Sum.elim_inl]
      · rw [presentation_X_inr, hHomGen, Sum.elim_inr]
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero] at hP ⊢
  exact component_zero_of_grading _ ψ _ _ (IsFractionRing.injective _ _) hG hP m

end Presentation

theorem weighted_normalization_presentation : NormalizationPresentationOfPrereqs := by
  intro hfin hRing σ _ w 𝔭 hPrime hhom
  obtain ⟨hFinite, -, hic, -⟩ := hfin ℚ (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  obtain ⟨generators7, hSpanTop10⟩ := hFinite.fg_top
  choose h d hh hNotMem8 T s hs hsum hint using fun g : generators7 => hRing σ w 𝔭 hhom (g : _) g.1.2
  let genMap2 (y : Σ g : generators7, T g) :
      integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    ⟨quotientFractionMap2 𝔭 (s y.1 y.2) / quotientFractionMap2 𝔭 (h y.1), hint y.1 y.2 y.2.2⟩
  have hsurj : Function.Surjective (evalIntegralClosure 𝔭 genMap2) := by
    refine presentation_surjective 𝔭 genMap2 hSpanTop10 fun g hg =>
      ⟨∑ m ∈ (T ⟨g, hg⟩).attach, X (Sum.inr ⟨⟨g, hg⟩, m⟩), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [presentation_X_inr, genMap2]
    exact (Finset.sum_attach _ _).trans (hsum ⟨g, hg⟩).symm
  exact ⟨Σ g : generators7, T g, inferInstance, fun y => y.2 - d y.1,
    RingHom.ker (evalIntegralClosure 𝔭 genMap2), RingHom.ker_isPrime _, presentation_ker_comap 𝔭 genMap2,
    fun P hP m => presentation_ker_homogeneous 𝔭 genMap2 w _ hhom
      (fun y => fracGrading_integral_ratio hhom (hs y.1 y.2) (hh y.1) (hNotMem8 y.1) (hint y.1 y.2 y.2.2)) hP m,
    exists_monic_in_presentation_ker 𝔭 genMap2,
    fun y => ⟨s y.1 y.2, h y.1, hNotMem8 y.1, fraction_relation_mem_ker 𝔭 genMap2 (hNotMem8 y.1) rfl⟩,
    IsIntegrallyClosed.of_equiv (h := hic) (RingHom.quotientKerEquivOfSurjective hsurj).symm⟩

end ArithmeticCore.AbelianHeights2.Growth4
