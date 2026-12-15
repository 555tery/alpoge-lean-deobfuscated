/- Reading edition
Shows the x-coordinate of an integer Frobenius combination applied to a point with
transcendental x is a fixed rational function, using the generic point over the curve's
function field.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

public section

namespace ArithmeticResults

open Polynomial WeierstrassCurve

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private noncomputable def ringHomToZModAlgHom {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod p) A]
    [Algebra (ZMod p) B] (f : A →+* B) : A →ₐ[ZMod p] B where
  __ := f
  commutes' c := RingHom.congr_fun
    (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) B)) c

private noncomputable def frobeniusAlgHom2 (F : Type*) [Field F] [Algebra (ZMod p) F] :
    F →ₐ[ZMod p] F :=
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  ringHomToZModAlgHom (frobenius F p)

private lemma frobeniusAlgHom_apply2 (F : Type*) [Field F] [Algebra (ZMod p) F] (z : F) :
    frobeniusAlgHom2 (p := p) F z = z ^ p := rfl

private lemma algHom_comp_frobenius {F K : Type*} [Field F] [Field K] [Algebra (ZMod p) F]
    [Algebra (ZMod p) K] (g : F →ₐ[ZMod p] K) (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p) :
    g.comp (frobeniusAlgHom2 F) = φ.comp g :=
  AlgHom.ext fun z => by simp [frobeniusAlgHom_apply2, hφ]

private lemma frobComb_map_comm {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K)
    (ψ : L →ₐ[ZMod p] L) (g : K →ₐ[ZMod p] L) (hg : g.comp φ = ψ.comp g) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) g (frobeniusQuadraticAction W φ i j l P) =
      frobeniusQuadraticAction W ψ i j l (Affine.Point.map (W' := W) g P) := by
  have h : ∀ Q, Affine.Point.map (W' := W) g (Affine.Point.map (W' := W) φ Q) =
      Affine.Point.map (W' := W) ψ (Affine.Point.map (W' := W) g Q) := fun Q => by
    rw [Affine.Point.map_map, Affine.Point.map_map, hg]
  simp only [frobeniusQuadraticAction, map_add, map_zsmul, h]

private lemma frobComb_neg2 {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    frobeniusQuadraticAction W φ i j l (-P) = -frobeniusQuadraticAction W φ i j l P := by
  simp only [frobeniusQuadraticAction, map_neg, smul_neg, neg_add]

private lemma affine_point_map_x_rep {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (g : K →ₐ[ZMod p] L)
    (Q : (W.baseChange K).toAffine.Point) (n : Fin 2) :
    (Affine.Point.map (W' := W) g Q).xRep n = g (Q.xRep n) := by
  rcases Q with _ | ⟨x, y, h⟩
  · show (Affine.Point.map (W' := W) g 0).xRep n = g ((0 : (W.baseChange K).toAffine.Point).xRep n)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases n <;> simp
  · fin_cases n <;> simp [Affine.Point.xRep, Affine.Point.map_some]

private noncomputable def genericX (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ X)

private noncomputable def genericY (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.root _)

private lemma generic_equation (W : WeierstrassCurve (ZMod p)) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation (genericX W) (genericY W) := by
  have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
  have h := congrArg (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) h0
  rw [Affine.equation_iff']
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  simp only [genericX, genericY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, IsScalarTower.algebraMap_apply (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    Polynomial.algebraMap_eq]
  linear_combination h

private noncomputable def genericPoint2 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Point :=
  .some (genericX W) (genericY W) ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (by
    simpa [WeierstrassCurve.baseChange] using hΔ)).mp (generic_equation W))

private noncomputable def coordRingEvalHom (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y) :
    W.toAffine.CoordinateRing →ₐ[ZMod p] K :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (aeval x) y (by
    rw [Affine.equation_iff'] at h
    simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
    simp only [AlgHom.coe_toRingHom, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h)

private lemma coordRingEvalHom_injective (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : Function.Injective (coordRingEvalHom W h) := by
  have : Module.Finite (ZMod p)[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis W.toAffine)
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  rw [← Algebra.norm_eq_zero_iff (R := (ZMod p)[X])]
  by_contra hNonzero
  apply hx
  refine ⟨_, hNonzero, ?_⟩
  have hf' : aeval x a + aeval x b * y = 0 := by
    rw [← hf]
    simp [coordRingEvalHom, Affine.CoordinateRing.smul]
  rw [Affine.equation_iff'] at h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
  rw [Affine.CoordinateRing.norm_smul_basis]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  linear_combination (aeval x a - aeval x b * (y + algebraMap (ZMod p) K W.a₁ * x +
    algebraMap (ZMod p) K W.a₃)) * hf' + aeval x b ^ 2 * h

private noncomputable def negationInvolution (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.CoordinateRing →ₐ[(ZMod p)[X]] W.toAffine.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId _ _)
    (-AdjoinRoot.root _ - AdjoinRoot.of _ (C W.a₁ * X + C W.a₃)) (by
      have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
      simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
      change eval₂ _ _ (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
        AlgHom.coe_toRingHom, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, map_add, map_mul,
        map_pow]
      linear_combination h0)

private lemma negationInvolution_involutive (W : WeierstrassCurve (ZMod p))
    (f : W.toAffine.CoordinateRing) : negationInvolution W (negationInvolution W f) = f := by
  have : (negationInvolution W).comp (negationInvolution W) = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp only [negationInvolution, AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_sub, map_neg,
      AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun this f

private lemma exists_poly_of_negation_fixed (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (u : W.toAffine.CoordinateRing) (hu : negationInvolution W u = u) :
    ∃ e : (ZMod p)[X], u = AdjoinRoot.of _ e := by
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq u
  refine ⟨a, ?_⟩
  have hb : b = 0 := by
    by_contra hb
    have hz : (b * (C W.a₁ * X + C W.a₃)) • (1 : W.toAffine.CoordinateRing) +
        (2 * b) • AdjoinRoot.mk W.toAffine.polynomial X = 0 := by
      simp only [map_add, map_smul, map_one, AdjoinRoot.mk_X, negationInvolution,
        AdjoinRoot.liftAlgHom_root] at hu
      simp only [Affine.CoordinateRing.smul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul,
        map_add, map_ofNat] at hu ⊢
      linear_combination -1 * hu
    obtain ⟨h1, h2⟩ := Affine.CoordinateRing.smul_basis_eq_zero hz
    have hc : C W.a₁ * X + C W.a₃ = 0 := (mul_eq_zero.mp h1).resolve_left hb
    have h2' : (2 : (ZMod p)[X]) = 0 := (mul_eq_zero.mp h2).resolve_right hb
    have hA7 : W.a₁ = 0 := by simpa using congrArg (coeff · 1) hc
    have haLower2 : W.a₃ = 0 := by simpa using congrArg (coeff · 0) hc
    have hTwoK : (2 : ZMod p) = 0 := by simpa using congrArg (coeff · 0) h2'
    apply hΔ
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, hA7, haLower2]
    linear_combination (-8 * W.a₂ ^ 2 * (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) - 32 * W.a₄ ^ 3 -
      216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) * hTwoK
  subst hb
  simp [Affine.CoordinateRing.smul]

omit [Fact p.Prime] in
private lemma adjoinRoot_of_injective (W : WeierstrassCurve (ZMod p)) :
    Function.Injective (AdjoinRoot.of W.toAffine.polynomial) := by
  rw [← AdjoinRoot.algebraMap_eq]
  exact FaithfulSMul.algebraMap_injective _ _

private noncomputable def functionFieldEvalHom (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : W.toAffine.FunctionField →ₐ[ZMod p] K :=
  IsFractionRing.liftAlgHom (coordRingEvalHom_injective W h hx)

private lemma functionFieldEvalHom_algebraMap (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (f : W.toAffine.CoordinateRing) :
    functionFieldEvalHom W h hx (algebraMap _ _ f) = coordRingEvalHom W h f := by
  simp [functionFieldEvalHom, IsFractionRing.lift_algebraMap]

private lemma functionFieldEvalHom_of_poly (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (q : (ZMod p)[X]) :
    functionFieldEvalHom W h hx (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of W.toAffine.polynomial q)) = aeval x q := by
  rw [functionFieldEvalHom_algebraMap]
  simp [coordRingEvalHom]

private lemma genericPoint_map_eq (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    {K : Type} [Field K] [Algebra (ZMod p) K] {x y : K}
    (h : (W.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x) :
    Affine.Point.map (W' := W) (functionFieldEvalHom W h.1 hx) (genericPoint2 W hΔ) = .some x y h := by
  rw [genericPoint2, Affine.Point.map_some]
  simp only [Affine.Point.some.injEq, genericX, genericY, functionFieldEvalHom_algebraMap]
  simp [coordRingEvalHom]

private lemma negation_comp_injective (W : WeierstrassCurve (ZMod p)) :
    Function.Injective ((IsScalarTower.toAlgHom (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField).comp ((negationInvolution W).restrictScalars (ZMod p))) :=
  (IsFractionRing.injective _ _).comp
    (Function.LeftInverse.injective (negationInvolution_involutive W))

private noncomputable def functionFieldNegation (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.FunctionField →ₐ[ZMod p] W.toAffine.FunctionField :=
  IsFractionRing.liftAlgHom (negation_comp_injective W)

private lemma functionFieldNegation_algebraMap (W : WeierstrassCurve (ZMod p)) (f : W.toAffine.CoordinateRing) :
    functionFieldNegation W (algebraMap _ _ f) = algebraMap _ _ (negationInvolution W f) := by
  rw [functionFieldNegation, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

private lemma genericPoint_map_negation (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    Affine.Point.map (W' := W) (functionFieldNegation W) (genericPoint2 W hΔ) = -genericPoint2 W hΔ := by
  rw [genericPoint2, Affine.Point.map_some, Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq, genericX, genericY, functionFieldNegation_algebraMap]
  constructor
  · simp [negationInvolution]
  · simp only [negationInvolution, AdjoinRoot.liftAlgHom_root,
      Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃, IsScalarTower.algebraMap_apply (ZMod p)
        W.toAffine.CoordinateRing W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq',
      RingHom.comp_apply, Polynomial.algebraMap_eq, map_sub, map_neg, map_add, map_mul]
    ring

private lemma exists_rational_x_of_map_neg (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (Q : (W.baseChange W.toAffine.FunctionField).toAffine.Point)
    (hQ : Affine.Point.map (W' := W) (functionFieldNegation W) Q = -Q) :
    ∃ N D : (ZMod p)[X], IsCoprime N D ∧
      Q.xRep 0 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ D) =
        Q.xRep 1 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ N) := by
  rcases Q with _ | ⟨x₁, y₁, h₁⟩
  · exact ⟨1, 0, isCoprime_one_left, by simp [Affine.Point.xRep]⟩
  rw [Affine.Point.map_some, Affine.Point.neg_some] at hQ
  have hx₁ : functionFieldNegation W x₁ = x₁ := (Affine.Point.some.inj hQ).1
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) x₁
  have hinj : Function.Injective
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) :=
    IsFractionRing.injective _ _
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hNonzero20 : negationInvolution W g ≠ 0 := fun h0 => hg0 (by
    rw [← negationInvolution_involutive W g, h0, map_zero])
  have haAux : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hg0
  have hAlgebraMap : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (negationInvolution W g) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hNonzero20
  have hrel : negationInvolution W f * g = f * negationInvolution W g := by
    apply hinj
    rw [map_div₀, functionFieldNegation_algebraMap, functionFieldNegation_algebraMap, div_eq_div_iff hAlgebraMap haAux] at hx₁
    rw [map_mul, map_mul, hx₁]
  obtain ⟨e, he⟩ := exists_poly_of_negation_fixed W hΔ (f * negationInvolution W g) (by
    rw [map_mul, negationInvolution_involutive, hrel])
  obtain ⟨n, hn⟩ := exists_poly_of_negation_fixed W hΔ (g * negationInvolution W g) (by
    rw [map_mul, negationInvolution_involutive, mul_comm])
  have hnNeZero : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact mul_ne_zero hg0 hNonzero20 hn
  have key : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g *
        algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ n) =
      algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ e) := by
    rw [← hn, ← he, map_mul, map_mul]
    field_simp
  have hSelection := isCoprime_div_gcd_div_gcd (p := e) hnNeZero
  have hdNonneg : GCDMonoid.gcd e n ≠ 0 := gcd_ne_zero_of_right hnNeZero
  have heBound2 := (EuclideanDomain.mul_div_cancel' hdNonneg (gcd_dvd_left e n)).symm
  have hn' := (EuclideanDomain.mul_div_cancel' hdNonneg (gcd_dvd_right e n)).symm
  generalize GCDMonoid.gcd e n = d at hSelection hdNonneg heBound2 hn'
  refine ⟨e / d, n / d, hSelection, ?_⟩
  have hSndZero : Function.Injective fun q : (ZMod p)[X] =>
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (AdjoinRoot.of W.toAffine.polynomial q) := hinj.comp (adjoinRoot_of_injective W)
  have hDep2 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of _ d) ≠ 0 := fun h0 => hdNonneg (hSndZero (h0.trans (by simp)))
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  apply mul_left_cancel₀ hDep2
  rw [heBound2, hn', map_mul, map_mul, map_mul, map_mul] at key
  linear_combination key

theorem frobenius_combination_x_rational : FrobeniusActionRationalXRep := by
  intro p _ W hΔ i j l
  obtain ⟨N, D, hcop, hND⟩ := exists_rational_x_of_map_neg W hΔ
    (frobeniusQuadraticAction W (frobeniusAlgHom2 W.toAffine.FunctionField) i j l (genericPoint2 W hΔ))
    (((frobComb_map_comm W (frobeniusAlgHom2 _) (frobeniusAlgHom2 _) (functionFieldNegation W)
      (algHom_comp_frobenius _ _ (frobeniusAlgHom_apply2 _)) i j l (genericPoint2 W hΔ)).trans
        (congrArg (frobeniusQuadraticAction W (frobeniusAlgHom2 _) i j l)
          (genericPoint_map_negation W hΔ))).trans (frobComb_neg2 _ _ _ _ _ _))
  refine ⟨N, D, fun K _ _ φ hφ x y h hx => ⟨hcop, ?_⟩⟩
  have hComposite := (frobComb_map_comm W (frobeniusAlgHom2 _) φ (functionFieldEvalHom W h.1 hx)
    (algHom_comp_frobenius _ φ hφ) i j l (genericPoint2 W hΔ)).trans
      (congrArg (frobeniusQuadraticAction W φ i j l) (genericPoint_map_eq W hΔ h hx))
  rw [← hComposite, affine_point_map_x_rep, affine_point_map_x_rep, ← functionFieldEvalHom_of_poly W h.1 hx,
      ← functionFieldEvalHom_of_poly W h.1 hx, ← map_mul,
    ← map_mul, hND]

end ArithmeticResults
