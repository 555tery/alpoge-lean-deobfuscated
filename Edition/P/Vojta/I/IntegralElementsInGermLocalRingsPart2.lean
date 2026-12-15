/- Reading edition
Uses integral normalization and nonvanishing derivatives to extend local ring membership
of integral elements through a finite family of field generators.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Polynomial
open ArithmeticCore.V.Main7 (InvMemOfValNeZero)

private theorem minpoly_deriv_mul_mem_adjoin {A E L : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field E] [Field L] [Algebra A E] [IsFractionRing A E] [Algebra E L]
    [Algebra A L] [IsScalarTower A E L] [FiniteDimensional E L] [Algebra.IsSeparable E L] {x : L}
    (hx : Algebra.adjoin E {x} = ⊤) (hAx : IsIntegral A x) {y : L} (hy : IsIntegral A y) :
    aeval x (derivative (minpoly A x)) * y ∈ Algebra.adjoin A {x} := by
  have hDerivEq : aeval x (derivative (minpoly E x)) = aeval x (derivative (minpoly A x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' E hAx, derivative_map, aeval_map_algebraMap]
  rw [← hDerivEq]
  have key := traceForm_dualSubmodule_adjoin A E hx hAx
  have hmem : y ∈ (Algebra.traceForm E L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Submodule.mem_one]
    have hai : IsIntegral A a := adjoin_le_integralClosure hAx ha
    have := Algebra.isIntegral_trace (R := A) (L := E) (hy.mul hai)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact ⟨r, by simpa [Algebra.traceForm_apply] using hr⟩
  rw [key] at hmem
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  have hu : aeval x (derivative (minpoly E x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable E x).aeval_derivative_ne_zero (minpoly.aeval E x)
  simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu] using ha

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem integral_mem_adjoin_of_independent {K : Type} [Field K] [CharZero K] {s : ℕ}
    {T : Fin s → K} (hT : AlgebraicIndependent ℚ T) {y : K}
    (hy : y ∈ IntermediateField.adjoin ℚ (Set.range T))
    (hint : IsIntegral (Algebra.adjoin ℚ (Set.range T)) y) :
    y ∈ Algebra.adjoin ℚ (Set.range T) := by
  classical
  let R := Algebra.adjoin ℚ (Set.range T)
  have hUFM : UniqueFactorizationMonoid R :=
    hT.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsIntegrallyClosed R := inferInstance
  let E₀ := IntermediateField.adjoin ℚ (Set.range T)
  let f : E₀ →ₐ[R] K := IsScalarTower.toAlgHom R E₀ K
  have hint' : IsIntegral R (⟨y, hy⟩ : E₀) :=
    (isIntegral_algHom_iff f (FaithfulSMul.algebraMap_injective E₀ K)).mp hint
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have : (r : K) = y := congrArg Subtype.val hr
  exact this ▸ r.2

private theorem integral_mem_local_of_adjoin_root {K F : Type} [Field K] [CharZero K] [Field F]
    (z : RationalPoint2 K F) (hz : InvMemOfValNeZero z) (R : Subalgebra ℚ K) [Algebra.IsAlgebraic R K]
    (E : IntermediateField ℚ K) (hRE : R ≤ E.toSubalgebra)
    (hE : ∀ y ∈ E, IsIntegral R y → y ∈ z.A) {x : K} (hx : x ∈ z.A) {M : R[X]} (hM : M.Monic)
    (hMRoot2 : aeval x M = 0) (hM' : z.val (aeval x (derivative M)) ≠ 0) :
    ∀ y ∈ (IntermediateField.adjoin E {x}).restrictScalars ℚ, IsIntegral R y → y ∈ z.A := by
  intro y hy hyInt
  let : Algebra R E := RingHom.toAlgebra
    { toFun := fun r ↦ ⟨(r : K), hRE r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have : IsScalarTower R E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic R E := ⟨fun e ↦ (isAlgebraic_algHom_iff
    (IsScalarTower.toAlgHom R E K) (algebraMap E K).injective).mp
      (Algebra.IsAlgebraic.isAlgebraic _)⟩
  set A := integralClosure R E
  have : IsFractionRing A E := integralClosure.isFractionRing_of_algebraic fun r hr ↦ by
    apply Subtype.ext
    have : ((algebraMap R E r : E) : K) = 0 := by rw [hr]; rfl
    exact this
  have : IsIntegrallyClosed A := (isIntegrallyClosed_iff E).mpr fun {w} hw ↦
    ⟨⟨w, isIntegral_trans w hw⟩, rfl⟩
  have hxR : IsIntegral R x := ⟨M, hM, hMRoot2⟩
  have hxE : IsIntegral E x := hxR.tower_top
  set L := IntermediateField.adjoin E {x}
  have : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional hxE
  have : Algebra.IsSeparable E L := Algebra.IsSeparable.of_integral E L
  set g := IntermediateField.AdjoinSimple.gen E x
  have hgen : Algebra.adjoin E {g} = ⊤ :=
    (IntermediateField.adjoin.powerBasis hxE).adjoin_gen_eq_top
  have hcoe : ((RingHom.comp (algebraMap L K) (algebraMap A L)).comp (algebraMap R A)) =
      algebraMap R K := by ext; rfl
  have hAlgComp : (RingHom.comp (algebraMap L K) (algebraMap A L)) =
      (algebraMap E K).comp (algebraMap A E) := by ext; rfl
  have hint : ∀ w : L, ∀ q : R[X], q.Monic → aeval (w : K) q = 0 → IsIntegral A w := by
    intro w q hq hqw
    refine ⟨q.map (algebraMap R A), hq.map _, ?_⟩
    apply (algebraMap L K).injective
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    simpa [aeval_def] using hqw
  have hyL : y ∈ L := hy
  have hgIntegral : IsIntegral A g := hint g M hM hMRoot2
  obtain ⟨q, hq, hEvalY⟩ := hyInt
  have hyIntegral2 : IsIntegral A (⟨y, hyL⟩ : L) := hint _ q hq hEvalY
  have key := minpoly_deriv_mul_mem_adjoin hgen hgIntegral hyIntegral2
  have hadj : ∀ w ∈ Algebra.adjoin A {g}, (w : K) ∈ z.A := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff.mp hw]
      exact hx
    | algebraMap a =>
      have ha : IsIntegral R ((a : E) : K) :=
        a.2.map (IsScalarTower.toAlgHom R E K)
      exact hE _ (a : E).2 ha
    | add w₁ w₂ _ _ h₁ h₂ => exact z.A.add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => exact z.A.mul_mem h₁ h₂
  set u := aeval g (derivative (minpoly A g))
  have hu : (u : K) ∈ z.A := hadj _ (Polynomial.aeval_mem_adjoin_singleton A g)
  have hAevalZero : aeval g (M.map (algebraMap R A)) = 0 := by
    apply (algebraMap L K).injective
    rw [map_zero, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    exact hMRoot2
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun w : L ↦ (w : K)) hab))
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hgIntegral hAevalZero
  have hDerivVal5 : aeval g (derivative (M.map (algebraMap R A))) = u * aeval g h := by
    have h1 : eval₂ (algebraMap A L) g (minpoly A g) = 0 := minpoly.aeval A g
    rw [hh, derivative_mul, aeval_def, eval₂_add, eval₂_mul, eval₂_mul, h1, zero_mul, add_zero]
    rfl
  have hDerivEval2 : ((aeval g (derivative (M.map (algebraMap R A))) : L) : K) =
      aeval x (derivative M) := by
    rw [derivative_map, aeval_def]
    change algebraMap L K (eval₂ _ g _) = _
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    rfl
  have hh' : ((aeval g h : L) : K) ∈ z.A := hadj _ (Polynomial.aeval_mem_adjoin_singleton A g)
  have hValNeZero : z.val (u : K) ≠ 0 := by
    intro h0
    apply hM'
    rw [← hDerivEval2, hDerivVal5, IntermediateField.coe_mul, mem_and_val_mul z hu hh', h0, zero_mul]
  have hyA : ((u * ⟨y, hyL⟩ : L) : K) ∈ z.A := hadj _ key
  rw [IntermediateField.coe_mul] at hyA
  have hu0 : (u : K) ≠ 0 := by
    intro h0
    rw [h0, val_zero2] at hValNeZero
    exact hValNeZero rfl
  have := z.A.mul_mem (hz _ hu hValNeZero) hyA
  rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at this

private theorem integral_normalization_eval_and_deriv {R K : Type*} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] {p : R[X]} (hp : 1 ≤ p.natDegree) (t : K) :
    aeval (algebraMap R K p.leadingCoeff * t) p.integralNormalization =
        algebraMap R K p.leadingCoeff ^ (p.natDegree - 1) * aeval t p ∧
      algebraMap R K p.leadingCoeff *
          aeval (algebraMap R K p.leadingCoeff * t) (derivative p.integralNormalization) =
        algebraMap R K p.leadingCoeff ^ (p.natDegree - 1) * aeval t (derivative p) := by
  set c := algebraMap R K p.leadingCoeff
  have key : ∀ y : K,
      aeval (c * y) p.integralNormalization = c ^ (p.natDegree - 1) * aeval y p := by
    intro y
    rw [aeval_def, aeval_def]
    exact integralNormalization_eval₂_leadingCoeff_mul hp (algebraMap R K) y
  refine ⟨key t, ?_⟩
  have hCompEq : (p.integralNormalization.map (algebraMap R K)).comp (C c * X) =
      C (c ^ (p.natDegree - 1)) * p.map (algebraMap R K) := by
    apply Polynomial.funext
    intro y
    simp only [eval_comp, eval_mul, eval_C, eval_X, eval_map]
    rw [← aeval_def, ← aeval_def]
    exact key y
  have hd := congrArg (fun q ↦ eval t (derivative q)) hCompEq
  simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_mul, eval_C, eval_comp, eval_X, derivative_map, eval_map] at hd
  rw [aeval_def, aeval_def]
  exact hd

private def toAdjoinPolynomial {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) : (Algebra.adjoin ℚ (Set.range T))[X] :=
  (MvPolynomial.optionEquivLeft ℤ (Fin s) P).map
    (MvPolynomial.aeval fun i ↦ (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range T))).toRingHom

private theorem aeval_as_univariate {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) (g : K) :
    aeval g (toAdjoinPolynomial T P) = MvPolynomial.aeval (fun o : Option (Fin s) ↦ o.elim g T) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [toAdjoinPolynomial]
  | add p q hp hq =>
    simp only [toAdjoinPolynomial, map_add, Polynomial.map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [toAdjoinPolynomial, map_mul, Polynomial.map_mul] at hp ⊢
    rw [hp]
    cases o with
    | none => simp
    | some i => simp

private theorem derivative_as_univariate {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) :
    derivative (toAdjoinPolynomial T P) = toAdjoinPolynomial T (MvPolynomial.pderiv none P) := by
  simp only [toAdjoinPolynomial, Polynomial.derivative_map]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
    cases o with
    | none => simp; ring
    | some i => simp; ring

private theorem as_univariate_degree_and_leading_coeff {K : Type} [Field K] [CharZero K] {s : ℕ} {T : Fin s → K}
    (hT : AlgebraicIndependent ℚ T) (P : MvPolynomial (Option (Fin s)) ℤ) :
    (toAdjoinPolynomial T P).natDegree = (MvPolynomial.optionEquivLeft ℤ (Fin s) P).natDegree ∧
      ((toAdjoinPolynomial T P).leadingCoeff : K) =
        MvPolynomial.aeval T (MvPolynomial.optionEquivLeft ℤ (Fin s) P).leadingCoeff := by
  set ψ := (MvPolynomial.aeval (R := ℤ) fun i ↦ (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range T))).toRingHom with hψ
  have hcoe : ∀ q : MvPolynomial (Fin s) ℤ, ((ψ q : Algebra.adjoin ℚ (Set.range T)) : K) =
      MvPolynomial.aeval T q := by
    intro q
    rw [hψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.comp_aeval_apply _ ((Algebra.adjoin ℚ (Set.range T)).val.restrictScalars ℤ) q
  have hAlgIndepZ : AlgebraicIndependent ℤ T := hT.restrictScalars (Int.cast_injective (α := ℚ))
  have hinj : Function.Injective ψ := by
    intro p q hpq
    apply hAlgIndepZ
    rw [← hcoe, ← hcoe, hpq]
  refine ⟨Polynomial.natDegree_map_eq_of_injective hinj _, ?_⟩
  simp only [toAdjoinPolynomial]
  rw [← hψ, Polynomial.leadingCoeff_map_of_injective hinj, hcoe]

private theorem small_option_equiv_coeff {X b : ℕ} {σ : Type} {P : MvPolynomial (Option σ) ℤ}
    (hP : UniformSelection.PolyNorms.Small2 X b P) (k : ℕ) :
    UniformSelection.PolyNorms.Small2 X b ((MvPolynomial.optionEquivLeft ℤ σ P).coeff k) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_coeff_optionEquivLeft_le (R := ℤ) (S₁ := σ) P k).trans hP.1,
    le_trans ?_ hP.2⟩
  unfold UniformSelection.PolyNorms.coeffNatAbsSum5
  set Q := (MvPolynomial.optionEquivLeft ℤ σ P).coeff k with hQ
  have hinj : Set.InjOn (fun d : σ →₀ ℕ ↦ d.optionElim k) ↑Q.support := by
    intro d₁ _ d₂ _ h
    ext i
    simpa using congrArg (fun e ↦ e (some i)) h
  calc ∑ d ∈ Q.support, (Q.coeff d).natAbs
      = ∑ d ∈ Q.support, (P.coeff (d.optionElim k)).natAbs := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hQ, MvPolynomial.optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ Q.support.image (fun d ↦ d.optionElim k), (P.coeff e).natAbs :=
        (Finset.sum_image (f := fun e ↦ (P.coeff e).natAbs) hinj).symm
    _ ≤ ∑ e ∈ P.support, (P.coeff e).natAbs := by
        refine Finset.sum_le_sum_of_subset ?_
        intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        exact (MvPolynomial.mem_support_coeff_optionEquivLeft (R := ℤ)).mp hd

private theorem germ_adjoin_mem_local {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) :
    ∀ r ∈ Algebra.adjoin ℚ (Set.range 𝒢.T), r ∈ 𝒢.z.A := by
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact 𝒢.mem i
  | algebraMap q =>
    have hnum : ((q.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
    have hden : ((q.den : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem _ _
    have hWitness : 𝒢.z.val ((q.den : ℕ) : 𝒢.K) ≠ 0 := by
      rw [val_natCast2]
      exact_mod_cast q.den_nz
    have hinv := 𝒢.isLocal _ hden hWitness
    rw [show algebraMap ℚ 𝒢.K q = ((q.num : ℤ) : 𝒢.K) * ((q.den : ℕ) : 𝒢.K)⁻¹ by
      rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv]]
    exact Subring.mul_mem _ hnum hinv
  | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy

private theorem aeval_mem_of_mem3 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {g : 𝒢.K}
    (hg : g ∈ 𝒢.z.A) (p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X]) : aeval g p ∈ 𝒢.z.A := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (germ_adjoin_mem_local 𝒢 _ (p.coeff i).2) (Subring.pow_mem _ hg _)

private theorem exists_separable_annihilating_poly {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (hRefined : GermBasicProperties)
    (hAux61 : HasTranscendenceBound) {a X L : ℕ} (hr : 𝒢.Admissible4 a X L 3) {g : 𝒢.K} (hg : 𝒢.weightedSimplex X L g) :
    ∃ p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X], 1 ≤ p.natDegree ∧
      𝒢.z.val (p.leadingCoeff : 𝒢.K) ≠ 0 ∧ aeval g p = 0 ∧
        𝒢.z.val (aeval g (derivative p)) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hSpec := hRefined F 𝒢 a X L
  have hT : ∀ b, 𝒢.weightedSimplex X L (𝒢.T b) := ((hSpec.2.1 hX).2)
  have hd : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (𝒢.T b) = 0) → d g = 0 := by
    intro d hdMem
    rw [hSpec.2.2.1 d]
    simp [hdMem]
  obtain ⟨P, hPs, hP0, hP'⟩ := (hAux61 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a X L g (𝒢.locallyRealizable_mono_k (by norm_num) hr)
    𝒢.basis.1 hT hg hd
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim g 𝒢.T ∈ 𝒢.z.A := by
    intro o
    cases o with
    | none => exact hg.1
    | some i => exact 𝒢.mem i
  set p := toAdjoinPolynomial 𝒢.T P with hp
  have hDerivVal5 : 𝒢.z.val (aeval g (derivative p)) ≠ 0 := by
    rw [hp, derivative_as_univariate, aeval_as_univariate, (aeval_mem_and_val_aeval12 𝒢.z _ hmem _).2]
    exact hP'
  have hDegPos : 1 ≤ p.natDegree := by
    by_contra h
    have h0 : derivative p = 0 := derivative_of_natDegree_zero (by omega)
    rw [h0, map_zero, val_zero2] at hDerivVal5
    exact hDerivVal5 rfl
  have hQ : MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s) P ≠ 0 := by
    intro h
    have : p = 0 := by rw [hp, toAdjoinPolynomial, h, Polynomial.map_zero]
    rw [this, natDegree_zero] at hDegPos
    omega
  refine ⟨p, hDegPos, ?_, by rw [hp, aeval_as_univariate]; exact hP0, hDerivVal5⟩
  rw [(as_univariate_degree_and_leading_coeff 𝒢.basis.1 P).2, (aeval_mem_and_val_aeval12 𝒢.z _ 𝒢.mem _).2]
  refine hr.2.2.2 _ (leadingCoeff_ne_zero.mpr hQ) ?_
  exact small_mono10 (by omega) le_rfl (size_mono10 (by
      have := endpointCutWeight_mono_right a (show 2 ≤ 3 by norm_num); omega))
    (small_option_equiv_coeff hPs _)

private theorem exists_annihilating_poly_of_sized {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
    (hr : 𝒢.Admissible4 a X L 3) {f : 𝒢.K} (hf : Sized2 X L 𝒢.T f) :
    ∃ p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X], 𝒢.z.val (p.leadingCoeff : 𝒢.K) ≠ 0 ∧
      aeval f p = 0 := by
  obtain ⟨P, hP, hPs, hP0⟩ := hf
  have hX : 2 ≤ X := hr.2.2.1
  have hQ : MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s) P ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s)).injective (h.trans (map_zero _).symm))
  refine ⟨toAdjoinPolynomial 𝒢.T P, ?_, by rw [aeval_as_univariate]; exact hP0⟩
  rw [(as_univariate_degree_and_leading_coeff 𝒢.basis.1 P).2, (aeval_mem_and_val_aeval12 𝒢.z _ 𝒢.mem _).2]
  refine hr.2.2.2 _ (leadingCoeff_ne_zero.mpr hQ) ?_
  exact small_mono10 (by omega) le_rfl (size_mono10 (by omega)) (small_option_equiv_coeff hPs _)

private theorem adjoin_le_adjoin_scaled_generator {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K}
    {E : IntermediateField ℚ K} (hRE : R ≤ E.toSubalgebra) {c : R} (hc : (c : K) ≠ 0) (w : K)
    {S : Set K} (hS : S ⊆ E) :
    IntermediateField.adjoin ℚ (S ∪ {w}) ≤
      (IntermediateField.adjoin E {(c : K) * w}).restrictScalars ℚ := by
  rw [IntermediateField.adjoin_le_iff]
  have hsub : ∀ v ∈ E, v ∈ (IntermediateField.adjoin E {(c : K) * w}).restrictScalars ℚ :=
    fun v hWitness ↦ (IntermediateField.adjoin E {(c : K) * w}).algebraMap_mem ⟨v, hWitness⟩
  rintro v (hWitness | hWitness)
  · exact hsub v (hS hWitness)
  · rw [Set.mem_singleton_iff] at hWitness
    subst hWitness
    have hMem := hsub _ (hRE c.2)
    have hxm : (c : K) * v ∈ (IntermediateField.adjoin E {(c : K) * v}).restrictScalars ℚ :=
      (IntermediateField.mem_restrictScalars _).mpr (IntermediateField.mem_adjoin_simple_self _ _)
    have heq : v = ((c : K) * v) / (c : K) := by field_simp
    have hDivMem := div_mem hxm hMem
    rw [← heq] at hDivMem
    exact hDivMem

private theorem integral_mem_local_of_generators {K F ι : Type} [Field K] [CharZero K] [Field F]
    [Finite ι] (z : RationalPoint2 K F) (hz : InvMemOfValNeZero z) (R : Subalgebra ℚ K) [Algebra.IsAlgebraic R K]
    (E₀ : IntermediateField ℚ K) (hRE : R ≤ E₀.toSubalgebra)
    (h₀ : ∀ y ∈ E₀, IsIntegral R y → y ∈ z.A) (t : ι → K)
    (htop : IntermediateField.adjoin ℚ (Set.range t) = ⊤) (c : ι → R) (hc : ∀ l, (c l : K) ≠ 0)
    (hx : ∀ l, (c l : K) * t l ∈ z.A) (M : ι → R[X]) (hM : ∀ l, (M l).Monic)
    (hMRoot2 : ∀ l, aeval ((c l : K) * t l) (M l) = 0)
    (hM' : ∀ l, z.val (aeval ((c l : K) * t l) (derivative (M l))) ≠ 0) :
    ∀ y : K, IsIntegral R y → y ∈ z.A := by
  classical
  have := Fintype.ofFinite ι
  have hAdjoinLe : ∀ S : Set K, E₀ ≤ IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ S) :=
    fun S y hy ↦ IntermediateField.subset_adjoin ℚ _ (Or.inl hy)
  have key : ∀ S : Finset ι, ∀ y ∈ IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' S),
      IsIntegral R y → y ∈ z.A := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y hy hint
      refine h₀ y ?_ hint
      have hle : IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' (∅ : Finset ι)) ≤ E₀ := by
        rw [IntermediateField.adjoin_le_iff]
        simp
      exact hle hy
    | insert l S hl ih =>
      intro y hy hint
      have hRS : R ≤ (IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' S)).toSubalgebra :=
        hRE.trans (hAdjoinLe _)
      refine integral_mem_local_of_adjoin_root z hz R _ hRS ih (hx l) (hM l) (hMRoot2 l) (hM' l) y ?_ hint
      have hUnionInsert : (E₀ : Set K) ∪ t '' ↑(insert l S) = ((E₀ : Set K) ∪ t '' S) ∪ {t l} := by
        rw [Finset.coe_insert, Set.image_insert_eq]
        ext v
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hUnionInsert] at hy
      exact adjoin_le_adjoin_scaled_generator hRS (hc l) (t l)
        (IntermediateField.subset_adjoin ℚ _) hy
  intro y hint
  refine key Finset.univ y ?_ hint
  have hle : IntermediateField.adjoin ℚ (Set.range t) ≤
      IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' (Finset.univ : Finset ι)) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨j, by simp, rfl⟩)
  rw [htop] at hle
  exact hle trivial

theorem germ_local_membership_of_integrality : SizedMembershipAssembly := by
  intro hRefined hAux61 F ι _ _ _ 𝒢 a X L t hr ht htop f hf
  refine ⟨?_, hf⟩
  set R := Algebra.adjoin ℚ (Set.range 𝒢.T) with hRDef
  have : Algebra.IsAlgebraic R 𝒢.K := 𝒢.basis.isAlgebraic
  have hValZero : 𝒢.z.val (0 : 𝒢.K) = 0 := val_zero2 𝒢.z
  have hValPow : ∀ (y : 𝒢.K) (hy : y ∈ 𝒢.z.A) (n : ℕ), 𝒢.z.val (y ^ n) = 𝒢.z.val y ^ n := by
    intro y hy n
    have h1 := val_coe 𝒢.z (⟨y, hy⟩ ^ n)
    rw [SubmonoidClass.coe_pow] at h1
    rw [h1, map_pow, ← val_coe]
  choose p hpdeg hpAux4 hpVanish hFactorNe2 using fun l ↦ exists_separable_annihilating_poly 𝒢 hRefined hAux61 hr (ht l)
  have hLeadMem : ∀ l, ((p l).leadingCoeff : 𝒢.K) ∈ 𝒢.z.A :=
    fun l ↦ germ_adjoin_mem_local 𝒢 _ (p l).leadingCoeff.2
  have hc : ∀ l, ((p l).leadingCoeff : 𝒢.K) ≠ 0 := fun l h ↦ hpAux4 l (by rw [h, hValZero])
  have hx : ∀ l, ((p l).leadingCoeff : 𝒢.K) * t l ∈ 𝒢.z.A := fun l ↦ mul_mem (hLeadMem l) (ht l).1
  have hp0 : ∀ l, p l ≠ 0 := fun l h ↦ by
    have := hpdeg l
    rw [h, natDegree_zero] at this
    omega
  have hnorm : ∀ l, aeval (((p l).leadingCoeff : 𝒢.K) * t l) (p l).integralNormalization =
        ((p l).leadingCoeff : 𝒢.K) ^ ((p l).natDegree - 1) * aeval (t l) (p l) ∧
      ((p l).leadingCoeff : 𝒢.K) *
          aeval (((p l).leadingCoeff : 𝒢.K) * t l) (derivative (p l).integralNormalization) =
        ((p l).leadingCoeff : 𝒢.K) ^ ((p l).natDegree - 1) * aeval (t l) (derivative (p l)) :=
    fun l ↦ integral_normalization_eval_and_deriv (hpdeg l) (t l)
  have hint : ∀ y : 𝒢.K, IsIntegral R y → y ∈ 𝒢.z.A := by
    refine integral_mem_local_of_generators 𝒢.z 𝒢.isLocal R (IntermediateField.adjoin ℚ (Set.range 𝒢.T))
      (IntermediateField.algebra_adjoin_le_adjoin ℚ _) ?_ t htop (fun l ↦ (p l).leadingCoeff) hc hx
      (fun l ↦ (p l).integralNormalization) (fun l ↦ monic_integralNormalization (hp0 l)) ?_ ?_
    · intro y hy hyi
      exact germ_adjoin_mem_local 𝒢 _ (integral_mem_adjoin_of_independent 𝒢.basis.1 hy hyi)
    · intro l
      have := (hnorm l).1
      simp only [hpVanish l, mul_zero] at this
      exact this
    · intro l hlMem
      have h2 := (hnorm l).2
      have hDerivEval : aeval (((p l).leadingCoeff : 𝒢.K) * t l) (derivative (p l).integralNormalization)
          ∈ 𝒢.z.A := aeval_mem_of_mem3 𝒢 (hx l) _
      have hIntegral73 : aeval (t l) (derivative (p l)) ∈ 𝒢.z.A := aeval_mem_of_mem3 𝒢 (ht l).1 _
      have h3 := congrArg 𝒢.z.val h2
      rw [mem_and_val_mul 𝒢.z (hLeadMem l) hDerivEval, hlMem, mul_zero,
        mem_and_val_mul 𝒢.z (pow_mem (hLeadMem l) _) hIntegral73, hValPow _ (hLeadMem l)] at h3
      exact mul_ne_zero (pow_ne_zero _ (hpAux4 l)) (hFactorNe2 l) h3.symm
  obtain ⟨q, hNeZero12, hqf⟩ := exists_annihilating_poly_of_sized 𝒢 hr hf
  have hIntegral73 : (q.leadingCoeff : 𝒢.K) ∈ 𝒢.z.A := germ_adjoin_mem_local 𝒢 _ q.leadingCoeff.2
  have hLeadNeZero : (q.leadingCoeff : 𝒢.K) ≠ 0 := fun h ↦ hNeZero12 (by rw [h, hValZero])
  have hmul : (q.leadingCoeff : 𝒢.K) * f ∈ 𝒢.z.A := by
    have := hint _ (isIntegral_leadingCoeff_smul q f hqf)
    rwa [Subalgebra.smul_def] at this
  have hinv := 𝒢.isLocal _ hIntegral73 hNeZero12
  have : f = (q.leadingCoeff : 𝒢.K)⁻¹ * ((q.leadingCoeff : 𝒢.K) * f) := by
    rw [← mul_assoc, inv_mul_cancel₀ hLeadNeZero, one_mul]
  rw [this]
  exact mul_mem hinv hmul

end ArithmeticCore.V.AtlasAssembly
