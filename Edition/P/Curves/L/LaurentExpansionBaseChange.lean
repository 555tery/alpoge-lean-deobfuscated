/- Reading edition
Extends Laurent series expansions of function fields along algebraic constant extensions,
preserving orders and valuation rings, and relates pole-bounded functions to integral
closures.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace base_change_expansion_proof

open MilnorWood2 IntermediateField
open scoped LaurentSeries

theorem coeff_order_ne_zero {R : Type} [Zero R] {x : HahnSeries ℤ R} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hx

theorem order_nonneg_iff {R : Type} [Zero R] (x : HahnSeries ℤ R) :
    0 ≤ x.order ↔ ∀ n < 0, x.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hlt
    exact coeff_order_ne_zero hx (h _ hlt)

theorem order_inv3 {F : Type} [Field F] {x : F⸨X⸩} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

section
variable (k k' : Type) [Field k] [Field k'] [Algebra k k']

def laurentMap : k⸨X⸩ →ₐ[k] k'⸨X⸩ where
  toFun x := x.map (algebraMap k k')
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    ext n
    have := congrArg (fun s : k'⸨X⸩ => s.coeff n)
      (HahnSeries.map_mul (Γ := ℤ) ((algebraMap k k' : k →+* k') : k →ₙ+* k')
        (x := x) (y := y))
    exact this
  map_zero' := by
    ext
    simp
  map_add' x y := by
    ext
    simp
  commutes' a := by
    ext n
    have h1 : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
      rw [HahnSeries.algebraMap_apply']
      simp
    have h2 : (algebraMap k k'⸨X⸩ a) = HahnSeries.C (algebraMap k k' a) := by
      rw [HahnSeries.algebraMap_apply']
      simp [PowerSeries.algebraMap_apply]
    rw [h1, h2, HahnSeries.map_coeff, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp

theorem algebraMap_eq_C2 (a : k) :
    algebraMap k k'⸨X⸩ a = HahnSeries.C (algebraMap k k' a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply]

theorem laurentMap_coeff (x : k⸨X⸩) (n : ℤ) :
    (laurentMap k k' x).coeff n = algebraMap k k' (x.coeff n) := rfl

theorem laurentMap_order (x : k⸨X⸩) : (laurentMap k k' x).order = x.order := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : laurentMap k k' x ≠ 0 := by
    intro h
    apply coeff_order_ne_zero hx
    have := congrArg (fun s : k'⸨X⸩ => s.coeff x.order) h
    simpa [laurentMap_coeff] using this
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [laurentMap_coeff]
    simpa using coeff_order_ne_zero hx
  · by_contra hlt
    push Not at hlt
    have := coeff_order_ne_zero hx'
    rw [laurentMap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero] at this
    exact this rfl

def constantSeriesAlgHom : k' →ₐ[k] k'⸨X⸩ where
  toRingHom := algebraMap k' k'⸨X⸩
  commutes' a := by
    change algebraMap k' k'⸨X⸩ (algebraMap k k' a) = algebraMap k k'⸨X⸩ a
    rw [algebraMap_eq_C2 k' k', algebraMap_eq_C2 k k']
    simp

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K'] [Algebra.IsPushout k K k' K']

def lift (j : K →ₐ[k] k⸨X⸩) : K' →ₐ[k'] k'⸨X⸩ :=
  { (Algebra.pushoutDesc K' ((laurentMap k k').comp j) (constantSeriesAlgHom k k')
      (fun _ _ => mul_comm _ _)).toRingHom with
    commutes' := fun a => by
      have := Algebra.pushoutDesc_right K' ((laurentMap k k').comp j) (constantSeriesAlgHom k k')
        (fun _ _ => mul_comm _ _) a
      convert this using 1
      rfl }

theorem lift_algebraMap2 (j : K →ₐ[k] k⸨X⸩) (f : K) :
    lift (K' := K') j (algebraMap K K' f) = laurentMap k k' (j f) :=
  Algebra.pushoutDesc_left K' ((laurentMap k k').comp j) (constantSeriesAlgHom k k') _ f

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

omit [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'] in
theorem order_nonneg_of_basis_sum (j : K →ₐ[k] k⸨X⸩) (J : K' →ₐ[k'] k'⸨X⸩)
    (hIndexJ : ∀ f, J (algebraMap K K' f) = laurentMap k k' (j f)) {ι : Type}
    (b : Module.Basis ι k k') (s : Finset ι) (c : ι → K)
    (h : 0 ≤ (J (∑ i ∈ s, algebraMap K K' (c i) * algebraMap k' K' (b i))).order) :
    ∀ i ∈ s, 0 ≤ (j (c i)).order := by
  rw [order_nonneg_iff] at h
  have key : ∀ n < 0, ∀ i ∈ s, (j (c i)).coeff n = 0 := by
    intro n hn
    have h1 := h n hn
    have h2 : ∑ i ∈ s, (j (c i)).coeff n • b i = 0 := by
      rw [← h1, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hIndexJ, AlgHom.commutes, algebraMap_eq_C2 k' k', HahnSeries.C_apply,
        HahnSeries.coeff_mul_single_zero, laurentMap_coeff, Algebra.smul_def]
      simp
    exact linearIndependent_iff'.mp b.linearIndependent s _ h2
  intro i hi
  rw [order_nonneg_iff]
  exact fun n hn => key n hn i hi

theorem mem_subsystem_iff [Algebra.IsPushout k K k' K'] [Algebra.IsAlgebraic k k'] (j : K →ₐ[k] k⸨X⸩)
    (J : K' →ₐ[k'] k'⸨X⸩) (hIndexJ : ∀ f, J (algebraMap K K' f) = laurentMap k k' (j f)) (z : K)
    (hz : (j z).order = 1) (W : ValuationSubring K')
    (hW : ∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) (f : K') :
    f ∈ W ↔ 0 ≤ (J f).order := by
  have hk : ∀ a : k, algebraMap k K' a ∈ W := by
    intro a
    rw [IsScalarTower.algebraMap_apply k K K', hW, AlgHom.commutes]
    rw [algebraMap_eq_C2 k k, HahnSeries.order_C]
  have hk' : ∀ a : k', algebraMap k' K' a ∈ W := by
    intro a
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := k) a
    let φ : k →+* W :=
      { toFun := fun c => ⟨algebraMap k K' c, hk c⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x y)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x y) }
    have hcomp : (algebraMap W K').comp φ = algebraMap k K' := by
      ext c
      rfl
    have hint : IsIntegral W (algebraMap k' K' a) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def,
        Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, hpa, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  have hle : ∀ f, 0 ≤ (J f).order → f ∈ W := by
    intro f hf
    let b := Module.Basis.ofVectorSpace k k'
    let B := (Algebra.IsPushout.out (R := k) (S := K) (R' := k') (S' := K')).basis b
    have hB : ∀ i, B i = algebraMap k' K' (b i) := fun i => by
      rw [IsBaseChange.basis_apply]
      rfl
    have hf' : f = ∑ i ∈ (B.repr f).support,
        algebraMap K K' (B.repr f i) * algebraMap k' K' (b i) := by
      conv_lhs => rw [← B.linearCombination_repr f]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Algebra.smul_def, hB]
    rw [hf'] at hf ⊢
    have hc := order_nonneg_of_basis_sum j J hIndexJ b _ _ hf
    exact sum_mem fun i hi => mul_mem ((hW _).2 (hc i hi)) (hk' _)
  refine ⟨fun hResult3 => ?_, hle f⟩
  by_contra hneg
  push Not at hneg
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hneg
  have hJ7 : (J (algebraMap K K' z)).order = 1 := by
    rw [hIndexJ, laurentMap_order, hz]
  have hZero : J (algebraMap K K' z) ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hJ7
    exact absurd hJ7 (by norm_num)
  have hjSpec2 : j z ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hz
    exact absurd hz (by norm_num)
  have hJSpec3 : J f ≠ 0 := (map_ne_zero J).2 hfNe
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (J f).order = -(n : ℤ) := ⟨(-(J f).order).toNat, by omega⟩
  have hg0 : J (f * algebraMap K K' z ^ n) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero hJSpec3 (pow_ne_zero _ hZero)
  have hg : (J (f * algebraMap K K' z ^ n)).order = 0 := by
    rw [map_mul, map_pow, HahnSeries.order_mul hJSpec3 (pow_ne_zero _ hZero), HahnSeries.order_pow,
      hJ7, hn]
    simp
  have hgi : (f * algebraMap K K' z ^ n)⁻¹ ∈ W :=
    hle _ (by rw [map_inv₀, order_inv3 hg0, hg, neg_zero])
  have hmem : algebraMap K K' (z ^ n)⁻¹ ∈ W := by
    have : algebraMap K K' (z ^ n)⁻¹ = f * (f * algebraMap K K' z ^ n)⁻¹ := by
      rw [map_inv₀, map_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ hfNe, one_mul]
    rw [this]
    exact mul_mem hResult3 hgi
  rw [hW, map_inv₀, map_pow, order_inv3 (pow_ne_zero _ hjSpec2), HahnSeries.order_pow, hz] at hmem
  simp at hmem
  omega

end

theorem poleBounded_iff_mem_closure (hG : ArithmeticPrerequisites) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (hK : IsFunctionField2 k K) (j : K →ₐ[k] k⸨X⸩) {φ : K} (hφ : Field.IsRegularAwayFromCenter j φ)
    (hOrderNeg3 : (j φ).order < 0) (hφt : Transcendental k φ) (f : K) :
    Field.IsRegularAwayFromCenter j f ↔ f ∈ integralClosureAdjoin k φ := by
  have hfin : FiniteDimensional k⟮φ⟯ K := (hG.hExtension12 k K hK.1).1 φ hφt
  obtain ⟨-, hClosure19, hRatioBound, -, -⟩ := hG.closure k K φ hφt hfin
  have hDerivAux3 := (hG.hGeneratorData2 k K hK.1 φ hφt).2.1
  have hφc : φ ∈ integralClosureAdjoin k φ := by
    show IsIntegral _ φ
    exact isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ}))
  constructor
  · intro hf
    let A : Subring K := (integralClosureAdjoin k φ).toSubring
    have : IsDedekindDomain A := hClosure19
    have : IsFractionRing A K := by
      refine IsFractionRing.of_field A K fun x => ?_
      obtain ⟨c, hc, hc0, hcx⟩ := hRatioBound x
      have hMemA : c ∈ integralClosureAdjoin k φ := by
        show IsIntegral _ c
        exact isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {φ}))
      refine ⟨⟨c * x, hcx⟩, ⟨c, hMemA⟩, ?_⟩
      exact (mul_div_cancel_left₀ x hc0).symm
    refine (hG.hNormalize4 K A ‹_› ‹_›).1 A le_rfl f fun W hW => ?_
    exact hf W (fun a => hW (Subalgebra.algebraMap_mem (integralClosureAdjoin k φ) a)) ⟨φ, hW hφc, hOrderNeg3⟩
  · intro hf P hP hy
    exact (hDerivAux3 P hP).2 (hφ P hP hy) hf

theorem base_change_expansion : BaseChangeConsequenceOfInput := by
  intro hG hChartInv k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hgen j hz
  obtain ⟨hProj3, hK', hLimit4⟩ := hG.hSecondCompanion2 k K k' K' hK halg hgen
  have := hProj3
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  obtain ⟨z, hz⟩ := hz
  let J : K' →ₐ[k'] k'⸨X⸩ := lift j
  have hIndexJ : ∀ f, J (algebraMap K K' f) = laurentMap k k' (j f) := lift_algebraMap2 j
  have hW : ∀ W : ValuationSubring K', (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) →
      ∀ f, f ∈ W ↔ 0 ≤ (J f).order := fun W hW f => mem_subsystem_iff j J hIndexJ z hz W hW f
  have hKAux6 : HasRiemannRochGenus k K _ := ((hG.hArithmeticData2 k K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨φ, hφ, hOrderNeg3⟩ := hG.closureBound k K _ j hKAux6 ⟨z, hz⟩
  have hPL := (hG.place_properties k K _ j hKAux6 ⟨z, hz⟩).2
  have hφt : Transcendental k φ := by
    intro hPhi10
    obtain ⟨c, hc⟩ := hK.2 φ hPhi10
    rw [← hc, AlgHom.commutes, algebraMap_eq_C2 k k, HahnSeries.order_C] at hOrderNeg3
    exact lt_irrefl _ hOrderNeg3
  have hφ' : Field.IsRegularAwayFromCenter J (algebraMap K K' φ) := by
    intro P hP hy
    obtain ⟨y, hyAux2, hy⟩ := hy
    have hQ : ∀ a : k, algebraMap k K a ∈ P.comap (algebraMap K K') := fun a => by
      show algebraMap K K' (algebraMap k K a) ∈ P
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
      exact hP _
    by_cases hex : ∃ y ∈ P.comap (algebraMap K K'), (j y).order < 0
    · exact hφ _ hQ hex
    · push Not at hex
      have hQW : ∀ f, algebraMap K K' f ∈ P ↔ 0 ≤ (j f).order := fun f =>
        ⟨fun h => hex f h, fun h => hPL _ hQ hex f h⟩
      exact absurd ((hW P hQW y).1 hyAux2) (not_le.2 hy)
  have hOrderNegJ : (J (algebraMap K K' φ)).order < 0 := by
    rw [hIndexJ, laurentMap_order]
    exact hOrderNeg3
  have hSetEq6 : {f | Field.IsRegularAwayFromCenter J f} = (integralClosureAdjoin k' (algebraMap K K' φ) : Set K') :=
    Set.ext fun f => poleBounded_iff_mem_closure hG hK' J hφ' hOrderNegJ (hLimit4 φ hφt).1 f
  have hLevelSet : {f | Field.IsRegularAwayFromCenter j f} = (integralClosureAdjoin k φ : Set K) :=
    Set.ext fun f => poleBounded_iff_mem_closure hG hK j hφ hOrderNeg3 hφt f
  have hClosed4 := hChartInv k K k' K' hK halg hgen φ hφt
  refine ⟨J, fun f => hIndexJ f, ?_, hW⟩
  show Algebra.adjoin k' (J '' {f | Field.IsRegularAwayFromCenter J f}) = Algebra.adjoin k'
    ((fun y : k⸨X⸩ => y.map (algebraMap k k')) ''
      (Algebra.adjoin k (j '' {f | Field.IsRegularAwayFromCenter j f})))
  rw [hSetEq6, hLevelSet, hClosed4]
  have e1 : Algebra.adjoin k (j '' (integralClosureAdjoin k φ : Set K)) = (integralClosureAdjoin k φ).map j := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq]
  have e2 : ∀ T : Set K', Algebra.adjoin k' (J '' (Algebra.adjoin k' T : Set K')) =
      Algebra.adjoin k' (J '' T) := fun T => by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq, AlgHom.map_adjoin]
  rw [e1, e2, Subalgebra.coe_map, Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ => hIndexJ x

end base_change_expansion_proof

theorem base_change_expansion_proof : BaseChangeConsequenceOfInput := by
  exact base_change_expansion_proof.base_change_expansion

end ArithmeticCore.SmoothCurveData
