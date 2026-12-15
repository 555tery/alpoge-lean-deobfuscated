/- Reading edition
Uses valuation approximation to identify maximal residue kernels and construct a radical
ideal whose quotient dimension is the sum of the residue degrees.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace stage_data_of_pole_and_residue

open Module IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def genericFiberProjection (B : Subalgebra F K) (W : ValuationSubring K) (h : ∀ b : B, b.1 ∈ W) : B →+* W where
  toFun b := ⟨b.1, h b⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem residue_surjective_and_kernel_properties (B : Subalgebra F K) (hB : IsAffineDedekindModel B) (W : ValuationSubring K) (htop : W ≠ ⊤)
    (h : ∀ b : B, b.1 ∈ W) (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B) :
    Function.Surjective ((residue W).comp (genericFiberProjection B W h)) ∧
      (RingHom.ker ((residue W).comp (genericFiberProjection B W h))).IsMaximal ∧
      RingHom.ker ((residue W).comp (genericFiberProjection B W h)) ≠ ⊥ ∧
      ∀ b, b ∈ RingHom.ker ((residue W).comp (genericFiberProjection B W h)) ↔ W.valuation b.1 < 1 := by
  have := hB.isDedekind
  set q := (residue W).comp (genericFiberProjection B W h) with hq
  have hmem : ∀ b, b ∈ RingHom.ker q ↔ W.valuation b.1 < 1 := by
    intro b
    rw [RingHom.mem_ker, hq, RingHom.comp_apply, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    rfl
  have hprime : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have hNonzero : RingHom.ker q ≠ ⊥ := by
    intro hbot
    apply htop
    rw [eq_top_iff]
    intro z _
    have := hB.fraction
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hy1 : W.valuation y.1 = 1 := by
      refine le_antisymm ((W.valuation_le_one_iff _).2 (h y)) ?_
      refine not_lt.1 fun hlt => hy0 ?_
      have : y ∈ RingHom.ker q := (hmem y).2 hlt
      rw [hbot] at this
      exact (Submodule.mem_bot _).1 this
    rw [← W.valuation_le_one_iff, map_div₀]
    change W.valuation x.1 / W.valuation y.1 ≤ 1
    rw [hy1, div_one]
    exact (W.valuation_le_one_iff _).2 (h x)
  have hmax : (RingHom.ker q).IsMaximal := hprime.isMaximal hNonzero
  refine ⟨?_, hmax, hNonzero, hmem⟩
  intro r
  obtain ⟨w, rfl⟩ := residue_surjective r
  obtain ⟨s, hsB, hs1, hMulEvalBound⟩ := happ w.1 w.2
  have hs : (⟨s, hsB⟩ : B) ∉ RingHom.ker q := fun hk => by
    have := (hmem _).1 hk
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hs
  refine ⟨y * ⟨s * w.1, hMulEvalBound⟩, ?_⟩
  have hq5 : q i = 0 := hi
  have h1 : q y * q ⟨s, hsB⟩ = 1 := by
    have := congrArg q hyi
    rw [map_add, map_mul, hq5, add_zero, map_one] at this
    exact this
  have h2 : q ⟨s * w.1, hMulEvalBound⟩ = q ⟨s, hsB⟩ * residue W w := by
    rw [hq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    rfl
  rw [map_mul, h2, ← mul_assoc, h1, one_mul]

theorem valuation_le_of_same_kernel (B : Subalgebra F K) (W W' : ValuationSubring K)
    (h' : ∀ b : B, b.1 ∈ W') (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B)
    (hKer : ∀ b : B, W.valuation b.1 < 1 ↔ W'.valuation b.1 < 1) : W ≤ W' := by
  intro f hf
  obtain ⟨s, hsB, hs1, hMulEvalBound⟩ := happ f hf
  have hs' : W'.valuation s = 1 := by
    refine le_antisymm ((W'.valuation_le_one_iff _).2 (h' ⟨s, hsB⟩)) (not_lt.1 fun hlt => ?_)
    have := (hKer ⟨s, hsB⟩).2 hlt
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  rw [← W'.valuation_le_one_iff]
  have := (W'.valuation_le_one_iff _).2 (h' ⟨s * f, hMulEvalBound⟩)
  change W'.valuation (s * f) ≤ 1 at this
  rwa [map_mul, hs', one_mul] at this

theorem valuationIdealIntersection (B : Subalgebra F K) (hB : IsAffineDedekindModel B) {ι : Type} [Fintype ι]
    (W : ι → ValuationSubring K) (hinj : Function.Injective W) (htop : ∀ i, W i ≠ ⊤)
    (h : ∀ i (b : B), b.1 ∈ W i)
    (happ : ∀ i, ∀ f ∈ W i, ∃ s ∈ B, (W i).valuation s = 1 ∧ s * f ∈ B) :
    ∃ (I : Ideal B) (p : ι → Ideal B) (_ : ∀ i, (p i).IsMaximal),
      (∀ b, b ∈ I ↔ ∀ i, (W i).valuation b.1 < 1) ∧ I ≠ ⊥ ∧ I.IsRadical ∧
      finrank F (B ⧸ I) = ∑ i, finrank F (B ⧸ p i) ∧
      ∀ i, ∃ ρ : W i →+* B ⧸ p i, Function.Surjective ρ ∧
        ∀ (b : B) (w : W i), w.1 = b.1 → ρ w = Ideal.Quotient.mk (p i) b := by
  have := hB.isDedekind
  have := hB.finiteType
  let q : ∀ i, B →+* ResidueField (W i) := fun i => (residue (W i)).comp (genericFiberProjection B (W i) (h i))
  have hq := fun i => residue_surjective_and_kernel_properties B hB (W i) (htop i) (h i) (happ i)
  let p : ι → Ideal B := fun i => RingHom.ker (q i)
  have hmax : ∀ i, (p i).IsMaximal := fun i => (hq i).2.1
  have hNonzero : ∀ i, p i ≠ ⊥ := fun i => (hq i).2.2.1
  have hmem : ∀ i b, b ∈ p i ↔ (W i).valuation b.1 < 1 := fun i => (hq i).2.2.2
  have hcop : Pairwise (Function.onFun IsCoprime p) := by
    intro i i' hii
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    refine (hmax i).coprime_of_ne (hmax i') fun hp => hii (hinj (le_antisymm ?_ ?_))
    · exact valuation_le_of_same_kernel B _ _ (h i') (happ i) fun b => by rw [← hmem, ← hmem, hp]
    · exact valuation_le_of_same_kernel B _ _ (h i) (happ i') fun b => by rw [← hmem, ← hmem, hp]
  refine ⟨⨅ i, p i, p, hmax, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simp only [Ideal.mem_iInf, hmem]
  · choose a ha ha0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hNonzero i)
    intro hbot
    have hc : ∏ i, a i ∈ ⨅ i, p i := by
      rw [Ideal.mem_iInf]
      intro i
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
      rw [hd]
      exact Ideal.mul_mem_right _ _ (ha i)
    rw [hbot, Ideal.mem_bot] at hc
    exact Finset.prod_ne_zero_iff.2 (fun i _ => ha0 i) hc
  · exact Ideal.isRadical_iInf _ fun i => (hmax i).isPrime.isRadical
  · have e : (B ⧸ ⨅ i, p i) ≃ₐ[F] ∀ i, B ⧸ p i :=
      AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient p hcop) fun r => by
        rw [← Ideal.Quotient.mk_algebraMap]
        funext i
        exact (Ideal.quotientInfToPiQuotient_mk' p _ i).trans
          (Ideal.Quotient.mk_algebraMap F (p i) r)
    have : ∀ i, Module.Finite F (B ⧸ p i) := fun i => by
      have := hmax i
      let := Ideal.Quotient.field (p i)
      have : Algebra.FiniteType F (B ⧸ p i) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F (p i))
          (Ideal.Quotient.mkₐ_surjective F (p i))
      exact finite_of_finite_type_of_isJacobsonRing F (B ⧸ p i)
    have : ∀ i, Module.Free F (B ⧸ p i) := fun i => Module.Free.of_divisionRing F _
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  · intro i
    let e := RingHom.quotientKerEquivOfSurjective (hq i).1
    refine ⟨e.symm.toRingHom.comp (residue (W i)), e.symm.surjective.comp residue_surjective, ?_⟩
    intro b w hw
    have hw' : residue (W i) w = q i b := by
      show residue (W i) w = residue (W i) (genericFiberProjection B (W i) (h i) b)
      congr 1
      exact Subtype.ext hw
    show e.symm (residue (W i) w) = _
    rw [hw']
    exact RingHom.quotientKerEquivOfSurjective_symm_apply (hq i).1 b

end stage_data_of_pole_and_residue

theorem stage_data_of_pole_and_residue : StageDataOfPoleAndResidue := by
  intro b hSumHeight hV F _ _ P j hj
  obtain ⟨hF3, -, hG, -⟩ := b.words' F P.C
  have hExt2 : IsOneVariableFunctionField F P.C.field := hF3.1
  obtain ⟨φ, hPhiSupport, hPhiBound7⟩ := b.closureBound F P.C.field P.C.genus2 j hG hj.1
  obtain ⟨hPhiGen, -, hMemCriterion2⟩ := hSumHeight F P.C.field P.C.genus2 j hG hj.1 φ (-(j φ).order).toNat hPhiSupport
    (by omega) (by omega)
  have hB : IsAffineDedekindModel (integralClosureAdjoin F φ) := (b.hGeneratorData2 F P.C.field hExt2 φ hPhiGen).1.1
  have hOff2 : Algebra.Smooth F (integralClosureAdjoin F φ) := (b.hHeightAux18 F P.C.field hExt2 _ hB).1
  obtain ⟨hreg, hDistEq⟩ := b.place_properties F P.C.field P.C.genus2 j hG hj.1
  have hMapEq12 : (integralClosureAdjoin F φ).map j = regularOff2 j := by
    ext y
    rw [Subalgebra.mem_map, hreg]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (hMemCriterion2 f).1 hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (hMemCriterion2 f).2 hf, rfl⟩
  have hjInjective : Function.Injective j := j.toRingHom.injective
  let eB : integralClosureAdjoin F φ ≃ₐ[F] regularOff2 j :=
    ((integralClosureAdjoin F φ).equivMapOfInjective j hjInjective).trans (Subalgebra.equivOfEq _ _ hMapEq12)
  have heB : ∀ c, ((eB c : regularOff2 j) : _) = j c.1 := fun c => rfl
  obtain ⟨⟨hValEq, hGapLe⟩, -⟩ := b.order_nonpos_and_gap_encard_eq F P.C.field P.C.genus2 j hG hj.1
  refine ⟨⟨Algebra.Smooth.of_equiv eB, hValEq, hGapLe⟩, ?_⟩
  obtain ⟨-, eL, hExpAux3⟩ := b.hKernelInput F P.C
  let W : P.Δ → ValuationSubring P.C.field := fun y => (eL y.1).1
  have hW : ∀ y : P.Δ, (W y).toSubring = localRing2 y.1 := fun y => (hExpAux3 y.1).1
  have hWInjective : Function.Injective W := fun y y' hYY =>
    Subtype.ext (eL.injective (Subtype.ext hYY))
  have hWNeTop : ∀ y : P.Δ, W y ≠ ⊤ := fun y =>
    ((hV F P.C y.1 (W y) (hW y)).2.1).1 (P.closed y.1 y.2)
  have hsub : ∀ (y : P.Δ) (c : integralClosureAdjoin F φ), c.1 ∈ W y := by
    intro y c
    refine (hMemCriterion2 c.1).1 c.2 (W y) (eL y.1).2 ?_
    by_contra hNonzero
    simp only [not_exists, not_and, not_lt] at hNonzero
    have hx : W y = (eL P.x.centre2).1 := by
      apply ValuationSubring.toSubring_injective
      rw [(hExpAux3 P.x.centre2).1]
      ext z
      change z ∈ W y ↔ z ∈ localRing2 P.x.centre2
      rw [← hj.2 z]
      exact ⟨hNonzero z, hDistEq (W y) (eL y.1).2 hNonzero z⟩
    have hyx : y.1 = P.x.centre2 := eL.injective (Subtype.ext hx)
    exact P.off (hyx ▸ y.2)
  have happ : ∀ (y : P.Δ), ∀ f ∈ W y,
      ∃ s ∈ integralClosureAdjoin F φ, (W y).valuation s = 1 ∧ s * f ∈ integralClosureAdjoin F φ := by
    intro y
    have hO := b.hNormalize4 P.C.field (integralClosureAdjoin F φ).toSubring hB.isDedekind hB.fraction
    exact (hO.2.2 (W y) fun f hf => hsub y ⟨f, hf⟩).1
  obtain ⟨I₀, p, hp4, hI₀, hNonzero, hMemRadical, hfin, hρ⟩ :=
    stage_data_of_pole_and_residue.valuationIdealIntersection (integralClosureAdjoin F φ) hB W hWInjective hWNeTop hsub happ
  let I : Ideal (regularOff2 j) := Ideal.comap (eB.symm : regularOff2 j →+* integralClosureAdjoin F φ) I₀
  have hIMem : ∀ a, a ∈ I ↔ eB.symm a ∈ I₀ := fun a => Ideal.mem_comap
  have hIEq : I = Ideal.map (eB : integralClosureAdjoin F φ →+* regularOff2 j) I₀ := by
    refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => ?_)
    · have := Ideal.mem_map_of_mem (eB : integralClosureAdjoin F φ →+* regularOff2 j) ((hIMem a).1 ha)
      simpa using this
    · rw [Ideal.mem_comap, hIMem]
      simpa using hc
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro f a hfa2
    have hpre : (eB.symm a).1 = f := hjInjective (by rw [← heB, AlgEquiv.apply_symm_apply, hfa2])
    rw [hIMem, hI₀, hpre]
    constructor
    · intro H y hy
      exact ((hV F P.C y _ (hW ⟨y, hy⟩)).1 f).2 (H ⟨y, hy⟩)
    · intro H y
      exact ((hV F P.C y.1 _ (hW y)).1 f).1 (H y.1 y.2)
  · intro hbot
    apply hNonzero
    rw [eq_bot_iff]
    intro c hc
    have hIAux : eB c ∈ I := by
      rw [hIMem, AlgEquiv.symm_apply_apply]
      exact hc
    rw [hbot, Ideal.mem_bot] at hIAux
    rw [Ideal.mem_bot]
    exact eB.injective (hIAux.trans (map_zero eB).symm)
  · exact hMemRadical.comap _
  · rw [LinearEquiv.finrank_eq (Ideal.quotientEquivAlg I₀ I eB hIEq).symm.toLinearEquiv, hfin,
      Pair.degree3, ← Finset.sum_coe_sort P.Δ]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨ρ, hRhoAux5, hPowerEstimate8⟩ := hρ y
    have := hp4 y
    let := Ideal.Quotient.field (p y)
    refine ((hV F P.C y.1 (W y) (hW y)).2.2 (integralClosureAdjoin F φ ⧸ p y) ρ hRhoAux5 fun a w hw => ?_).symm
    rw [hPowerEstimate8 (algebraMap F (integralClosureAdjoin F φ) a) w hw, Ideal.Quotient.mk_algebraMap]

end ArithmeticCore.SmoothCurveData
