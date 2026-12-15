/- Reading edition
Shows integral closures over a generator lie in valuation rings containing it, finds prime
centers of valuations on subalgebras, and combines these into the local reduction of
integral charts.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace local_reduction_integral_charts

open Polynomial

theorem mem_of_mem_closure {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ W) {φ : K} (hφ : φ ∈ W) {f : K} (hf : f ∈ integralClosureAdjoin R φ) :
    f ∈ W := by
  have hS' : ∀ s ∈ Algebra.adjoin R {φ}, s ∈ W := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hφ
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
  have hS : ∀ s : Algebra.adjoin R {φ}, (s : K) ∈ W := fun s => hS' s.1 s.2
  have hint : IsIntegral (Algebra.adjoin R {φ}) f := hf
  obtain ⟨p, hp, hRealization⟩ := hint
  let g : Algebra.adjoin R {φ} →+* W :=
    { toFun := fun s => ⟨s, hS s⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hW : IsIntegral W f := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [eval₂_map]
    exact hRealization
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
  rw [← hy]
  exact y.2

theorem self_mem_closure6 {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) : t ∈ integralClosureAdjoin R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  have : t = algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem valuation_lt_one_iff_zero_or_inv {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0) :
    W.valuation f < 1 ↔ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  rw [one_lt_inv₀ h0]

theorem valuation_eq_one_of_unit2 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0)
    (h1 : f ∈ W) (h2 : f⁻¹ ∈ W) : W.valuation f = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff f).mpr h1) ?_
  have h := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at h
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  exact (inv_le_one₀ h0).mp h

theorem exists_prime_center {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (W : ValuationSubring K) (h : ∀ f ∈ A, f ∈ W) :
    ∃ p : PrimeSpectrum A, ∀ f : A, f ∈ p.asIdeal ↔ W.valuation f.1 < 1 := by
  let g : A →+* W :=
    { toFun := fun f => ⟨f.1, h f.1 f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨Ideal.comap g (IsLocalRing.maximalIdeal W), inferInstance⟩, fun f => ?_⟩
  exact W.valuation_lt_one_iff (g f)

theorem order_inv3 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] LaurentSeries k)
    {f : K} (hf : f ≠ 0) : (j f⁻¹).order = -(j f).order := by
  have h1 : j f ≠ 0 := (map_ne_zero j).mpr hf
  have h2 : j f⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hf)
  have h := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
  omega

end local_reduction_integral_charts

open local_reduction_integral_charts in
theorem local_reduction_integral_charts : LocalReductionOfIntegralCharts := by
  intro hB hSumHeight hKS hFBound hV hGM hG3 hGE F _ _ P w O j hO hj hW
  obtain ⟨V, φ, hfoc, J, hIndexJ, hfin, hunr⟩ := hW
  obtain ⟨hCancels, hoff, hValEq⟩ := hfoc
  have hData13 := hB.words' F P.C
  have hgen : HasRiemannRochGenus F P.C.field P.C.genus2 := hData13.2.2.1
  have ht : ∃ t, (j t).order = 1 := hj.1
  have hPhiNonneg : (φ : P.C.field) ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at hValEq; exact lt_irrefl _ hValEq
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j φ).order = -(n : ℤ) := ⟨(-(j φ).order).toNat, by omega⟩
  obtain ⟨hStepError, -, hStepSpec4⟩ := hSumHeight F P.C.field P.C.genus2 j hgen ht φ n hoff hn (by omega)
  obtain ⟨G⟩ := hB.hGlobalMatrixApproximationBound (↥O) P.C.field φ hPhiNonneg
  have hEqOn := hKS F P.C.field P.C.genus2 w O j hO hgen ht V φ hCancels
  obtain ⟨hpr, hOff2⟩ := hB.hGlobalInput4 (↥O) P.C.field φ G hPhiNonneg
  have hAdmissible29 := hpr fun ψ h => (hEqOn ψ h).2
  have hHomogeneousAux := hOff2 fun ψ h => (hEqOn ψ h).1
  obtain ⟨i, hpb, hgi⟩ := hGM F P.C O φ G hStepError
  obtain ⟨hWordBound, -, hScale9, s, hs⟩ :=
    hFBound F P.C.field P.C.genus2 w O j hO hgen ht V φ ⟨hCancels, hoff, hValEq⟩
  obtain ⟨hOBound, e, he⟩ := hB.hKernelInput F P.C
  have hWEq8 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing2 y →
      W = (e y).1 := fun y W h => ValuationSubring.toSubring_injective (h.trans (he y).1.symm)
  have hFourK : ∀ (a : O) (f : P.C.field), (a • f : P.C.field) = algebraMap F P.C.field a * f :=
    fun a f => rfl
  have hvc : ∀ (y : P.C.X) (a : F), a ≠ 0 → (e y).1.valuation (algebraMap F P.C.field a) = 1 :=
    fun y a ha => valuation_eq_one_of_unit2 _ ((map_ne_zero _).mpr ha) ((e y).2 a)
      (by rw [← map_inv₀]; exact (e y).2 _)
  have het : Algebra.Etale O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) := by
    have hTorsion : Submodule.torsion O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) = ⊥ := by
      rw [eq_bot_iff]
      rintro m ⟨⟨a, ha⟩, hm⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hIndexJ]
      have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
      have hab : a • b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hm
      rw [hIndexJ] at hab
      intro Q hQ
      have h := hab Q hQ
      obtain ⟨y, -, hy⟩ := hQ
      rw [hWEq8 y Q hy] at h ⊢
      have h2 : ((a • b : integralClosureAdjoin O (φ : P.C.field)) : P.C.field) = algebraMap F P.C.field a * b :=
        rfl
      rw [h2, map_mul, hvc y a (by simpa using ha0), one_mul] at h
      exact h
    have : Module.Flat O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) :=
      Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr hTorsion
    have : Module.Free O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) := Module.free_of_flat_of_isLocalRing
    have : Module.FinitePresentation O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) :=
      Module.finitePresentation_of_projective _ _
    exact Algebra.Etale.of_formallyUnramified_of_flat
  have hs0 : ∀ b : integralClosureAdjoin O (φ : P.C.field)⁻¹, b.1 = (φ : P.C.field)⁻¹ → s b = 0 := by
    intro b hb
    have h0 : (j (φ : P.C.field)⁻¹).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [order_inv3 j hPhiNonneg]
      omega
    apply Subtype.ext
    rw [(hs b).2, hb, h0]
    rfl
  obtain ⟨Z, z, hz, hzt, hDataZ⟩ := hGE O P.C.field φ G J s hPhiNonneg hfin het hs0
  refine ⟨G.X, Z, G.t, i, z, hHomogeneousAux, hAdmissible29, hpb, hz, hzt, ?_⟩
  set K := P.C.field with hKDef
  have hx : ∀ f, f ∈ (e P.x.centre2).1 ↔ 0 ≤ (j f).order := fun f =>
    ((hj.2 f).trans (by rw [← (he P.x.centre2).1]; exact Iff.rfl)).symm
  have hSphere : ∀ (y : P.C.X) (r : O), algebraMap O K r ∈ (e y).1 := fun y r => (e y).2 (r : F)
  have hGrowthAux3 := hB.place_properties F K P.C.genus2 j hgen ht
  have hRewrite5 : ∀ y : P.C.X, (∀ f ∈ (e y).1, 0 ≤ (j f).order) → y = P.x.centre2 := by
    intro y hy
    apply e.injective
    apply Subtype.ext
    apply le_antisymm
    · intro f hf; exact (hx f).mpr (hy f hf)
    · intro f hf; exact hGrowthAux3.2 (e y).1 (e y).2 hy f ((hx f).mp hf)
  have hPhiRegular : ∀ y : P.C.X, y ≠ P.x.centre2 → (φ : K) ∈ (e y).1 := by
    intro y hy
    apply hoff (e y).1 (e y).2
    by_contra hc
    exact hy (hRewrite5 y fun f hf => not_lt.mp fun h => hc ⟨f, hf, h⟩)
  ext y
  simp only [Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
  rw [hDataZ]
  have hgp := hG3 F P.C O φ G i hpb.w hgi y (e y).1 (he y).1
  constructor
  · rintro (⟨p, hJPrime, hyp⟩ | ⟨p, homogeneous_eq_span_variable_pow, hyp⟩)
    · right
      obtain ⟨hPhiMem10, hpW⟩ := (hgp.1 p).mp hyp
      have hq : ∀ y' ∈ P.Δ, ∃ q : Ideal (integralClosureAdjoin O (φ : K)),
          ∀ f, f ∈ q ↔ (e y').1.valuation f.1 < 1 := by
        intro y' hy'
        obtain ⟨q, hq⟩ := exists_prime_center _ _
          (fun f hf => mem_of_mem_closure _ (hSphere y') (hPhiRegular y' (fun h => P.off (h ▸ hy'))) hf)
        exact ⟨q.asIdeal, hq⟩
      choose! q hq using hq
      have hinf : P.Δ.inf q ≤ p.asIdeal := by
        refine le_trans ?_ hJPrime
        intro f hf
        rw [Submodule.mem_finsetInf] at hf
        rw [hIndexJ]
        rintro Q ⟨y', hy', hQ⟩
        rw [hWEq8 y' Q hQ]
        exact (hq y' hy' f).mp (hf y' hy')
      obtain ⟨y', hy', hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).mp hinf
      have hne' : y' ≠ P.x.centre2 := fun h => P.off (h ▸ hy')
      have hφ' := hPhiRegular y' hne'
      have hfd := (hB.hExtension12 F K hOBound).1 φ hStepError
      obtain ⟨-, hDedekind, hden, -, -⟩ := hB.closure F K φ hStepError hfd
      have hClosureDedekind : IsDedekindDomain (integralClosureAdjoin F (φ : K)).toSubring := hDedekind
      have hFractionRing : IsFractionRing (integralClosureAdjoin F (φ : K)).toSubring K := by
        refine IsFractionRing.of_field _ K fun z => ?_
        obtain ⟨c, hc, hc0, hcz⟩ := hden z
        have hMemA : c ∈ integralClosureAdjoin F (φ : K) := by
          show IsIntegral (Algebra.adjoin F {(φ : K)}) c
          have : c = algebraMap (Algebra.adjoin F {(φ : K)}) K ⟨c, hc⟩ := rfl
          rw [this]
          exact isIntegral_algebraMap
        refine ⟨⟨c * z, hcz⟩, ⟨c, hMemA⟩, ?_⟩
        show z = c * z / c
        exact (mul_div_cancel_left₀ z hc0).symm
      have hOverAux := (hB.hNormalize4 K (integralClosureAdjoin F (φ : K)).toSubring hClosureDedekind hFractionRing).2.2
      have hAAux4 : ((integralClosureAdjoin F (φ : K)).toSubring : Set K) ⊆ (e y).1 :=
        fun f hf => mem_of_mem_closure _ (e y).2 hPhiMem10 hf
      have hClosureSubset4 : ((integralClosureAdjoin F (φ : K)).toSubring : Set K) ⊆ (e y').1 :=
        fun f hf => mem_of_mem_closure _ (e y').2 hφ' hf
      have hle : (e y).1 ≤ (e y').1 := by
        intro f hf
        obtain ⟨t, htA, htLower, htf⟩ := (hOverAux (e y).1 hAAux4).1 f hf
        obtain ⟨a, ha0, hat⟩ := hScale9 t htA
        have hANeZero : (a : F) ≠ 0 := by simpa using ha0
        have hnot : ¬ (e y').1.valuation (a • t) < 1 := by
          intro hlt
          have h3 := (hpW _).mp (hqp ((hq y' hy' ⟨_, hat⟩).mpr hlt))
          change (e y).1.valuation (a • t) < 1 at h3
          rw [hFourK, map_mul, hvc y _ hANeZero, one_mul, htLower] at h3
          exact lt_irrefl _ h3
        rw [hFourK, map_mul, hvc y' _ hANeZero, one_mul] at hnot
        have hPos12 : t ≠ 0 := by rintro rfl; simp at htLower
        have htMem8 : t ∈ (e y').1 := hClosureSubset4 htA
        have hTLeOne : (e y').1.valuation t = 1 :=
          le_antisymm (((e y').1.valuation_le_one_iff _).mpr htMem8) (not_lt.mp hnot)
        have hf' : f = t⁻¹ * (t * f) := by field_simp
        show f ∈ (e y').1
        rw [← ValuationSubring.valuation_le_one_iff, hf', map_mul, map_inv₀, hTLeOne, inv_one,
          one_mul, ValuationSubring.valuation_le_one_iff]
        exact hClosureSubset4 htf
      have hValuationNeTop : (e y').1 ≠ ⊤ := ((hV F P.C y' (e y').1 (he y').1).2.1).mp (P.closed y' hy')
      have hExistsNe : (e y).1 ≠ ⊤ := fun h => hValuationNeTop (top_le_iff.mp (h ▸ hle))
      have hSelection := ((hOverAux (e y).1 hAAux4).2 hExistsNe).2
      have hEqAux2 : (e y).1 = (e y').1 := by
        by_contra hneq
        exact hValuationNeTop (hSelection.2 _ (lt_of_le_of_ne hle hneq))
      rw [e.injective (Subtype.ext hEqAux2)]
      exact hy'
    · left
      obtain ⟨hPhiMem10, hpW⟩ := (hgp.2 p).mp hyp
      by_contra hNonzero
      have hb : (φ : K)⁻¹ ∈ integralClosureAdjoin O (φ : K)⁻¹ := self_mem_closure6 _
      have h1 := (hpW ⟨_, hb⟩).mp (homogeneous_eq_span_variable_pow (hs0 ⟨_, hb⟩ rfl))
      rw [valuation_lt_one_iff_zero_or_inv _ (inv_ne_zero hPhiNonneg), inv_inv] at h1
      exact h1 (hPhiRegular y hNonzero)
  · rintro (rfl | hy)
    · right
      have hinv : (φ : K)⁻¹ ∈ (e P.x.centre2).1 := by
        rw [hx, order_inv3 j hPhiNonneg]; omega
      obtain ⟨p, hp⟩ := exists_prime_center _ _ (fun f hf => mem_of_mem_closure _ (hSphere _) hinv hf)
      refine ⟨p, ?_, (hgp.2 p).mpr ⟨hinv, hp⟩⟩
      intro b hb
      rw [hp]
      rw [RingHom.mem_ker] at hb
      have h0 := (hs b).2
      rw [hb] at h0
      by_cases hNonneg6 : (b : K) = 0
      · rw [hNonneg6, map_zero]; exact zero_lt_one
      rw [valuation_lt_one_iff_zero_or_inv _ hNonneg6, hx, order_inv3 j hNonneg6, not_le, neg_lt_zero]
      rcases (hs b).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hJ6 : j b ≠ 0 := (map_ne_zero j).mpr hNonneg6
        apply hJ6
        rw [← HahnSeries.coeff_order_eq_zero, ← h, ← h0]
        rfl
    · left
      have hNonzero : y ≠ P.x.centre2 := fun h => P.off (h ▸ hy)
      have hPhiMem10 := hPhiRegular y hNonzero
      obtain ⟨p, hp⟩ := exists_prime_center _ _ (fun f hf => mem_of_mem_closure _ (hSphere y) hPhiMem10 hf)
      refine ⟨p, ?_, (hgp.1 p).mpr ⟨hPhiMem10, hp⟩⟩
      intro f hf
      rw [hp]
      exact (hIndexJ f).mp hf _ ⟨y, hy, (he y).1⟩


end ArithmeticCore.SmoothCurveData
