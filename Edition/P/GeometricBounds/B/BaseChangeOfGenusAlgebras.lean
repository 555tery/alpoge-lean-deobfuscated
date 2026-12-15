/- Reading edition
Shows that the gap genus condition survives scalar extension and that the source height
bound scales by the field degree, by extending disk embeddings and comparing orders and
leading coefficients.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.C.CommonNumberFieldExtension
import P.GeometricBounds.S.ScalarExtensionOfLaurentSubalgebras

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Approximation3
open Genus2 Genus2.BaseChange ScalarExtension2

variable {F : Type} [Field F]

private theorem algebra_map_eq_constant_algebra_map {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

private theorem order_and_leading_coeff_of_first_nonzero2 {K : Type} [Field K] {f : K⸨X⸩} {n : ℤ} (hn : f.coeff n ≠ 0)
    (hlt : ∀ m < n, f.coeff m = 0) : f.order = n ∧ f.leadingCoeff = f.coeff n := by
  have hf : f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have ho : f.order = n :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ((HahnSeries.le_order_iff_forall hf).2 hlt)
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho]⟩

private theorem order_and_leading_coeff_map2 {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := order_and_leading_coeff_of_first_nonzero2 (f := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem is_genus_gap_algebra_extend (E : Type) [Field E] [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hA : IsGenusGapAlgebra g A) : IsGenusGapAlgebra g (extend2 A E) := by
  have key : ∀ k : ℕ, (∃ f ∈ extend2 A E, f.order = -(k : ℤ)) ↔ ∃ f ∈ A, f.order = -(k : ℤ) := by
    intro k
    constructor
    · rintro ⟨f, hf, hk⟩
      by_cases h0 : f = 0
      · refine ⟨0, A.zero_mem, ?_⟩
        rw [h0, HahnSeries.order_zero] at hk
        rw [HahnSeries.order_zero]
        exact hk
      · obtain ⟨a, ha, -, hao⟩ := exists_mem_order_eq_of_mem_extend2 E hA.1 hf h0
        exact ⟨a, ha, hao.trans hk⟩
    · rintro ⟨a, ha, hk⟩
      exact ⟨_, map_mem_extend E ha, (order_and_leading_coeff_map2 (algebraMap F E) a).1.trans hk⟩
  refine ⟨fun f hf => ?_, ?_⟩
  · by_cases h0 : f = 0
    · simp [h0]
    · obtain ⟨a, ha, -, hao⟩ := exists_mem_order_eq_of_mem_extend2 E hA.1 hf h0
      exact hao ▸ hA.1 a ha
  · have hLevelSet : {k : ℕ | ∀ f ∈ extend2 A E, f.order ≠ -(k : ℤ)} = {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)} := by
      ext k
      have := key k
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.2 ⟨f, hf, hk⟩
        exact h f' hf' hk'
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.1 ⟨f, hf, hk⟩
        exact h f' hf' hk'
    rw [hLevelSet]
    exact hA.2

private theorem order_and_leading_coeff_sum_of_max {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
    (hb : ∀ k ∈ s, b k ≠ 0 ∧ (b k).order = -(k : ℤ)) (hc : ∀ k ∈ s, c k ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ s)
    (hmax : ∀ k ∈ s, k ≤ k₀) :
    (∑ k ∈ s, c k • b k).order = -(k₀ : ℤ) ∧
      (∑ k ∈ s, c k • b k).leadingCoeff = c k₀ * (b k₀).leadingCoeff := by
  have hLow4 : ∀ k ∈ s, ∀ m : ℤ, m < -(k : ℤ) → (b k).coeff m = 0 := fun k hk m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hm)
  have htop : (∑ k ∈ s, c k • b k).coeff (-(k₀ : ℤ)) = c k₀ * (b k₀).leadingCoeff := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k₀]
    · rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk hNonzero
      have hlt : k < k₀ := lt_of_le_of_ne (hmax k hk) hNonzero
      rw [HahnSeries.coeff_smul, hLow4 k hk _ (by omega), smul_zero]
    · intro h
      exact absurd hk₀ h
  have hNonzero : c k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (hc k₀ hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := order_and_leading_coeff_of_first_nonzero2 (htop ▸ hNonzero) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, hLow4 k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem ne_zero_order_leading_coeff_of_monic_pole {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (hy : IsMonicPole k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  obtain ⟨h1, h2⟩ := order_and_leading_coeff_of_first_nonzero2 (hy.1 ▸ one_ne_zero) hy.2
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero (hy.1 ▸ one_ne_zero), h1, h2.trans hy.1⟩

private theorem exists_extended_disk_embedding {g : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : IsSmoothFormDisk g v ι μ) :
    ∃ ι' : extend2 A E →ₐ[E] L⸨X⸩, IsSmoothFormDisk g w ι' (algebraMap E' L μ) := by
  classical
  let ρ := mapRingHom3 (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, algebra_map_eq_constant_algebra_map, algebra_map_eq_constant_algebra_map, laurent_base_change_apply, HahnSeries.map_C, ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := exists_extend_lift hA (E := E) κ
  obtain ⟨P, e, he, hSpan⟩ := exists_monicPole_spanning_set E hA
  refine ⟨ι', (map_ne_zero _).2 hι.1, fun f => ?_, fun k hk => ?_⟩
  · by_cases hfNeZero2 : f = 0
    · subst hfNeZero2
      simp
    obtain ⟨l, hLogP2, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (hSpan f.1 f.2)
    have hsupp : ∀ k ∈ l.support, k ∈ P := fun k hk => hLogP2 hk
    have hLowerBound : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      apply hfNeZero2
      ext1
      rw [← hl]
      simp
    set k₀ := l.support.max' hLowerBound
    have hk₀ : k₀ ∈ l.support := l.support.max'_mem hLowerBound
    have hmax : ∀ k ∈ l.support, k ≤ k₀ := fun k hk => l.support.le_max' k hk
    let b' : ℕ → L⸨X⸩ := fun k => if h : e k ∈ A then κ ⟨e k, h⟩ else 0
    have hb' : ∀ k ∈ l.support, b' k ≠ 0 ∧ (b' k).order = -(k : ℤ) ∧
        (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
      intro k hk
      have hA' := (he k (hsupp k hk)).1
      obtain ⟨-, ho, hlc⟩ := ne_zero_order_leading_coeff_of_monic_pole (he k (hsupp k hk)).2
      obtain ⟨hOneLeInv, hIotaEq5⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, laurent_base_change_apply]
      obtain ⟨hm1, hHalfBound⟩ := order_and_leading_coeff_map2 (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have hLeadAux : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, hHalfBound, hIotaEq5]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, hOneLeInv]; exact ho, hLeadAux⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, hLeadAux]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      obtain ⟨h0, ho, hlc⟩ := ne_zero_order_leading_coeff_of_monic_pole (he k (hsupp k hk)).2
      obtain ⟨hm1, hHalfBound⟩ := order_and_leading_coeff_map2 (algebraMap F E) (e k)
      refine ⟨?_, hm1.trans ho, by rw [hHalfBound, hlc, map_one]⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, hHalfBound, hlc, map_one]
      exact one_ne_zero
    have hSumAux14 : f.1 = ∑ k ∈ l.support, l k • (e k).map (algebraMap F E) := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    have hmem : ∀ k ∈ l.support, (e k).map (algebraMap F E) ∈ extend2 A E := fun k hk =>
      map_mem_extend E (he k (hsupp k hk)).1
    have hf : f = ∑ k ∈ l.support.attach,
        algebraMap E (extend2 A E) (l k.1) * ⟨(e k.1).map (algebraMap F E), hmem k.1 k.2⟩ := by
      ext1
      rw [hSumAux14, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach l.support fun k => l k • (e k).map (algebraMap F E)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, algebraMap_mul_eq_smul3, Algebra.algebraMap_self,
        RingHom.id_apply]
    have hSumExpand2 : ι' f = ∑ k ∈ l.support, algebraMap E L (l k) • b' k := by
      rw [hf, map_sum, ← Finset.sum_attach l.support fun k => algebraMap E L (l k) • b' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA' := (he k.1 (hsupp k.1 k.2)).1
      rw [map_mul, AlgHom.commutes, algebraMap_mul_eq_smul3, show b' k.1 = κ ⟨e k.1, hA'⟩ by simp [b', hA'],
        ← hι' ⟨e k.1, hA'⟩]
    have hFactor19 : ∀ k ∈ l.support, l k ≠ 0 := fun k hk => Finsupp.mem_support_iff.1 hk
    obtain ⟨hoLeOne, hOneLeLeadingCoeff⟩ := order_and_leading_coeff_sum_of_max l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) hFactor19 hk₀ hmax
    obtain ⟨hScaledBound3, hlSmooth⟩ := order_and_leading_coeff_sum_of_max l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (hFactor19 k hk)) hk₀ hmax
    rw [hSumExpand2, hSumAux14]
    refine ⟨hScaledBound3.trans hoLeOne.symm, ?_⟩
    rw [hlSmooth, hOneLeLeadingCoeff, hoLeOne, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨hAtZero3, hfNeZero2, ho, hlc, hWitness⟩ := hι.2.2 k hk
    obtain ⟨hm1, hHalfBound⟩ := order_and_leading_coeff_map2 (algebraMap E' L) hAtZero3
    refine ⟨hAtZero3.map (algebraMap E' L), Submodule.span_mono ?_ (map_mem_span_image (algebraMap E' L) hfNeZero2),
      hm1.trans ho, by rw [hHalfBound, hlc, map_one], fun n => ?_⟩
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨⟨a.1.map (algebraMap F E), map_mem_extend E a.2⟩, hι' a⟩
    · rw [HahnSeries.map_coeff]
      exact (hvw _).2 (hWitness n)

private theorem source_height_le_base_change (slot_optional_label_card_le : FieldProperties) {E : Type} [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩} {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0) (hle : ArithmeticHeightBound g A h) :
    ArithmeticHeightBound g (extend2 A E) (finrank F E * h) := by
  obtain ⟨E', _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := CommonExtension.exists_common_numberField_extension2 F E E'
  obtain ⟨hinf, r, hr, hSumAux14⟩ := slot_optional_label_card_le E' L
  obtain ⟨hFinite, hSqrtLe4⟩ := hSumAux14 ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, hFinite, ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact exists_extended_disk_embedding hA (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact exists_extended_disk_embedding hA (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, hSqrtLe4]
    linear_combination hd + h * hrank

theorem base_change_from_cells : BaseChangeFromCells := by
  intro _ slot_optional_label_card_le F E _ _ _ _ _ g A h hA
  exact ⟨is_genus_gap_algebra_extend E hA, source_height_le_base_change slot_optional_label_card_le hA.1⟩

end ArithmeticCore.MilnorWood2.Approximation3
