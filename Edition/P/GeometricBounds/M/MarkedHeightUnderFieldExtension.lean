/- Reading edition
Extends marked points and local disk data over number fields, preserving the genus gap
condition and multiplying the marked height bound by the extension degree.
-/

import P.GeometricBounds.D.DifferentialHeightReductionFramework
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.C.CommonNumberFieldExtension
import P.GeometricBounds.S.ScalarExtensionOfLaurentSubalgebras

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
open Genus2 Genus2.BaseChange Approximation3 Approximation3.ScalarExtension2

variable {F : Type} [Field F]

private theorem algebra_map_eq_constant {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

private theorem order_and_leading_coeff_map {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := order_and_leadingCoeff_of_first_nonzero (x := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem genus_gap_algebra_extend (E : Type) [Field E] [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩}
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
      exact ⟨_, map_mem_extend E ha, (order_and_leading_coeff_map (algebraMap F E) a).1.trans hk⟩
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

private theorem exists_alg_hom_extend_of_order_nonpos {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E R : Type} [Field E]
    [CommRing R] [Algebra F E] [Algebra F R] [Algebra E R] [IsScalarTower F E R] (κ : A →ₐ[F] R) :
    ∃ κ' : extend2 A E →ₐ[E] R, ∀ a : A, κ' ⟨a.1.map (algebraMap F E), map_mem_extend E a.2⟩ = κ a := by
  set ψ : TensorProduct F E A →ₐ[E] R :=
    Algebra.TensorProduct.lift (Algebra.ofId E R) κ fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (tensorToLaurent A E) (tensorToLaurent_injective hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (tensorToField_range A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (tensorToField_range A E).symm ⟨a.1.map (algebraMap F E), map_mem_extend E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = tensorToLaurent A E (1 ⊗ₜ a)
    rw [tensorToLaurent_tmul, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (tensorToField_range A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E R) κ (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = κ a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private theorem order_and_leading_coeff_sum_smul_at_max2 {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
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
  obtain ⟨h1, h2⟩ := order_and_leadingCoeff_of_first_nonzero (htop ▸ hNonzero) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, hLow4 k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem exists_pointed_smooth_form_disk_base_change {g n : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {χ : Fin n → A →ₐ[F] F} {χ' : Fin n → extend2 A E →ₐ[E] E}
    (hχ : SamePoints2 χ χ') {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : IsPointedSmoothFormDisk g χ v ι μ) :
    ∃ ι' : extend2 A E →ₐ[E] L⸨X⸩, IsPointedSmoothFormDisk g χ' w ι' (algebraMap E' L μ) := by
  classical
  let ρ := mapRingHom3 (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, algebra_map_eq_constant, algebra_map_eq_constant, laurent_base_change_apply, HahnSeries.map_C,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := exists_extend_lift hA (E := E) κ
  obtain ⟨P, e, he, hSpan⟩ := exists_monicPole_spanning_set E hA
  let φ : A → extend2 A E := fun a => ⟨a.1.map (algebraMap F E), map_mem_extend E a.2⟩
  have hsum : ∀ d : A →₀ E', ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c • ι' a) =
      ρ (d.sum fun a c => c • ι a) := by
    intro d
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c • ι' a) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c • ι' (φ a)) (fun _ => zero_smul _ _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hι' a, laurent_base_change_apply, map_smul7]
    rfl
  have hVal2 : ∀ (d : A →₀ E') (i : Fin n),
      ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c * algebraMap E L (χ' i a)) =
        algebraMap E' L (d.sum fun a c => c * algebraMap F E' (χ i a)) := by
    intro d i
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c * algebraMap E L (χ' i a)) (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c * algebraMap E L (χ' i (φ a))) (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hχ i a (φ a) rfl, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply F E' L]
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
      obtain ⟨-, ho⟩ := ne_zero_and_order_of_isMonicPole (he k (hsupp k hk)).2
      have hlc : (e k).leadingCoeff = 1 := by
        rw [HahnSeries.leadingCoeff_eq, ho]
        exact (he k (hsupp k hk)).2.1
      obtain ⟨hOneLeInv, hIotaEq5⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, laurent_base_change_apply]
      obtain ⟨hm1, hHalfBound⟩ := order_and_leading_coeff_map (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have hLeadAux : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, hHalfBound, hIotaEq5]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, hOneLeInv]; exact ho, hLeadAux⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, hLeadAux]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      have hm := isMonicPole_map E (he k (hsupp k hk)).2
      obtain ⟨h0, ho⟩ := ne_zero_and_order_of_isMonicPole hm
      refine ⟨h0, ho, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, ho]
      exact hm.1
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
    have hoLeOne := order_and_leading_coeff_sum_smul_at_max2 l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) hFactor19 hk₀ hmax
    have hScaledBound3 := order_and_leading_coeff_sum_smul_at_max2 l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (hFactor19 k hk)) hk₀ hmax
    rw [hSumExpand2, hSumAux14]
    refine ⟨hScaledBound3.1.trans hoLeOne.1.symm, ?_⟩
    rw [hScaledBound3.2, hoLeOne.2, hoLeOne.1, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨d, hAtZero3, rfl, ho, hlc, hWitness, hFormula6⟩ := hι.2.2 k hk
    obtain ⟨hm1, hHalfBound⟩ := order_and_leading_coeff_map (algebraMap E' L) (d.sum fun a c => c • ι a)
    refine ⟨(d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ, _, rfl, ?_, ?_, fun m => ?_, fun i => ?_⟩
    · rw [hsum, laurent_base_change_apply, hm1, ho]
    · rw [hsum, laurent_base_change_apply, hHalfBound, hlc, map_one]
    · rw [hsum, laurent_base_change_apply, HahnSeries.map_coeff]
      exact (hvw _).2 (hWitness m)
    · rw [hVal2]
      exact (hvw _).2 (hFormula6 i)

private theorem marked_height_le_extend (slot_optional_label_card_le : FieldProperties) {E : Type} [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {χ' : Fin n → extend2 A E →ₐ[E] E}
    {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0) (hχ : SamePoints2 χ χ') (hle : MarkedHeightLe2 g χ h) :
    MarkedHeightLe2 g χ' (finrank F E * h) := by
  obtain ⟨E', _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := CommonExtension.exists_common_numberField_extension2 F E E'
  obtain ⟨hinf, r, hr, hSumAux14⟩ := slot_optional_label_card_le E' L
  obtain ⟨hFinite, hSqrtLe4⟩ := hSumAux14 ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, hFinite, ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact exists_pointed_smooth_form_disk_base_change hA hχ (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact exists_pointed_smooth_form_disk_base_change hA hχ (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, hSqrtLe4]
    linear_combination hd + h * hrank

theorem marked_height_base_change_from_cells : MarkedHeightBaseChangeFromCells := by
  intro _ slot_optional_label_card_le F E _ _ _ _ _ g n A χ hA
  choose χ' hχ' using fun i => exists_alg_hom_extend_of_order_nonpos hA.1 (E := E) ((Algebra.ofId F E).comp (χ i))
  have hAgreement : SamePoints2 χ χ' := by
    intro i a a' ha
    obtain rfl : a' = ⟨a.1.map (algebraMap F E), map_mem_extend E a.2⟩ := Subtype.ext ha
    exact hχ' i a
  exact ⟨genus_gap_algebra_extend E hA, χ', hAgreement, fun h hle => marked_height_le_extend slot_optional_label_card_le hA.1 hAgreement hle⟩

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
