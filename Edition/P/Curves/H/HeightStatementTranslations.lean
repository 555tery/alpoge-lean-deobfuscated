/- Reading edition
Translates between polar form bounds, good reduction outside finite sets and point
preimages under base change. These show canonical height statements equivalent to explicit
height and pole height formulations.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



section
open MilnorWood2 CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open scoped LaurentSeries

theorem isPolarForm_zero_iff_pluriform
    {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (η : F⸨X⸩) : IsPolarForm2 m χ η ↔ IsPluriform2 m A η := by
  unfold IsPolarForm2 IsPluriform2
  refine and_congr Iff.rfl ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨0, fun c _ => ?_⟩⟩
  · simpa using hN 1 (fun i => i.elim0)
  · simpa using h

theorem polarFormsLe_zero_iff
    {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (h : ℝ) : PolarFormsLe2 m χ h ↔ FormsLe2 m A h := by
  unfold PolarFormsLe2 FormsLe2
  simp only [isPolarForm_zero_iff_pluriform]

theorem polarFormsLe_congr_eq {F : Type} [Field F] [NumberField F] {n m : ℕ}
    {A A' : Subalgebra F F⸨X⸩} (e : A = A') (χ : Fin n → A' →ₐ[F] F) (h : ℝ) :
    PolarFormsLe2 m (fun i => (χ i).comp (Subalgebra.equivOfEq A A' e).toAlgHom) h ↔
      PolarFormsLe2 m χ h := by
  subst e
  have : (fun i => (χ i).comp (Subalgebra.equivOfEq A A rfl).toAlgHom) = χ :=
    funext fun i => AlgHom.ext fun c => rfl
  rw [this]

theorem pair_isGoodOutside_curve {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : P.IsGoodOutside2 S) : P.C.IsGoodOutside2 S :=
  fun l hl => by
    obtain ⟨𝒳, Z, t, i, z, hs, hp, hpb, -⟩ := hS l hl
    exact ⟨𝒳, t, i, hs, hp, hpb⟩

theorem mem_valuationSubring_iff_place_le_one
    {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem empty_pair_isGoodOutside
    (G : ArithmeticPrerequisites) {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) (x : C.RationalPoint2)
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.IsGoodOutside2 S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).IsGoodOutside2 S := fun l hl => by
  have := ((G.curve_good_reduction_iff F C x (FinitePlace.mk l) _ (mem_valuationSubring_iff_place_le_one l)).1).mp
    (hS l hl)
  simpa [Pair.HasEtaleReductionAt] using this

theorem point_eq_of_centre_eq
    (gatherAt : RationalPointEnumerationCriterion) {E : Type} [Field E] {C' : SmoothCurveData E}
    {x' z : C'.RationalPoint2} (h : x'.centre2 = z.centre2) : x' = z :=
  (gatherAt E ⟨C', x', ∅, by simp, by simp⟩ 0).1 h

theorem map_lifted_centre
    {F E : Type} [Field F] [Field E] {C : SmoothCurveData F} {C' : SmoothCurveData E}
    {p : C'.X ⟶ C.X} {e : C.RationalPoint2 → C'.RationalPoint2} (hpe : ∀ x, p ⁻¹' {x.centre2} = {(e x).centre2})
    (x : C.RationalPoint2) : p (e x).centre2 = x.centre2 := by
  have h : (e x).centre2 ∈ p ⁻¹' {x.centre2} := by rw [hpe]; rfl
  simpa using h

theorem eq_lifted_centre_of_map
    {F E : Type} [Field F] [Field E] {C : SmoothCurveData F} {C' : SmoothCurveData E}
    {p : C'.X ⟶ C.X} {e : C.RationalPoint2 → C'.RationalPoint2} (hpe : ∀ x, p ⁻¹' {x.centre2} = {(e x).centre2})
    (x : C.RationalPoint2) {z : C'.X} (hz : p z = x.centre2) : z = (e x).centre2 := by
  have h : z ∈ p ⁻¹' {x.centre2} := hz
  rw [hpe] at h
  exact h

theorem preimage_range_centres
    {F E : Type} [Field F] [Field E] {C : SmoothCurveData F} {C' : SmoothCurveData E}
    {p : C'.X ⟶ C.X} {e : C.RationalPoint2 → C'.RationalPoint2} (hpe : ∀ x, p ⁻¹' {x.centre2} = {(e x).centre2})
    {n : ℕ} (y : Fin n → C.RationalPoint2) :
    p ⁻¹' Set.range (fun i => (y i).centre2) = Set.range fun i => (e (y i)).centre2 := by
  rw [← Set.iUnion_singleton_eq_range, ← Set.iUnion_singleton_eq_range, Set.preimage_iUnion]
  simp only [hpe]

theorem samePoints_of_compatible {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = extend2 A E)
    (χ : Fin n → A →ₐ[F] F) (chiDoublePrime : Fin n → A' →ₐ[E] E)
    (h : ∀ i (c : A) (c' : A'), c'.1 = c.1.map (algebraMap F E) →
      chiDoublePrime i c' = algebraMap F E (χ i c)) :
    SamePoints2 χ (fun i => (chiDoublePrime i).comp (Subalgebra.equivOfEq _ _ hA.symm).toAlgHom) := by
  intro i a a' ha
  exact h i a _ ha

theorem compat_eval_of_samePoints
    {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = extend2 A E)
    (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → extend2 A E →ₐ[E] E) (hs : SamePoints2 χ χ') (i : Fin n)
    (c : A) (c' : A') (hc : c'.1 = c.1.map (algebraMap F E)) :
    (χ' i).comp (Subalgebra.equivOfEq _ _ hA).toAlgHom c' = algebraMap F E (χ i c) :=
  hs i c _ hc

theorem heightWith_of_canonical
    (G : ArithmeticPrerequisites) (growthData : RationalPointEnumerationCriterion) (netParams : CurveBaseChangeProperties2)
    (swapLabel : SectionHeightIffPolarForms) {g r : ℕ} {a b B : ℝ}
    (hc : CanonicalHeightWith2 g 0 r a b B) : HeightWith2 g r a b B := by
  intro F E _ _ _ _ _ C x j S hr hg hj hS m hm
  obtain ⟨⟨C', p, hbc⟩, hRest⟩ := netParams F E C
  obtain ⟨-, e, hpe, hExp⟩ := hRest C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := hExp x j hj
  have key := hc F E ⟨C, x, ∅, by simp, by simp⟩ C' p (e x) S hr hg rfl
    (by simp [Pair.degree3]) hbc (map_lifted_centre hpe x)
      (empty_pair_isGoodOutside G C x hS) m hm
  rw [← hreg, ← polarFormsLe_zero_iff m (fun i => i.elim0)]
  refine (swapLabel E C' (e x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mp ?_
  have hT : p ⁻¹' ((∅ : Finset C.X) : Set C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.RationalPoint2).centre2) := by
    simp
  rw [hT] at key
  exact key

theorem canonical_of_heightWith
    (G : ArithmeticPrerequisites) (gatherAt : RationalPointEnumerationCriterion) (netParams : CurveBaseChangeProperties2) (swapLabel : SectionHeightIffPolarForms)
    {g r : ℕ} {a b B : ℝ}
    (hw : HeightWith2 g r a b B) : CanonicalHeightWith2 g 0 r a b B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard hDegEq22 hbc hx hS m hm
  have hΔ : P.Δ = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj⟩ := (G.hSectionAux3 F P.C).1 P.x
  obtain ⟨-, e, hpe, hExp⟩ := (netParams F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := hExp P.x j hj
  obtain rfl : x' = e P.x := point_eq_of_centre_eq gatherAt
    (eq_lifted_centre_of_map hpe P.x hx)
  have key := hw F E P.C P.x j S hr hg hj (pair_isGoodOutside_curve hS) m hm
  rw [← hreg, ← polarFormsLe_zero_iff m (fun i => i.elim0)] at key
  have := (swapLabel E C' (e P.x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mpr key
  have hT : p ⁻¹' (P.Δ : Set P.C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.RationalPoint2).centre2) := by
    simp [hΔ]
  rw [hT]
  exact this

theorem poleHeight_of_canonical
    (G : ArithmeticPrerequisites) (gatherAt : RationalPointEnumerationCriterion) (netParams : CurveBaseChangeProperties2) (swapLabel : SectionHeightIffPolarForms)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hc : CanonicalHeightWith2 g n r (1 + a) (1 + a) B) : PoleHeightAt2 g n r a B := by
  intro F E _ _ _ _ _ P j y χ S hr hg hj hYInj hΔ hχ hS
  obtain ⟨⟨C', p, hbc⟩, hRest⟩ := netParams F E P.C
  obtain ⟨-, e, hpe, hExp⟩ := hRest C' p hbc
  obtain ⟨j', hj', hreg, hVal2⟩ := hExp P.x j hj
  obtain ⟨ev, hRealization⟩ := G.values E C' (e P.x) j' hj'
  have hNonzero : ∀ i, e (y i) ≠ e P.x := by
    intro i h
    have h1 := map_lifted_centre hpe (y i)
    rw [h, map_lifted_centre hpe P.x] at h1
    apply P.off
    have h2 : P.x.centre2 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, h1]; exact ⟨i, rfl⟩
    exact h2
  have hχ' : ∀ i, IsValue2 j' (e (y i)) (ev ⟨e (y i), hNonzero i⟩) := fun i =>
    (hRealization ⟨e (y i), hNonzero i⟩ _).mpr rfl
  refine ⟨fun i => (ev ⟨e (y i), hNonzero i⟩).comp (Subalgebra.equivOfEq _ _ hreg.symm).toAlgHom,
    samePoints_of_compatible hreg χ _ fun i => (hVal2 (y i) (χ i) _ (hχ i)).mp (hχ' i),
      fun m hm => ?_⟩
  rw [polarFormsLe_congr_eq]
  refine (swapLabel E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mp ?_
  have hcd := ((gatherAt F P n).2).mpr ⟨y, hYInj, hΔ⟩
  have key := hc F E P C' p (e P.x) S hr hg hcd.1 hcd.2 hbc
    (map_lifted_centre hpe P.x) hS m hm
  rw [hΔ, preimage_range_centres hpe] at key
  exact key

theorem canonical_of_poleHeight
    (G : ArithmeticPrerequisites) (gatherAt : RationalPointEnumerationCriterion) (netParams : CurveBaseChangeProperties2) (swapLabel : SectionHeightIffPolarForms)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hp : PoleHeightAt2 g n r a B) : CanonicalHeightWith2 g n r (1 + a) (1 + a) B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard hDegEq22 hbc hx hS m hm
  obtain ⟨y, hYInj, hΔ⟩ := ((gatherAt F P n).2).mp ⟨hcard, hDegEq22⟩
  obtain ⟨j, hj⟩ := (G.hSectionAux3 F P.C).1 P.x
  obtain ⟨ev, hRealization⟩ := G.values F P.C P.x j hj
  have hNonzero : ∀ i, y i ≠ P.x := by
    intro i h
    apply P.off
    have h2 : P.x.centre2 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, ← h]; exact ⟨i, rfl⟩
    exact h2
  have hχ : ∀ i, IsValue2 j (y i) (ev ⟨y i, hNonzero i⟩) := fun i =>
    (hRealization ⟨y i, hNonzero i⟩ _).mpr rfl
  obtain ⟨χ', hAgreement, hle⟩ := hp F E P j y _ S hr hg hj hYInj hΔ hχ hS
  obtain ⟨-, e, hpe, hExp⟩ := (netParams F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, hVal2⟩ := hExp P.x j hj
  obtain rfl : x' = e P.x := point_eq_of_centre_eq gatherAt
    (eq_lifted_centre_of_map hpe P.x hx)
  have hχ' : ∀ i, IsValue2 j' (e (y i))
      ((χ' i).comp (Subalgebra.equivOfEq _ _ hreg).toAlgHom) := fun i =>
    (hVal2 (y i) _ _ (hχ i)).mpr
      (compat_eval_of_samePoints hreg (fun i => ev ⟨y i, hNonzero i⟩) χ' hAgreement i)
  have := (swapLabel E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mpr
    ((polarFormsLe_congr_eq hreg χ' _).mpr (hle m hm))
  rw [hΔ, preimage_range_centres hpe]
  exact this

end

theorem height_statement_equivalences : HeightEquivalencesOfBaseChange := fun G gatherAt netParams swapLabel _ _ _ _ _ =>
  ⟨⟨heightWith_of_canonical G gatherAt netParams swapLabel,
      canonical_of_heightWith G gatherAt netParams swapLabel⟩,
    fun _ => ⟨poleHeight_of_canonical G gatherAt netParams swapLabel,
      canonical_of_poleHeight G gatherAt netParams swapLabel⟩⟩

end ArithmeticCore.SmoothCurveData
