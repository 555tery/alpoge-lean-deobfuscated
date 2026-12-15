/- Reading edition
Combines the polynomial criterion, directional rigidity, and finiteness of possible gap
sets to obtain finite normalized families after adjoining finitely many elements.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

private theorem map_map9 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : SaturatedFiltration R g)
    (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show SaturatedFiltration.mk _ _ = SaturatedFiltration.mk _ _
  congr 1

private theorem is_unit_small_map {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (ρ : R →+* R')
    (h : IsUnit (small g : R)) : IsUnit (small g : R') := by
  simpa using h.map ρ

private theorem gap_set_mem_filtered_powerset {R : Type} [CommRing R] {g : ℕ} {D : SaturatedFiltration R g} (hD : D.IsStandard) :
    D.order_nonpos_and_gap_encard_eq ∈ (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) := by
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun i hi => Finset.mem_range.2 (hD.range i hi).2, hD.card⟩

theorem finite_normalized_family_after_ext : FiniteFamilyFromRigidity := by
  classical
  intro hSeriesSpec hSL hComparison2 hGenus hSat2 R K _ _ _ _ _ g C hg hUpper hC
  have hVal2 : ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).IsStandard := fun R' _ ρ =>
    ((hSeriesSpec.hReduce R g C hC).2.2.2.2.2.1 R' ρ).1
  choose P m hPm using fun S : Finset ℕ => hComparison2 R g C S hg hUpper hC
  have hFstCongr : ∀ S : Finset ℕ, ∀ b b' : Fin (2 * g) → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
      IsUnit (MvPolynomial.aeval b (m S)) →
      (∀ i, MvPolynomial.aeval b (P S i) = 0 ∧ MvPolynomial.aeval b' (P S i) = 0) → b = b' := by
    intro S b b' hfst hu hP
    have hPolyEval3 : ∀ p : MvPolynomial (Fin (2 * g)) R,
        (MvPolynomial.aeval b p).fst = (MvPolynomial.aeval b' p).fst := by
      intro p
      have e := fun c : Fin (2 * g) → DualNumber K =>
        MvPolynomial.comp_aeval_apply c (TrivSqZeroExt.fstHom R K K) p
      simp only [TrivSqZeroExt.fstHom_apply] at e
      rw [e b, e b']
      simp only [hfst]
    have hu' : IsUnit (MvPolynomial.aeval b' (m S)) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← hPolyEval3]
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hu
    obtain ⟨C₁, h₁⟩ := (hPm S (DualNumber K) (algebraMap R (DualNumber K)) b).2 ⟨hu, fun i => (hP i).1⟩
    obtain ⟨C₂, h₂⟩ := (hPm S (DualNumber K) (algebraMap R (DualNumber K)) b').2 ⟨hu', fun i => (hP i).2⟩
    refine hGenus (DualNumber K) g (C.map (algebraMap R (DualNumber K))) C₁ C₂ S (Ideal.span {DualNumber.eps}) b b'
      hg (is_unit_small_map (algebraMap R (DualNumber K)) hUpper) (hVal2 _ (algebraMap R (DualNumber K))) ?_ ?_ h₁ h₂
    · rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
      simp
    · intro h
      rw [Ideal.mem_span_singleton']
      refine ⟨TrivSqZeroExt.inl (b h - b' h).snd, ?_⟩
      ext <;> simp [hfst h]
  choose Z T hDataZ hT using fun S => hSat2 R K (Fin (2 * g)) (Fin (4 * g)) (P S) (m S) (hFstCongr S)
  set cells := (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) with hVariation
  refine ⟨cells.biUnion (fun S => T S ∪ (Z S).biUnion
    (fun z => Finset.univ.image z ∪ {(MvPolynomial.aeval z (m S))⁻¹})), fun R' hR' => ?_⟩
  have hTS : ∀ S ∈ cells, (T S : Set K) ⊆ R' := fun S hS x hx =>
    hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_left _ hx⟩)
  have hmem : ∀ S ∈ cells, ∀ z ∈ Z S, (∀ i, z i ∈ R') ∧ (MvPolynomial.aeval z (m S))⁻¹ ∈ R' := by
    intro S hS z hz
    refine ⟨fun i => hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)⟩), hR'
      (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)⟩)⟩
  set IsKeyConsistent := C.map (algebraMap R R') with hEval6
  have hSolution : ∀ S ∈ cells, ∀ z : Fin (2 * g) → R', (fun i => (z i : K)) ∈ Z S → ∃ C', IsKeyConsistent.IsGlobalSection S z C' := by
    intro S hS z hz
    obtain ⟨hNonzero, hP0⟩ := (hDataZ S _).1 hz
    have key : ∀ p : MvPolynomial (Fin (2 * g)) R,
        ((p.eval₂ (algebraMap R R') z : R') : K) = MvPolynomial.aeval (fun i => (z i : K)) p := fun p =>
      MvPolynomial.comp_aeval_apply z R'.val p
    refine (hPm S R' (algebraMap R R') z).2 ⟨?_, fun i => Subtype.val_injective ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨_, (hmem S hS _ hz).2⟩ (Subtype.val_injective ?_)
      rw [Subalgebra.coe_mul, key, Subalgebra.coe_one]
      exact mul_inv_cancel₀ hNonzero
    · rw [key, hP0 i]
      simp
  let ι := Σ S : cells, {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1}
  have : ∀ S : cells, Finite {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1} := fun S =>
    Finite.of_injective (fun z => (⟨_, z.2⟩ : Z S.1)) (by
      intro z z' h
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val h) i))
  have : Finite ι := inferInstance
  choose D hD using fun a : ι => hSolution a.1.1 a.1.2 a.2.1 a.2.2
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, fun k => D (e.symm k), fun k => ⟨(e.symm k).2.1, ?_⟩, ?_⟩
  · rw [(hD (e.symm k)).1.2.2.1]
    exact hD (e.symm k)
  · intro L _ ρ S b D' hD'
    rw [map_map9] at hD'
    have hS : S ∈ cells := by
      have h := gap_set_mem_filtered_powerset hD'.1.2.1
      rwa [hD'.1.2.2.1] at h
    obtain ⟨hu, hP⟩ := (hPm S L (ρ.comp (algebraMap R R')) b).1 ⟨D', hD'⟩
    obtain ⟨z, hz, rfl⟩ := hT S R' (hTS S hS) L ρ b hu.ne_zero hP
    let a : ι := ⟨⟨S, hS⟩, ⟨z, hz⟩⟩
    refine ⟨e a, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have h1 := ((hSL R' g IsKeyConsistent hg (is_unit_small_map (algebraMap R R') hUpper) (hVal2 R' _)).1 S z (D a) (hD a).1).2.2 L ρ
    rw [hEval6, map_map9] at h1
    exact ((hSL L g (C.map (ρ.comp (algebraMap R R'))) hg (is_unit_small_map (ρ.comp (algebraMap R R')) hUpper) (hVal2 L _)).1 S (ρ ∘ z) _
      h1).2.1 D' hD'.1

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
