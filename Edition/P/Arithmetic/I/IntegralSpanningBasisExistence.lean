/- Reading edition
Shows that scaling preserves the local unit sublattice, identifies the integral span of a
reduction-compatible basis with it, and builds integral spanning bases for genus g ≥ 2
curves with good reduction outside finitely many places.
-/

module
public import P.Arithmetic.G.GoodReductionCurveDatum
public import P.Arithmetic.P.PatchingLocalIntegralSpans
public import P.Arithmetic.P.ProductCoordinateHeightBounds
public import P.Arithmetic.C.ConductorBoundsForSmallPrimeEnlargement
public import P.Arithmetic.G.GoodReductionOfPlaneModels

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField IsDedekindDomain StatementData Module

theorem GoodReductionWithPrimitiveCoord.smul_mem_unitSublattice {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : GoodReductionWithPrimitiveCoord K k L l) {x : K} {n : ℕ} {c : F}
    (hc : l.valuation F c ≤ 1) {h : K} (hh : h ∈ r.levelLattice x n) : c • h ∈ r.levelLattice x n := by
  have hh' : r.reduction.IsIntegralSection F x r.coord n h := hh
  show r.reduction.IsIntegralSection F x r.coord n (c • h)
  refine ⟨Submodule.smul_mem _ c hh'.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  exact mul_mem ((r.liesOver c).2 hc) hh'.mem

private theorem span_range_basis_coe {F K ι : Type} [Field F] [Field K] [Algebra F K] {V : Submodule F K}
    (e : Basis ι F V) : Submodule.span F (Set.range fun a => (e a : K)) = V := by
  have h : (Set.range fun a => (e a : K)) = V.subtype '' Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem localIntegralSpan_eq_unitSublattice {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : GoodReductionWithPrimitiveCoord K k L l) {x : K} {n : ℕ}
    {ι : Type} [Fintype ι] {u : ι → K} (hu : Submodule.span F (Set.range u) = descendedPluricanonicalSpace F k L x n)
    (hiff : ∀ c : ι → F, r.reduction.IsIntegralSection F x r.coord n (∑ a, c a • u a) ↔
      ∀ a, algebraMap F L (c a) ∈ r.reduction.W) :
    localIntegralSpan l u = r.levelLattice x n := by
  ext h
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (hiff c).2 fun a => (r.liesOver (c a)).2 (hc a)
  · intro hh
    have hh' : r.reduction.IsIntegralSection F x r.coord n h := hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hu ▸ hh'.mem_sections)
    exact ⟨c, fun a => (r.liesOver (c a)).1 ((hiff c).1 hh' a), rfl⟩

theorem exists_integral_spanning_basis {g d : ℕ} (hg : 2 ≤ g) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [Algebra (AlgebraicClosure F) L] [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L]
    [Algebra.IsPushout F K (AlgebraicClosure F) L] [coordinateData.V.hasGraphSizeBound (AlgebraicClosure F) L]
    (hgen : coordinateData.V.genus2 (AlgebraicClosure F) L = g) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ l ∉ S, HasGoodFrobeniusReduction K (AlgebraicClosure F) L l) :
    ∃ (x : K) (hx : Transcendental F x) (r : ∀ l ∉ S, GoodReductionWithPrimitiveCoord K (AlgebraicClosure F) L l) (J : ℝ)
      (e : Fin (gridDimension g d) → K),
      (Datum3.mk F K L hd hgen x hx S r).IsIntegralSpanningBasis J e := by
  classical
  obtain ⟨x, hx⟩ := exists_transcendental2 F K (AlgebraicClosure F) L
  have hg' : 2 ≤ coordinateData.V.genus2 (AlgebraicClosure F) L := hgen ▸ hg
  have := regularFunctions_finiteDimensional (AlgebraicClosure F) L hx 4
  have hr : finrank F (descendedPluricanonicalSpace F (AlgebraicClosure F) L x 4) = 7 * (g - 1) := by
    rw [finrank_regularFunctions_eq (AlgebraicClosure F) L hx (by norm_num) hg', hgen]
  let b := Module.finBasisOfFinrankEq F _ hr
  let b' : Fin (7 * (g - 1)) → K := fun a => (b a : K)
  have hSpanBasis : Submodule.span F (Set.range b') = descendedPluricanonicalSpace F (AlgebraicClosure F) L x 4 := span_range_basis_coe b
  have hBasisIndep3 : LinearIndependent F b' := by
    have h := b.linearIndependent.map' (descendedPluricanonicalSpace F (AlgebraicClosure F) L x 4).subtype (Submodule.ker_subtype _)
    exact h
  have hBasicBound : FunctionFields.derivativeWrt F x x = 1 := (algebraMap K L).injective (by
    rw [differential_base_change (AlgebraicClosure F) L hx,
      FunctionFields.derivative_self (separating_of_transcendental_map (AlgebraicClosure F) L hx), map_one])
  obtain ⟨T, hT⟩ := exists_good_reduction_almost_all (AlgebraicClosure F) L hx (I := Unit)
    (κ := fun _ => Fin (7 * (g - 1))) (u := fun _ => b') fun _ => hBasisIndep3
  have key : ∀ l (hl : l ∉ S), ∃ (r : GoodReductionWithPrimitiveCoord K (AlgebraicClosure F) L l) (u : Fin (7 * (g - 1)) → K),
      Submodule.span F (Set.range u) = descendedPluricanonicalSpace F (AlgebraicClosure F) L x 4 ∧
      localIntegralSpan l u = r.levelLattice x 4 ∧ (l ∉ T → u = b') := by
    intro l hl
    by_cases hLogT : l ∈ T
    · obtain ⟨residueField6, boundedField, _, _, _, _, _, R, hLiesOver6, hGood⟩ := hS l hl
      obtain ⟨z, hz⟩ := hGood.exists_separating_reduction
      obtain ⟨e, -, he⟩ := hGood.exists_integral_section_basis hx hz 4
      let r : GoodReductionWithPrimitiveCoord K (AlgebraicClosure F) L l := ⟨residueField6, boundedField, R, hLiesOver6, hGood, z, hz⟩
      let σ := finCongr hr
      have hSpan : Submodule.span F (Set.range fun a => (e (σ.symm a) : K)) =
          descendedPluricanonicalSpace F (AlgebraicClosure F) L x 4 := by
        refine Eq.trans ?_ (span_range_basis_coe e)
        congr 1
        exact σ.symm.surjective.range_comp fun a => (e a : K)
      refine ⟨r, _, hSpan, localIntegralSpan_eq_unitSublattice r hSpan fun c => ?_, fun h => absurd hLogT h⟩
      have hs : ∑ a, c a • (e (σ.symm a) : K) = ∑ a, (c ∘ σ) a • (e a : K) := by
        rw [← Equiv.sum_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hs]
      refine (he (c ∘ σ)).trans ⟨fun h a => ?_, fun h a => h (σ a)⟩
      simpa using h (σ.symm a)
    · obtain ⟨residueField6, boundedField, _, _, _, _, _, R, hLiesOver6, hGood, hprim, hPairing⟩ := hT l hLogT
      let r : GoodReductionWithPrimitiveCoord K (AlgebraicClosure F) L l := ⟨residueField6, boundedField, R, hLiesOver6, hGood, x, hprim⟩
      have h1 : ∀ a, b' a / FunctionFields.derivativeWrt F x x ^ 4 = b' a := fun a => by rw [hBasicBound, one_pow, div_one]
      have ho : R.HasIndependentReductions fun a => algebraMap K L (b' a / FunctionFields.derivativeWrt F x x ^ 4) := by
        simpa only [h1] using hPairing ()
      exact ⟨r, b', hSpanBasis, localIntegralSpan_eq_unitSublattice r hSpanBasis
        (FrobeniusPointReduction.HasIndependentReductions.integral_sum_iff_coeff_mem (fun a => (b a).2) ho), fun _ => rfl⟩
  choose r u hu hloc hTPow using key
  let U : HeightOneSpectrum (𝓞 F) → Fin (7 * (g - 1)) → K := fun l => if hl : l ∈ S then b' else u l hl
  have hUS : ∀ l ∈ S, U l = b' := fun l hl => by simp [U, hl]
  have hU : ∀ l (hl : l ∉ S), U l = u l hl := fun l hl => by simp [U, hl]
  obtain ⟨e, he, heAux⟩ := exists_global_local_span_generators hd b' hBasisIndep3 U (fun l => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hu l h, hSpanBasis]) T (fun l hl => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hTPow l h hl])
  obtain ⟨J, hIndexJ⟩ := exists_product_height_bound_of_finite (F := F) (m := 8 * g - 8) e
  refine ⟨x, hx, r, J, e, ⟨⟨he.trans hSpanBasis, hIndexJ⟩, fun l hl => ?_⟩⟩
  exact (heAux l).trans (by rw [hU l hl, hloc l hl])

end ArithmeticCore.FrobeniusProjectiveFiltration
