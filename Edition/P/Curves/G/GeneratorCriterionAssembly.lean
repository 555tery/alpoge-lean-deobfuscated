/- Reading edition
Combines several prerequisite propositions about pole orders, integral closures and
residue data to prove a criterion on chart families and valuation rings.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem generator_criterion_assembly : NormalizedChartsOfModelData := by
  intro b hs2 haLe4 hkf hfr hStepError F K _ _ _ _ g w O j hO hg ht 𝒜 P₀ T h𝒜 hP₀ hT hoff hKey2 hModelBound
  have : PerfectField F := PerfectField.ofCharZero
  obtain ⟨⟨hDVR, hfin⟩, -⟩ := b.hSubspaceInput F K w O 𝒜 g hO
  have hFun : IsFunctionField2 F K := (((b.hArithmeticData2 F K).1 g).1 hg).1
  let M : ImportedModel := { O := O, F := F, K := K, function := hFun, toImportedCharts := 𝒜, atlas := h𝒜 }
  obtain ⟨Γ⟩ := b.hClosure17 M
  let _ := Γ.field
  let _ : Algebra M.residueField4 Γ.L := Γ.algebra
  obtain ⟨hgSpec, φ₀, hSqrtNonneg2, hDegreeAux3⟩ := b.hDerived M Γ g hg
  obtain ⟨-, hBase4, -, hconst, -⟩ := b.hFiniteness2 M Γ
  have hCompat : Γ.ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap M.residueField4 Γ.L).range := by
    ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hmem : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨c, rfl⟩ := (hconst a).1 hmem
      have hf : f = ⟨_, Γ.base c⟩ :=
        Subtype.ext (by rw [← ha]; exact (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm)
      exact ⟨IsLocalRing.residue M.O c, by rw [hf, Γ.const]⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨⟨_, Γ.base c⟩,
        ⟨algebraMap M.O M.F c, (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm⟩, Γ.const c⟩
  have hkReal : GoodReductionWitness g w.1 φ₀ := by
    refine ⟨M.residueField4, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, fun a => ?_, Γ.surjective_to_field, hCompat,
      hgSpec, fun h => hSqrtNonneg2 ?_, hDegreeAux3⟩
    · refine (hconst a).trans ⟨fun ⟨c, hc⟩ => hc ▸ (hO _).1 c.2, fun h => ⟨⟨a, (hO a).2 h⟩, rfl⟩⟩
    · obtain ⟨r, hr⟩ := h
      exact hr ▸ isAlgebraic_algebraMap r
  obtain ⟨μ, Φ, -, -, hn⟩ := haLe4 F K g w O j hO hg ht Γ.V φ₀ hkReal
  obtain ⟨φ, -, -, -, hφ⟩ := hn (2 * g + 1) (by omega)
  have hfoc : IsReduciblePoleParameter g w.1 j φ := hφ (by omega)
  obtain ⟨hB, hadj, -, -⟩ := hfr F K g w O j hO hg ht Γ.V φ hfoc
  have hPhiTranscendental : Transcendental F φ.1 := by
    have hneg := hfoc.2.2
    exact (hs2 F K g j hg ht φ.1 (-(j φ.1).order).toNat hfoc.2.1 (by omega) (by omega)).1
  obtain ⟨hFiberAux5, hFiberSum⟩ := hkf F K g w O j hO hg ht Γ.V φ M.residueField4 Γ.L Γ.ρ hfoc.1 Γ.surjective_to_field hCompat
  have hRegularIff : ∀ f, Field.IsRegularAwayFromCenter j f ↔ ∀ P ≠ P₀, Over F P → f ∈ P := by
    intro f
    constructor
    · intro hf P hNonzero hP
      refine hf P hP ?_
      by_contra hno
      push Not at hno
      exact hNonzero (ValuationSubring.ext _ _ fun y => ⟨fun hy => (hP₀ y).1 (hno y hy),
        fun hy => (b.place_properties F K g j hg ht).2 P hP hno y ((hP₀ y).2 hy)⟩)
    · rintro hf P hP ⟨y, hy, hyo⟩
      refine hf P ?_ hP
      rintro rfl
      exact absurd ((hP₀ y).2 hy) (not_le.2 hyo)
  have hPOver : Over F P₀ := fun c => (hP₀ _).1 (by
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C])
  have hPNeTop : P₀ ≠ ⊤ := by
    obtain ⟨t, hTMul⟩ := ht
    intro h
    have hPos12 : j t ≠ 0 := by
      intro h0
      rw [h0, HahnSeries.order_zero] at hTMul
      exact one_ne_zero hTMul.symm
    have hle : 0 ≤ (j t⁻¹).order := (hP₀ _).2 (by rw [h]; exact ValuationSubring.mem_top _)
    have htne : t ≠ 0 := fun h0 => hPos12 (by rw [h0, map_zero])
    have hinv : j t⁻¹ * j t = 1 := by rw [← map_mul, inv_mul_cancel₀ htne, map_one]
    have hNonzero : j t⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    have hValEq := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul hNonzero hPos12, HahnSeries.order_one, hTMul] at hValEq
    omega
  have hout : MarkedAffineModel Γ P₀ T (integralClosureAdjoin O φ.1) :=
    { finite := hT
      off := hoff
      place := by
        intro P hP
        rcases Set.mem_insert_iff.1 hP with rfl | hP
        · exact ⟨hPOver, hPNeTop⟩
        · exact hKey2 P hP
      components2 := hModelBound
      mem := fun f => (hB f).trans (and_comm.trans (and_congr_right' (hRegularIff f)))
      generic2 := by
        rw [hadj]
        exact (b.hGeneratorData2 F K hFun.1 φ.1 hPhiTranscendental).1.1
      fibre := ⟨integralClosureAdjoin M.residueField4 (Γ.ρ φ), hFiberSum.symm, (b.hGeneratorData2 M.residueField4 Γ.L hBase4 (Γ.ρ φ) hFiberAux5).1.1⟩ }
  exact ⟨Γ.V, φ, hfoc, hStepError M Γ P₀ T _ hout⟩

end ArithmeticCore.SmoothCurveData
