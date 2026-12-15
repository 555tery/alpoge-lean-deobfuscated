/- Reading edition
Assembles a good reduction criterion for curves, using that a finite place of a number
field yields a discrete valuation ring with finite residue field.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace good_reduction_criterion_proof

theorem ring (hP : FinitePlaceValuationMembership) (F : Type) [Field F] [NumberField F]
    (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have e : O = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F w.maximalIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    ext a
    rw [hO, hP F w.maximalIdeal a, NumberField.FinitePlace.mk_apply,
      NumberField.FinitePlace.norm_embedding_eq]
  subst e
  generalize w.maximalIdeal = l
  have hNonzero := l.ne_bot
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hNonzero
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F l)
  refine ⟨hd, ?_⟩
  have : Finite (NumberField.RingOfIntegers F ⧸ l.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient hNonzero
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal l.asIdeal _).toEquiv

theorem stableLead (hFiniteFibre : RelativeHeightBoundsExist) (hRepr2 : ModelValuationProperties) (hCancels9 :
    ReductionPreservesGenus) (M : ImportedModel) (g : ℕ)
    (w : AbsoluteValue M.F ℝ) (hw : ∀ a, a ∈ (algebraMap M.O M.F).range ↔ w a ≤ 1)
    (hg : HasRiemannRochGenus M.F M.K g) : HasGoodGenusReduction M.K g w := by
  obtain ⟨Γ⟩ := hFiniteFibre M
  obtain ⟨-, -, -, hconst, -⟩ := hRepr2 M Γ
  obtain ⟨hgen, φ, hφ, hdeg⟩ := hCancels9 M Γ g hg
  refine ⟨Γ.V, M.residueField4, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, φ,
    fun a => (hconst a).trans (hw a), Γ.surjective_to_field, ?_, hgen, ?_, hdeg⟩
  · ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hm : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨b, rfl⟩ := (hconst a).1 hm
      have hf : f = ⟨_, Γ.base b⟩ := Subtype.ext (ha.symm.trans
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm)
      exact ⟨IsLocalRing.residue M.O b, by rw [hf, Γ.const b]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
      exact ⟨⟨_, Γ.base b⟩, ⟨algebraMap M.O M.F b,
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm⟩, Γ.const b⟩
  · rintro ⟨c, hc⟩
    exact hφ (hc ▸ isAlgebraic_algebraMap c)

end good_reduction_criterion_proof

theorem good_reduction_criterion_proof : ResidueFiltrationsOfCancellation := by
  intro formHeight2 hFiniteFibre hRepr2 hCancels9 extension7 F K _ _ _ _ w O 𝒜 g hO
  obtain ⟨hDVR, hfin⟩ := good_reduction_criterion_proof.ring extension7 F w O hO
  refine ⟨⟨hDVR, hfin⟩, fun hA hg => ?_⟩
  have hFun : IsFunctionField2 F K := (((formHeight2 F K).1 g).1 hg).1
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have hw : ∀ a, a ∈ (algebraMap O F).range ↔ w.1 a ≤ 1 := fun a =>
    (⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩ : a ∈ (algebraMap O F).range ↔ a ∈ O).trans
      (hO a)
  exact good_reduction_criterion_proof.stableLead hFiniteFibre hRepr2 hCancels9
    { O := O, F := F, K := K, function := hFun, toImportedCharts := 𝒜, atlas := hA } g w.1 hw hg

end ArithmeticCore.SmoothCurveData
