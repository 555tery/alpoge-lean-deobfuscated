/- Reading edition
Uses the base change map on top Kähler forms to show that an imported model satisfying a
covering hypothesis enjoys the target property after field extension, as the stated
implication requires.
-/

module
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kaehlerBaseChangeAlternating2 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def exteriorPowerBaseChange : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerBaseChangeAlternating2 L K L' K')

private lemma topFormBaseChange_iotaMulti (v : Fin g → Ω[K⁄L]) :
    exteriorPowerBaseChange L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [exteriorPowerBaseChange, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma topFormBaseChange_smul (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    exteriorPowerBaseChange L K L' K' (k • x) = algebraMap K K' k • exteriorPowerBaseChange L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

theorem model_property_transfer : logLatticeOfFiniteCover (g := g) := by
  intro L K _ _ _ _ m hm
  obtain ⟨c, n, S, hc, hcover, hSpan⟩ := hm
  refine ⟨c, hc, ?_⟩
  intro L' _ _ _ K' _ _ _ _ _ _ w' O hO
  obtain ⟨k, hk⟩ := hcover (O.comap (algebraMap K K')) fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply L K K',
      IsScalarTower.algebraMap_apply L L' K']
    apply hO
    rw [← RingOfIntegers.mapRingHom_apply]
    exact w'.valuation_le_one _
  obtain ⟨N, a, u, ha, hω⟩ := hSpan k
  refine ⟨N, fun j => algebraMap K K' (a j),
    fun j i => Units.map (algebraMap K K' : K →* K') (u j i), fun j => ?_, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (ha j))
  · have h1 : exteriorPowerBaseChange L K L' K' (m.formIn2 L K) = m.formIn2 L' K' := by
      rw [ImportedTopFormModel.formIn2, ImportedTopFormModel.formIn2, topFormBaseChange_smul, topFormBaseChange_iotaMulti]
      simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← h1, hω, topFormBaseChange_smul, map_sum, ← IsScalarTower.algebraMap_apply L K K']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [topFormBaseChange_smul, topFormBaseChange_iotaMulti]
    congr 2
    funext i
    simp only [map_smul, KaehlerDifferential.map_D, Units.coe_map, MonoidHom.coe_coe]
    rw [← map_inv₀, algebraMap_smul]

end ArithmeticCore.AbelianHeights2
