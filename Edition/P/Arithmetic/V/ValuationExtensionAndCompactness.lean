/- Reading edition
Proves extension of subring homomorphisms into algebraically closed fields to valuation
subrings via the graph subring in the product, and pairs it with quasi-compactness of
valuation subrings containing a subset.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf
import P.Arithmetic.U.UltralimitValuationSubrings
import P.Arithmetic.V.ValuationRingCriterionByDegree

noncomputable section
namespace ArithmeticCore.Pipeline
open ValuationExtension

theorem valuation_extension_and_compactness (_h : HypLeftRegularity) : ValuationExtensionAndCompactness := by
  intro K _
  refine ⟨fun R Ω _ _ ψ => ?_, exists_finite_valuation_subcover⟩
  let Γ : Subring (K × Ω) := (RingHom.prod R.subtype ψ).range
  have hΓ : IsSingleValued Γ := by
    rintro b ⟨r, hr⟩
    have h1 : (r : K) = 0 := congrArg Prod.fst hr
    have h2 : ψ r = b := congrArg Prod.snd hr
    rw [← h2, show r = 0 from Subtype.ext h1, map_zero]
  obtain ⟨M, hMAdmissible, hM, hmax⟩ := exists_maximal_single_valued_extension Γ hΓ
  have hE := maximal_partial_hom_of_maximal_graph hM hmax
  let W : ValuationSubring K :=
    { graphDomain M with
      mem_or_inv_mem' := fun x => by
        rcases eq_or_ne x 0 with rfl | x0
        · exact .inl (graphDomain M).zero_mem
        · exact val hE x0 }
  have hSpanAux2 : R ≤ W.toSubring := fun a ha => fst_mem_graph_domain (hMAdmissible ⟨⟨a, ha⟩, rfl⟩)
  let ψ' : W →+* Ω :=
    { toFun := fun a => graphHom hM ⟨a.1, a.2⟩
      map_one' := (graphHom hM).map_one
      map_mul' := fun a b => (graphHom hM).map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := (graphHom hM).map_zero
      map_add' := fun a b => (graphHom hM).map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  refine ⟨W, hSpanAux2, ψ', fun a => graph_hom_apply_fst hM (hMAdmissible ⟨a, rfl⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra c
    have v1 : W.valuation (a : K) = 1 := le_antisymm (W.valuation_le_one a) (not_lt.1 c)
    have u := ((W.valuation_eq_one_iff a).2 v1).map ψ'
    rw [h, isUnit_zero_iff] at u
    exact zero_ne_one u
  · by_contra c
    have m := ValuationExtension.compare_of_coordinate_dependence hE (s := ⟨a.1, a.2⟩) c
    have u : IsUnit a := IsUnit.of_mul_eq_one (b := ⟨_, m⟩) (Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_map_ne_zero c)))
    rw [W.valuation_eq_one_iff] at u
    exact (ne_of_lt h) u

end ArithmeticCore.Pipeline
