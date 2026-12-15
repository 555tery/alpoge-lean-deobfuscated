/- Reading edition
Uses divisibility at a transcendental common zero to construct a valuation where the
parameter specializes and a prescribed polynomial factor vanishes modulo the maximal
ideal.
-/

module

public import P.Consequences.H.HyperellipticSquareProductReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial ArithmeticResults.Curves2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma dvd_of_transcendental_common_zero {G H : k[X][X]} {t y : K} (ht : Transcendental k t)
    (hG : Irreducible G) (hIndexWeightEq : 0 < G.natDegree)
    (hyEq3 : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0)
    (hHeightEq3 : H.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : G ∣ H := by
  have hinj : Function.Injective (aeval t : k[X] →ₐ[k] K).toRingHom :=
    transcendental_iff_injective.mp ht
  set f : FractionRing k[X] →+* K := IsFractionRing.lift hinj
  have hf : f.comp (algebraMap k[X] (FractionRing k[X])) =
      (aeval t : k[X] →ₐ[k] K).toRingHom := RingHom.ext (IsFractionRing.lift_algebraMap hinj)
  have hprim := hG.isPrimitive hIndexWeightEq.ne'
  have hirr := (hprim.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing k[X])).mp hG
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing k[X]) ?_
  by_contra hNotDvd2
  obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.mpr hNotDvd2
  have := congrArg (eval₂ f y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_map, eval₂_map, hf, hyEq3, hHeightEq3, eval₂_one] at this
  simp at this

theorem exists_valuation_at_specialized_factor : FactorPlaceExists := by
  intro k K E _ _ _ _ _ _ _ G t y x h hhCond hG hh hdvd
  set ev : k[X][X] →+* E :=
    (algebraMap K E).comp (eval₂RingHom (aeval t : k[X] →ₐ[k] K).toRingHom y) with homogeneousEvaluation
  have hT : ev (C (X - C x)) = algebraMap K E t - algebraMap k E x := by
    simp [homogeneousEvaluation, ← IsScalarTower.algebraMap_apply]
  have hH : ev (h.map C) = aeval (algebraMap K E y) h := by
    rw [aeval_algebraMap_apply]
    simp only [homogeneousEvaluation, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_map,
      aeval_def]
    have hC : (aeval t : k[X] →ₐ[k] K).toRingHom.comp C = algebraMap k K :=
      RingHom.ext fun c => by simp
    rw [hC]
  set A : Subring E := ev.range
  have hI : Ideal.span {(⟨_, C (X - C x), rfl⟩ : A), ⟨_, h.map C, rfl⟩} ≠ ⊤ := by
    intro htop
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (htop ▸ Submodule.mem_top (x := (1 : A)))
    obtain ⟨P, hP⟩ := a.2
    obtain ⟨Q, hQ⟩ := b.2
    have hD : ev (P * C (X - C x) + Q * h.map C - 1) = 0 := by
      have := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      rw [map_sub, map_add, map_mul, map_mul, hP, hQ, this, map_one, sub_self]
    have hDvd : G ∣ P * C (X - C x) + Q * h.map C - 1 :=
      dvd_of_transcendental_common_zero hhCond.transcendental hG hhCond.natDegree_pos hhCond.root
        ((map_eq_zero_iff _ (algebraMap K E).injective).mp hD)
    set ψ : k[X][X] →+* AdjoinRoot h :=
      eval₂RingHom ((AdjoinRoot.of h).comp (evalRingHom x)) (AdjoinRoot.root h)
    have hCompEq : ((AdjoinRoot.of h).comp (evalRingHom x)).comp C = AdjoinRoot.of h :=
      RingHom.ext fun c => by simp
    have hPsiG : ψ G = 0 := by
      rw [coe_eval₂RingHom, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hdvd
    have hPsiH : ψ (h.map C) = 0 := by
      rw [coe_eval₂RingHom, eval₂_map, hCompEq, AdjoinRoot.eval₂_root]
    have hPsiLin : ψ (C (X - C x)) = 0 := by simp [ψ]
    obtain ⟨R, hR⟩ := hDvd
    have hPsiR := congrArg ψ hR
    rw [map_mul, hPsiG, zero_mul, map_sub, map_add, map_mul, map_mul, hPsiLin, hPsiH, map_one] at hPsiR
    have := AdjoinRoot.nontrivial h (natDegree_pos_iff_degree_pos.mp hh).ne'
    simp at hPsiR
  obtain ⟨O, hValSub, hNonunits⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hmem : ∀ p : k[X][X], ev p ∈ O := fun p => hValSub ⟨p, rfl⟩
  refine ⟨O, fun c => ?_, ?_, ?_, ?_⟩
  · simpa [homogeneousEvaluation, ← IsScalarTower.algebraMap_apply] using hmem (C (C c))
  · simpa [homogeneousEvaluation] using hmem X
  · rw [← hT, ← ValuationSubring.mem_nonunits_iff]
    exact hNonunits ⟨_, Ideal.subset_span (Set.mem_insert _ _), rfl⟩
  · rw [← hH, ← ValuationSubring.mem_nonunits_iff]
    exact hNonunits ⟨_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩

end ArithmeticResults.HyperellipticHeights
