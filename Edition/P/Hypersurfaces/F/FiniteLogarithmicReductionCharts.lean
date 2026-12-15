/- Reading edition
Combines local changes of variables with valuation compactness to obtain finitely many
smooth models whose coefficient derivatives admit integral combinations of logarithmic
derivatives of units.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
import P.Hypersurfaces.V.ValuationUnitsAndLogDerivatives
set_option autoImplicit false

open MvPolynomial
namespace SmoothHypersurfaces2
open ValuationUnitLemmas
theorem ValuationUnitLemmas.one2 (el : EliminationExists) (substitution2 : SubstitutionLaws) (gi : GoodReductionCriterion) (frameExists2 : NormalizedFrameExists) (sl : FrameDerivationRigidity) {n d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : MvPolynomial (Fin n) L} (d3 : 3 ≤ d) (hF : F.IsHomogeneous d) {O : ValuationSubring L} (o : Over k O) {F' : MvPolynomial (Fin n) K} {g' : GL (Fin n) L}
    (hGoodReduction5 : GoodReduction3 (O.comap j) F') (e : map j F' = subst g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, NormalizedFrame k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → GoodReduction3 O' (subst g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((subst g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el n d
  have hValD : ∀ O : ValuationSubring L, Over k O → O.valuation (d : L) = 1 := fun O o => by
    rw [← map_natCast (algebraMap k L)]
    exact valuation_eq_one_iff_mem_and_inv_mem.2 ⟨(_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega)), o _, (congrArg (· ∈ O) (map_inv₀ _ _)).mp (o _)⟩
  have h1 : (map j F').IsHomogeneous d := e ▸ (substitution2 n L F).2.2.1 _ d hF
  obtain ⟨F₀, e₀, s₀⟩ : GoodReduction3 O (map j F') := by
    obtain ⟨F₀, rfl, s₀⟩ := hGoodReduction5
    exact ⟨map ((j.comp (O.comap j).subtype).codRestrict O fun a => a.2) F₀, by rw [map_map, map_map]; rfl, ((substitution2 n _ F₀).2.2.2.2.2.1 _ _).2.2.2.2 s₀⟩
  obtain ⟨g, I, s1, s2, hFormula⟩ := frameExists2 n d k L O _ d3 o h1 ⟨F₀, e₀, s₀⟩
  have h2 := (substitution2 n L _).2.2.1 g.val d h1
  obtain ⟨g₀, eg⟩ := exists_gl_lift_of_entries_mem s1
  obtain ⟨c2, l, hl⟩ := (gi n d ε L O _ h2 (hValD O o)).1 ⟨subst g₀.val F₀, by rw [((substitution2 n _ F₀).2.2.2.2.2.1 _ _).1, eg, e₀], (substitution2 n _ F₀).2.2.2.2.1 g₀ s₀⟩
  have hSubstEq : subst (g' * g).val F = subst g.val (map j F') := by rw [e, (substitution2 n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := valuation_eq_one_iff_mem_and_inv_mem.1 hFormula
  obtain ⟨scaleWitness, hScaledLe, hTagCapacity⟩ := valuation_eq_one_iff_mem_and_inv_mem.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (subst g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [hSubstEq]; exact s2, by rw [hSubstEq]; exact valuation_eq_one_iff_mem_and_inv_mem.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((gi n d ε L O _ h1 (hValD O o)).1 ⟨F₀, e₀, s₀⟩).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset hScaledLe hTagCapacity)),
    fun O' o' m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, rho_inv_mul_rho⟩, hBound2_2, hMul2⟩, hStep, hKeyAux⟩ := m
  rw [hSubstEq]
  obtain ⟨q, z, hOneLeZ2, topGram⟩ := hLogNonneg12 (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(gi n d ε L O' _ h2 (hValD O' o')).2 ⟨rho_inv_mul_rho, l, valuation_eq_one_iff_mem_and_inv_mem.2 ⟨scaleWitness, hKeyAux⟩⟩, q, z, hOneLeZ2, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl n k L O' _ g I ⟨fun a b => ⟨hBound2_2 (a, b), hMul2 (a, b)⟩, s2, valuation_eq_one_iff_mem_and_inv_mem.2 ⟨a0, hStep⟩⟩ m1).1 α
  exact (topGram c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem finite_log_reduction_charts : EliminationExists → SubstitutionLaws → GoodReductionCriterion → NormalizedFrameExists → FrameDerivationRigidity → ValuationCompactness → FiniteLogReductionCharts := by
  intro el substitution2 gi frameExists2 sl hAux n d k K _ _ _ _ F 𝒯 d3 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ PotentialGoodReduction (O.comap (algebraMap K _)) F} =>
    ValuationUnitLemmas.one2 el substitution2 gi frameExists2 sl (algebraMap K (AlgebraicClosure K)) d3 (hF.map _) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := exists_uniform_finite_cover f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine hAux _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end SmoothHypersurfaces2
