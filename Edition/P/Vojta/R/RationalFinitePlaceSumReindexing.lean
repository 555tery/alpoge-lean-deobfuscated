/- Reading edition
Uses an equivalence between primes and rational finite places to establish finite support
and reindex sums over finite places.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Assumptions2
open NumberField

private lemma finite_primes_place_norm_ne_one (primeDivisors : RationalFinitePlacePrimeEquivalence) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | placeNorm (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := primeDivisors
  have h : (Function.mulSupport fun w : FinitePlace ℚ => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hLevelSet : {q : Nat.Primes | placeNorm (some q) x ≠ 1} = e.symm ⁻¹' Function.mulSupport fun w : FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [hLevelSet]
  exact h.preimage e.symm.injective.injOn

theorem place_sum_of_prime_equivalence : PlaceLogJacobianSumReduction := by
  classical
  intro primeDivisors B τ _ _ j u hu b
  obtain ⟨e, he⟩ := primeDivisors
  have hfin : (Function.support fun q : Nat.Primes =>
      Real.log (placeNorm (some q) (j (b (some q)))) - (some q).elim 0 fun q =>
        if ∃ k, placeNorm (some q) (u (b (some q)) k) ≠ 1 then Real.log (q : ℕ) else 0).Finite := by
    have hS : ∀ β : B, {q : Nat.Primes | j β ≠ 0 ∧ placeNorm (some q) (j β) ≠ 1}.Finite := fun β => by
      by_cases h0 : j β = 0
      · simp [h0]
      · exact (finite_primes_place_norm_ne_one ⟨e, he⟩ h0).subset fun q hq => hq.2
    refine (Set.finite_iUnion fun β : B => (hS β).union
      (Set.finite_iUnion fun k : τ => finite_primes_place_norm_ne_one ⟨e, he⟩ (hu β k))).subset ?_
    intro q hq
    by_contra hq'
    apply hq
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_and, not_not] at hq'
    obtain ⟨h1, h2⟩ := hq' (b (some q))
    have hlog : Real.log (placeNorm (some q) (j (b (some q)))) = 0 := by
      by_cases h0 : j (b (some q)) = 0
      · simp [h0, placeNorm]
      · rw [h1 h0, Real.log_one]
    simp [hlog, h2]
  have key := finsum_option (M := ℝ) (f := fun w : Option Nat.Primes =>
    Real.log (placeNorm w (j (b w))) - w.elim 0 fun q =>
      if ∃ k, placeNorm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0) hfin
  refine ⟨fun _ => b none, fun w => b (some (e w)), ?_⟩
  rw [key]
  unfold placeLogSum
  congr 1
  · simp [Rat.infinitePlace_apply, placeNorm]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2, Option.elim_some]

end ArithmeticCore.V.AbcCriteria.Assumptions2
