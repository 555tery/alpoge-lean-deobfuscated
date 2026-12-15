/- Reading edition
Shows the T-unit property is monotone in the set of places and minimal vanishing subsums
survive nonzero scaling. Assembles these into a finiteness consequence for unit equations
from subspace-type hypotheses.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private lemma is_t_unit_mono {K : Type} [Field K] [NumberField K]
    {T T' : Finset (FinitePlace K)} (hT : T ⊆ T') {x : K} (hx : isUnitOutside T x) :
    isUnitOutside T' x :=
  ⟨hx.1, fun v hWitness => hx.2 v fun h => hWitness (hT h)⟩

private lemma minimal_vanishing_subsum_smul {ι K : Type} [Field K] {y z : ι → K} {I : Finset ι}
    {c : K} (hc : c ≠ 0) (hz : ∀ j ∈ I, z j = c * y j) (hy : IsMinimalVanishingSubsum y I) :
    IsMinimalVanishingSubsum z I := by
  obtain ⟨hcard, hNonzero, hsum, hsub⟩ := hy
  have hIndexJ : ∀ J ⊆ I, ∑ j ∈ J, z j = c * ∑ j ∈ J, y j := fun J hJI => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hz j (hJI hj)
  refine ⟨hcard, fun j hj => ?_, ?_, fun J hJI hJNe => ?_⟩
  · rw [hz j hj]
    exact mul_ne_zero hc (hNonzero j hj)
  · rw [hIndexJ I subset_rfl, hsum, mul_zero]
  · rw [hIndexJ J hJI.subset]
    exact mul_ne_zero hc (hsub J hJI hJNe)

private lemma finToFinsupp_div {K : Type} [Field K] {k : ℕ} (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    unitMonomial2 γ n / unitMonomial2 δ n = ∏ i, (γ i / δ i) ^ n i := by
  unfold unitMonomial2
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (div_zpow (γ i) (δ i) (n i)).symm

theorem unit_equation_finite_of_subspace : RatioFinitenessOfUnitSums := by
  classical
  intro hListSpec hfinite K _ _ r k a β I j₀ hjZero
  choose T hT using fun j : Fin r => hListSpec K (Fin k) fun i => β j i / β j₀ i
  refine (hfinite K (Finset.univ.biUnion T) r a I j₀ hjZero).subset ?_
  rintro ρ ⟨n, hMin2, rfl⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [normalizedCharacterRatios, hjZero]
  · simp [normalizedCharacterRatios, hj]
  · simp only [normalizedCharacterRatios, hj, ↓reduceIte, finToFinsupp_div]
    exact is_t_unit_mono (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)) (hT j n)
  · refine minimal_vanishing_subsum_smul (c := ((unitMonomial2 (β j₀) n)⁻¹ : Kˣ)) (Units.ne_zero _)
      (fun j hj => ?_) hMin2
    simp only [normalizedCharacterRatios, hj, ↓reduceIte, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    ring

end ArithmeticCore.Roth2.Subspace2
