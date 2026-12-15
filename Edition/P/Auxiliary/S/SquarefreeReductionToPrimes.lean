/- Reading edition
Shows for squarefree depth sequences that logarithmically weighted local distances are
dominated by a single prime factor, yielding prime sequences whose projected distances
bound the composite ones.
-/

module

public import P.Auxiliary.C.ConeLimitPairingBasics

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace FinitePlace2

theorem mem_primeSupport_iff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ supportFunction m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem primeSupport_prime (ℓ : Nat.Primes) : supportFunction ℓ = {ℓ} := by
  ext pointPairs
  rw [mem_primeSupport_iff, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem sum_log_primeSupport {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ supportFunction m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem squarefree_prod_primes {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : GrowthScale} (S : FinitePlace2 R)

abbrev scaledLocalProj (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.LocalSequence :=
  fun i ℓ => (S.A.pl ℓ).nu2 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_weightedDist {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) {x z : S.X} {y y'} (hy : S.DegreeCompatible y x.1)
    (hy' : S.DegreeCompatible y' z.1) : Tendsto (S.weightedDistSq u (S.scaledLocalProj u y) (S.scaledLocalProj u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.stageFactor (.fin u)).ν x) ((S.stageFactor (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finite_stage_factor_spec h).nu_family_spec x y hy
  obtain ⟨b', e'⟩ := (S.finite_stage_factor_spec h).nu_family_spec z y' hy'
  rw [e, e']
  exact (S.finite_stage_factor_spec h).tendsto_dist_sq _ _ b b'

theorem weightedDist_squarefree {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.weightedDistSq u (S.scaledLocalProj u y) (S.scaledLocalProj u y') i =
      (∑ ℓ ∈ supportFunction (u i), Real.log ℓ * dist ((S.A.pl ℓ).nu2 (y i)) ((S.A.pl ℓ).nu2 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [weightedDistSq]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [scaledLocalProj, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (mem_primeSupport_iff.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem weightedDist_le_maxPrime {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {selectedPrime : Nat.Primes} (hP : P i = selectedPrime) (hMaxDist : ∀ ℓ ∈ supportFunction (u i),
      dist ((S.A.pl ℓ).nu2 (y i)) ((S.A.pl ℓ).nu2 (y' i)) ≤ dist ((S.A.pl selectedPrime).nu2 (y i)) ((S.A.pl selectedPrime).nu2 (y' i))) :
    S.weightedDistSq u (S.scaledLocalProj u y) (S.scaledLocalProj u y') i ≤ S.weightedDistSq P (S.scaledLocalProj P y)
        (S.scaledLocalProj P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log selectedPrime := Real.log_pos (by exact_mod_cast selectedPrime.2.one_lt)
  rw [S.weightedDist_squarefree h, S.weightedDist_squarefree (hP ▸ selectedPrime.2.squarefree), hP,
      primeSupport_prime, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_log_primeSupport h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hMaxDist ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem withinBounds_prime_selection {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ supportFunction (u i)) : (Place2.fin fun i => (ℓ i : ℕ)).withinBounds R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [Place2.u, constantLift, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (mem_primeSupport_iff.1 mem)

theorem exists_prime_dist_ge {u : ℕ → ℕ} (h : (Place2.fin u).withinBounds R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.stageFactor (.fin u)).ν x) ((S.stageFactor (.fin u)).ν z) ≤
        dist ((S.stageFactor (.fin P)).ν x) ((S.stageFactor (.fin P)).ν z) := by
  have pick : ∀ i, ∃ selectedPrime : Nat.Primes, 2 ≤ u i → selectedPrime ∈ supportFunction (u i) ∧ ∀ ℓ ∈ supportFunction (u i),
      dist ((S.A.pl ℓ).nu2 (S.rep x i)) ((S.A.pl ℓ).nu2 (S.rep z i)) ≤
        dist ((S.A.pl selectedPrime).nu2 (S.rep x i)) ((S.A.pl selectedPrime).nu2 (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨selectedPrime, h₀⟩ := (supportFunction (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).nu2 (S.rep x i)) ((S.A.pl ℓ).nu2 (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, mem_primeSupport_iff.2 hp⟩
      exact ⟨selectedPrime, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ supportFunction (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => mem_primeSupport_iff.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendsto_weightedDist h (S.rep_spec2 x) (S.rep_spec2 z))
    (S.tendsto_weightedDist (withinBounds_prime_selection h mem) (S.rep_spec2 x) (S.rep_spec2 z)) ?_)
  exact h.1.mono fun i hi => S.weightedDist_le_maxPrime (sq i) hi rfl (hℓ i hi).2

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
