/- Reading edition
Constructs a surjective contraction of number field primes and combines valuation and log
norm scaling with a degree bound on ramification and inertia products.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.HeightAndValuationDescent.PrimeContraction
open Finset NumberField IsDedekindDomain Module
open scoped Classical

variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]

def contractPrime (q : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') where
  asIdeal := q.asIdeal.under (𝓞 K')
  isPrime := inferInstance
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K') q.ne_bot

omit [NumberField K] [NumberField K'] in
theorem liesOver_contracted_prime (q : HeightOneSpectrum (𝓞 K)) : q.asIdeal.LiesOver (contractPrime K' K q).asIdeal := ⟨rfl⟩

attribute [local instance] liesOver_contracted_prime

theorem valuation_order_algebraMap (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    valuationOrder2 q (algebraMap K' K x) = (q.asIdeal.ramificationIdx (𝓞 K') : ℤ) * valuationOrder2 (contractPrime K' K q) x := by
  rw [valuationOrder2, valuationOrder2, ← HeightOneSpectrum.valuation_liesOver K (contractPrime K' K q) q x, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx (contractPrime K' K q).asIdeal q.asIdeal (contractPrime K' K q).ne_bot,
    nsmul_eq_mul]
  ring

theorem logNorm_eq_inertiaDeg_mul (q : HeightOneSpectrum (𝓞 K)) :
    logNorm2 q = (q.asIdeal.inertiaDeg (𝓞 K') : ℝ) * logNorm2 (contractPrime K' K q) := by
  rw [logNorm2, logNorm2, ← Ideal.absNorm_pow_inertiaDeg (contractPrime K' K q).asIdeal q.asIdeal, Nat.cast_pow,
    Real.log_pow]

omit [NumberField K] in
theorem prime_contraction_surjective (p : HeightOneSpectrum (𝓞 K')) : ∃ q, contractPrime K' K q = p := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p.asIdeal
  have hQNeBot : Q ≠ ⊥ := by
    rintro rfl
    exact p.ne_bot (by rw [hQp.over, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective _ _)])
  exact ⟨⟨Q, hQ.isPrime, hQNeBot⟩, HeightOneSpectrum.ext hQp.over.symm⟩

theorem sum_ramification_inertia_le_finrank (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q ∈ T, contractPrime K' K q = p) :
    ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') ≤ finrank K' K := by
  set g : Ideal (𝓞 K) → ℕ := fun I => I.ramificationIdx (𝓞 K') * I.inertiaDeg (𝓞 K')
  have hinj : Set.InjOn (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) T :=
    fun a _ b _ h => HeightOneSpectrum.ext h
  have hsub : T.image (fun q => q.asIdeal) ⊆ (p.asIdeal.primesOver (𝓞 K)).toFinset := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI
    rw [Set.mem_toFinset]
    refine ⟨q.isPrime, ⟨?_⟩⟩
    rw [← hT q hq]
    rfl
  have hDegree : ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I = finrank K' K := by
    rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
      ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
    exact Finset.sum_subtype _ (fun _ => Set.mem_toFinset) g
  calc ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K')
      = ∑ I ∈ T.image (fun q => q.asIdeal), g I := (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = finrank K' K := hDegree

theorem exists_prime_contraction_data : ∃ (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K'))
    (e f : HeightOneSpectrum (𝓞 K) → ℕ), (∀ q, 0 < e q) ∧ (∀ q, 0 < f q) ∧
    (∀ q (x : K'), valuationOrder2 q (algebraMap K' K x) = e q * valuationOrder2 (u q) x) ∧
    (∀ q, logNorm2 q = f q * logNorm2 (u q)) ∧ (∀ p, ∃ q, u q = p) ∧
    ∀ p (T : Finset (HeightOneSpectrum (𝓞 K))), (∀ q ∈ T, u q = p) →
      ∑ q ∈ T, e q * f q ≤ finrank K' K :=
  ⟨contractPrime K' K, fun q => q.asIdeal.ramificationIdx (𝓞 K'), fun q => q.asIdeal.inertiaDeg (𝓞 K'),
    fun q => Ideal.ramificationIdx_pos q.asIdeal (𝓞 K'), fun q => Ideal.inertiaDeg_pos q.asIdeal (𝓞 K'),
    valuation_order_algebraMap K' K, logNorm_eq_inertiaDeg_mul K' K, prime_contraction_surjective K' K,
        sum_ramification_inertia_le_finrank K' K⟩

end ArithmeticResults.SumProduct2.HeightAndValuationDescent.PrimeContraction
