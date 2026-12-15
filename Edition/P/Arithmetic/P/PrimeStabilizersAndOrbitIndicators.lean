/- Reading edition
Uses conjugate prime ideals and their powers to establish valuation invariance under prime
stabilizers and construct rational approximations to orbit indicators by coefficient
descent.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

section
variable {L : Type} [Field L] [NumberField L]

def conjugatePrimeIdeal (w : pairConsistencyIndicator L) (γ : L ≃ₐ[ℚ] L) : Ideal (𝓞 L) :=
  w.asIdeal.comap (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L)

theorem mem_conjugatePrimeIdeal_iff {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} {x : 𝓞 L} :
    x ∈ conjugatePrimeIdeal w γ ↔ RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal := Iff.rfl

theorem map_mem_pow_of_mem_conjugate_pow {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} {n : ℕ} {x : 𝓞 L}
    (hx : x ∈ conjugatePrimeIdeal w γ ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  Ideal.mem_comap.mp (Ideal.le_comap_pow (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L) n hx)

theorem mapAlgEquiv_apply_symm (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ.symm x) = x :=
  RingOfIntegers.ext (γ.apply_symm_apply (x : L))

theorem mapAlgEquiv_symm_apply (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ.symm (RingOfIntegers.mapAlgEquiv γ x) = x :=
  RingOfIntegers.ext (γ.symm_apply_apply (x : L))

theorem prime_conjugatePrimeIdeal (w : pairConsistencyIndicator L) (γ : L ≃ₐ[ℚ] L) : Prime (conjugatePrimeIdeal w γ) := by
  haveI := w.isPrime
  refine Ideal.prime_of_isPrime ?_ (Ideal.comap_isPrime _ _)
  intro hbot
  obtain ⟨z, hz, hZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have h1 : RingOfIntegers.mapAlgEquiv γ.symm z ∈ conjugatePrimeIdeal w γ := by
    rw [mem_conjugatePrimeIdeal_iff, mapAlgEquiv_apply_symm]; exact hz
  rw [hbot, Ideal.mem_bot] at h1
  apply hZero
  rw [← mapAlgEquiv_apply_symm γ z, h1, map_zero]

theorem map_mem_pow_of_stabilizes_prime {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (h : conjugatePrimeIdeal w γ = w.asIdeal)
    {n : ℕ} {x : 𝓞 L} (hx : x ∈ w.asIdeal ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  map_mem_pow_of_mem_conjugate_pow (by rw [h]; exact hx)

theorem symm_stabilizes_prime {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (h : conjugatePrimeIdeal w γ = w.asIdeal) :
    conjugatePrimeIdeal w γ.symm = w.asIdeal := by
  ext x
  rw [mem_conjugatePrimeIdeal_iff]
  nth_rewrite 1 [← h]
  rw [mem_conjugatePrimeIdeal_iff, mapAlgEquiv_apply_symm]

theorem intValuation_le_of_mem_pow_imp (w : pairConsistencyIndicator L) {a b : 𝓞 L} (ha : a ≠ 0)
    (h : ∀ n : ℕ, a ∈ w.asIdeal ^ n → b ∈ w.asIdeal ^ n) : w.intValuation b ≤ w.intValuation a := by
  have hExp := (WithZero.exp_log (w.intValuation_ne_zero a ha)).symm
  set m := WithZero.log (w.intValuation a)
  have hm : m ≤ 0 := by
    have := w.intValuation_le_one a
    rw [hExp, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    exact this
  have hn : (-((-m).toNat : ℤ)) = m := by omega
  have hle : w.intValuation a ≤ WithZero.exp (-((-m).toNat : ℤ)) := by rw [hn, ← hExp]
  have hb := (w.intValuation_le_pow_iff_mem b _).mpr (h _ ((w.intValuation_le_pow_iff_mem a _).mp hle))
  rw [hn, ← hExp] at hb
  exact hb

theorem preserves_valuation_of_fixed_prime {w : pairConsistencyIndicator L} {γ : L ≃ₐ[ℚ] L} (h : conjugatePrimeIdeal w γ =
    w.asIdeal) : CancelsOnSteps w γ := by
  have hint : ∀ a : 𝓞 L, w.intValuation (RingOfIntegers.mapAlgEquiv γ a) = w.intValuation a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero]
    have ha' : RingOfIntegers.mapAlgEquiv γ a ≠ 0 := by
      intro h0
      apply ha
      rw [← mapAlgEquiv_symm_apply γ a, h0, map_zero]
    refine le_antisymm (intValuation_le_of_mem_pow_imp w ha fun n hn =>
      map_mem_pow_of_stabilizes_prime h hn) (intValuation_le_of_mem_pow_imp w ha' fun n hn => ?_)
    rw [← mapAlgEquiv_symm_apply γ a]
    exact map_mem_pow_of_stabilizes_prime (symm_stabilizes_prime h) hn
  intro y
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have e1 : ∀ c : 𝓞 L, γ (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L (RingOfIntegers.mapAlgEquiv γ c) :=
    fun _ => rfl
  rw [map_div₀, e1, e1, map_div₀, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
    w.valuation_of_algebraMap, w.valuation_of_algebraMap, hint, hint]

theorem exists_ideal_pow_le_valuation_bound (w : pairConsistencyIndicator L) {q : ℕ} (hq : q ≠ 0) (N : ℤ) :
    ∃ M : ℕ, ∀ x : 𝓞 L, x ∈ w.asIdeal ^ M → ValuationAtMostPow w q N (x : L) := by
  have hWitness : w.valuation L ((q : L) ^ N) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq))
  refine ⟨(WithZero.log (w.valuation L ((q : L) ^ N))).natAbs, fun x hx => ?_⟩
  unfold ValuationAtMostPow
  rw [show (x : L) = algebraMap (𝓞 L) L x from rfl, w.valuation_of_algebraMap,
    ← WithZero.exp_log hWitness]
  refine ((w.intValuation_le_pow_iff_mem x _).mpr hx).trans (WithZero.exp_le_exp.mpr ?_)
  rcases Int.natAbs_eq (WithZero.log (w.valuation L ((q : L) ^ N))) with h | h <;> omega

theorem prod_sub_one_mem_ideal2 {R κ : Type} [CommRing R] (I : Ideal R) (s : Finset κ) (f : κ → R)
    (h : ∀ k ∈ s, f k - 1 ∈ I) : (∏ k ∈ s, f k) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_one]
  exact Finset.prod_eq_one fun k hk => by rw [Ideal.Quotient.eq.mpr (h k hk), map_one]

end

theorem orbit_indicator_from_descent : indicatorApproximationFromDescent := by
  intro hI L _ _ _ ι _ Φ w q N hq
  classical
  obtain ⟨M, hM⟩ := exists_ideal_pow_le_valuation_bound w hq.1.ne_zero (N : ℤ)
  let Good : (L ≃ₐ[ℚ] L) → Prop := fun γ => ∃ d : L ≃ₐ[ℚ] L, CancelsOnSteps w d ∧ d (Φ.ρ Φ.i₀) = γ (Φ.ρ Φ.i₀)
  have hAgreement : ∀ γ γ', conjugatePrimeIdeal w γ' = conjugatePrimeIdeal w γ → Good γ' → Good γ := by
    rintro γ γ' hP ⟨d, hd, hRho5⟩
    have hδ : conjugatePrimeIdeal w (γ'.symm.trans γ) = w.asIdeal := by
      ext x
      have e1 : RingOfIntegers.mapAlgEquiv (γ'.symm.trans γ) x =
          RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ'.symm x) := RingOfIntegers.ext rfl
      rw [mem_conjugatePrimeIdeal_iff, e1, ← mem_conjugatePrimeIdeal_iff, ← hP, mem_conjugatePrimeIdeal_iff, mapAlgEquiv_apply_symm]
    have hk := preserves_valuation_of_fixed_prime hδ
    refine ⟨d.trans (γ'.symm.trans γ), fun y => ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, hk, hd]
    · rw [AlgEquiv.trans_apply, hRho5, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  let S : Finset (Ideal (𝓞 L)) := Finset.univ.image (conjugatePrimeIdeal w)
  have hPrime14 : ∀ P ∈ S, Prime (id P) := by
    intro P hP
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hP
    exact prime_conjugatePrimeIdeal w γ
  obtain ⟨e, he⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => M) hPrime14
    (fun _ _ _ _ h => h) (fun P => if ∃ γ, Good γ ∧ conjugatePrimeIdeal w γ = P.1 then 1 else 0)
  have hmem : ∀ γ, conjugatePrimeIdeal w γ ∈ S := fun γ => Finset.mem_image_of_mem _ (Finset.mem_univ γ)
  have hGood : ∀ γ, Good γ → RingOfIntegers.mapAlgEquiv γ e - 1 ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (conjugatePrimeIdeal w γ) (hmem γ)
    rw [if_pos ⟨γ, hγ, rfl⟩] at h1
    have h2 := map_mem_pow_of_mem_conjugate_pow h1
    rwa [map_sub, map_one] at h2
  have hBadCard : ∀ γ, ¬ Good γ → RingOfIntegers.mapAlgEquiv γ e ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (conjugatePrimeIdeal w γ) (hmem γ)
    rw [if_neg (fun ⟨γ', hγ', hP⟩ => hγ (hAgreement γ γ' hP hγ')), sub_zero] at h1
    exact map_mem_pow_of_mem_conjugate_pow h1
  let F : ι → Finset (L ≃ₐ[ℚ] L) := fun i => Finset.univ.filter fun γ => γ (Φ.ρ Φ.i₀) = Φ.ρ i
  let y : ι → L := fun i => if ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i then
    algebraMap (𝓞 L) L (∏ γ ∈ F i, RingOfIntegers.mapAlgEquiv γ e) else 0
  have hequiv : ∀ (γ' : L ≃ₐ[ℚ] L) i j, γ' (Φ.ρ i) = Φ.ρ j → γ' (y i) = y j := by
    intro γ' i j hij
    have hji : γ'⁻¹ (Φ.ρ j) = Φ.ρ i := by
      rw [← hij, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · have hj : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        obtain ⟨γ, hγ⟩ := hi
        exact ⟨γ' * γ, by rw [AlgEquiv.mul_apply, hγ, hij]⟩
      simp only [y, if_pos hi, if_pos hj, map_prod]
      refine Finset.prod_nbij' (fun γ => γ' * γ) (fun δ => γ'⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        rw [AlgEquiv.mul_apply, hγ, hij]
      · intro δ hδ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
        rw [AlgEquiv.mul_apply, hδ, hji]
      · intro γ _
        exact inv_mul_cancel_left γ' γ
      · intro δ _
        exact mul_inv_cancel_left γ' δ
      · intro γ _
        rfl
    · have hj : ¬ ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        rintro ⟨δ, hδ⟩
        exact hi ⟨γ'⁻¹ * δ, by rw [AlgEquiv.mul_apply, hδ, hji]⟩
      simp only [y, if_neg hi, if_neg hj, map_zero]
  obtain ⟨a, hdeg, ha⟩ := hI L ι Φ y hequiv
  refine ⟨a, hdeg, fun i => ⟨fun hApproxDist => ?_, fun hIdentity => ?_⟩⟩
  · obtain ⟨d, hd, hdi⟩ := hApproxDist
    have hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i := ⟨d, hdi⟩
    rw [ha i]
    simp only [y, if_pos hi]
    rw [← map_one (algebraMap (𝓞 L) L), ← map_sub]
    refine hM _ (prod_sub_one_mem_ideal2 _ _ _ fun γ hγ => hGood γ ⟨d, hd, ?_⟩)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [hdi, hγ]
  · rw [ha i]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · simp only [y, if_pos hi]
      refine hM _ ?_
      obtain ⟨γ, hγ⟩ := hi
      have hMemF2 : γ ∈ F i := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hγ
      rw [← Finset.mul_prod_erase _ _ hMemF2]
      exact Ideal.mul_mem_right _ _ (hBadCard γ fun ⟨d, hd, hdTrans⟩ => hIdentity ⟨d, hd, hdTrans.trans hγ⟩)
    · simp only [y, if_neg hi]
      unfold ValuationAtMostPow
      rw [map_zero]
      exact zero_le'

end ArithmeticCore.UniformSelection.Loc
