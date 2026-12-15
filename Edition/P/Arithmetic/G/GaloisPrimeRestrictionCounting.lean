/- Reading edition
Relates restriction of valuations to contraction of prime ideals and counts Galois
automorphisms inducing a prescribed prime using orbit and stabilizer cardinalities.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain
open scoped Pointwise

theorem card_smul_mem_eq_ncard_mul_card_stabilizer {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X)
    (Y : Set X) (hY : Y.Finite) (hSubsetOrbit2 : Y ⊆ MulAction.orbit G x) :
    Nat.card {g : G // g • x ∈ Y} = Y.ncard * Nat.card {h : G // h • x = x} := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    Set.ncard_eq_toFinset_card Y hY,
    Finset.card_eq_sum_card_fiberwise (f := fun g => g • x) (t := hY.toFinset) (by
      intro g hg
      simpa using hg)]
  refine Finset.sum_const_nat fun y hy => ?_
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨g₀, rfl⟩ := hSubsetOrbit2 hy
  refine Finset.card_nbij' (fun g => g₀⁻¹ * g) (fun h => g₀ * h) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg.2, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh]
    exact ⟨hy, rfl⟩
  · intro g _
    simp
  · intro h _
    simp

theorem valuation_lt_one_iff_comap_eq {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (τ : F →+* L) (w : pairConsistencyIndicator L) (P : pairConsistencyIndicator F) :
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) ↔
      w.asIdeal.comap (RingOfIntegers.mapRingHom τ) = P.asIdeal := by
  constructor
  · intro h
    ext a
    rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    exact (h (a : F)).symm
  · intro h y
    let : Algebra F L := τ.toAlgebra
    have : w.asIdeal.LiesOver P.asIdeal := ⟨h.symm⟩
    have he : P.valuation F y ^ P.asIdeal.ramificationIdx' w.asIdeal = w.valuation L (τ y) :=
      HeightOneSpectrum.valuation_liesOver L P w y
    have hRamificationIdxNeZero : P.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
    rw [← he]
    constructor
    · intro hy
      exact pow_lt_one₀ zero_le hy hRamificationIdxNeZero
    · intro hy
      by_contra hc
      exact not_le.mpr hy (one_le_pow₀ (not_lt.mp hc))

theorem comap_aut_comp_eq_comap_inv_smul {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (σ : F →+* L) (g : L ≃ₐ[ℚ] L) (I : Ideal (𝓞 L)) :
    I.comap (RingOfIntegers.mapRingHom ((g : L →+* L).comp σ)) = (g⁻¹ • I).comap (RingOfIntegers.mapRingHom σ) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl

def intPrimeSpectrum (q : ℕ) (hq : q.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(q : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
  ne_bot := by simpa using hq.ne_zero

theorem lies_over_int_prime_of_mem {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : q.Prime) (v : pairConsistencyIndicator K)
    (hWitness : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal.LiesOver (intPrimeSpectrum q hq).asIdeal := by
  refine ⟨((intPrimeSpectrum q hq).isPrime.isMaximal (intPrimeSpectrum q hq).ne_bot).eq_of_le
    (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
  rw [intPrimeSpectrum, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact hWitness

theorem orbit_count_formula : GaloisPrimeMultiplicityFormula := by
  intro L F _ _ _ _ _ σ w q P hw hqAux2
  obtain ⟨hq, hqw⟩ := hw
  classical
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  set v := intPrimeSpectrum q hq with hWitness
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have hwv : w.asIdeal.LiesOver v.asIdeal := lies_over_int_prime_of_mem q hq w hqw
  have hPApply : P.asIdeal.LiesOver v.asIdeal := lies_over_int_prime_of_mem q hq P hqAux2
  set G := L ≃ₐ[ℚ] L
  set X := v.asIdeal.primesOver (𝓞 L)
  set Y := P.asIdeal.primesOver (𝓞 L)
  have hwAux2 : w.asIdeal ∈ X := ⟨inferInstance, hwv⟩
  have hOrbitMem : ∀ g : G, g • w.asIdeal ∈ X := fun g => ⟨inferInstance, inferInstance⟩
  have hValuationCardEq : Nat.card {g : G // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} =
      Nat.card {g : G // g • w.asIdeal ∈ Y} := by
    refine Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => ?_)
    refine (valuation_lt_one_iff_comap_eq ((g : L →+* L).comp σ.toRingHom) w P).trans ?_
    rw [comap_aut_comp_eq_comap_inv_smul, Equiv.inv_apply]
    have := (hOrbitMem g⁻¹).1
    constructor
    · intro h
      exact ⟨inferInstance, ⟨h.symm⟩⟩
    · rintro ⟨_, h⟩
      exact h.over.symm
  have hXSubsetOrbit : X ⊆ MulAction.orbit G w.asIdeal := by
    rintro Q ⟨_, _⟩
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q G
    exact ⟨g, hg⟩
  have hYX : Y ⊆ X := by
    rintro Q ⟨_, _⟩
    exact ⟨inferInstance, Ideal.LiesOver.trans Q P.asIdeal v.asIdeal⟩
  have hPrimesOverVFormula := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) G
  have hPrimesOverPFormula := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  have hGNonneg : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hHNonneg : Nat.card (L ≃ₐ[F] L) ≠ 0 := Nat.card_pos.ne'
  have hXBound2 : X.ncard ≠ 0 := fun h => hGNonneg (by rw [← hPrimesOverVFormula, h, zero_mul])
  have hYPow : Y.ncard ≠ 0 := fun h => hHNonneg (by rw [← hPrimesOverPFormula, h, zero_mul])
  have hDep : X.Finite := Set.finite_of_ncard_ne_zero hXBound2
  have hFinitePlus : Y.Finite := Set.finite_of_ncard_ne_zero hYPow
  have hGX : Nat.card G = X.ncard * Nat.card {h : G // h • w.asIdeal = w.asIdeal} := by
    rw [← card_smul_mem_eq_ncard_mul_card_stabilizer w.asIdeal X hDep hXSubsetOrbit]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hOrbitMem)).symm
  have hNY := card_smul_mem_eq_ncard_mul_card_stabilizer w.asIdeal Y hFinitePlus (hYX.trans hXSubsetOrbit)
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero hYPow
  obtain ⟨_, _⟩ := hQ
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P.asIdeal v.asIdeal
  have heX := Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G
  have hfX := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q G
  have heAux12 := Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[F] L)
  have hInvariant6 := Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (L ≃ₐ[F] L)
  have hEOverT := Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hTControl := Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hGH : Nat.card (L ≃ₐ[F] L) * Module.finrank ℚ F = Nat.card G := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
      Module.finrank_mul_finrank ℚ F L]
  have hCardMulFinrank : Nat.card {g : G // g • w.asIdeal ∈ Y} * Module.finrank ℚ F =
      Nat.card G * (P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) := by
    have hS : Nat.card {h : G // h • w.asIdeal = w.asIdeal} =
        v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hXBound2)
      rw [← hGX, hPrimesOverVFormula]
    rw [hNY, hS, heX, hfX, hEOverT, hTControl, ← hGH, ← hPrimesOverPFormula, heAux12, hInvariant6]
    ring
  have hValEq : ord2 P (q : F) = P.asIdeal.ramificationIdx ℤ := by
    have h1 := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hq.ne_zero) rfl,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot] at h1
    have h2 : P.valuation F (q : F) = P.intValuation (algebraMap ℤ (𝓞 F) (q : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
      simp
    rw [ord2, h2, ← h1, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have hnorm : (Ideal.absNorm P.asIdeal : ℝ) = (q : ℝ) ^ P.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := P.asIdeal)]
    simp [hWitness, intPrimeSpectrum]
  rw [hValuationCardEq, hValEq, hnorm, Real.log_pow]
  have hRealCardMulFinrank : (Nat.card {g : G // g • w.asIdeal ∈ Y} : ℝ) * Module.finrank ℚ F =
      Nat.card G * ((P.asIdeal.ramificationIdx ℤ : ℝ) * P.asIdeal.inertiaDeg ℤ) := by
    exact_mod_cast hCardMulFinrank
  push_cast
  linear_combination Real.log q * hRealCardMulFinrank

end ArithmeticCore.UniformSelection.PolyNorms
