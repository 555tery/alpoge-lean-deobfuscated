/- Reading edition
Uses ramification and inertia to obtain a dichotomy for odd discriminant primes, including
an automorphism moving the generator while acting trivially modulo a prime.
-/

import Mathlib
import P.AdditionalResults.L.LegendreArithmeticReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open NumberField IsDedekindDomain

namespace CyclicIsogenyBounds.F.DiscriminantInertia

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ramification_idx_one_of_inertia_fixed (hFirstFamily : IntermediateField ℚ L)
    (P : Ideal (𝓞 hFirstFamily)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P]
    (h : ∀ τ ∈ Ideal.inertia Gal(L/ℚ) Q, ∀ x ∈ hFirstFamily, τ x = x) :
    P.ramificationIdx ℤ = 1 := by
  let H := _root_.fixingSubgroup Gal(L/ℚ) (hFirstFamily : Set L)
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have : IsGaloisGroup H (𝓞 hFirstFamily) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 hFirstFamily) (𝓞 L) hFirstFamily L
  have hle : Ideal.inertia Gal(L/ℚ) Q ≤ H := fun τ hτ =>
    (mem_fixingSubgroup_iff _).2 (fun y hy => h τ hτ y hy)
  have : PerfectField (Q.under ℤ).ResidueField := inferInstance
  have : PerfectField P.ResidueField := inferInstance
  have e1 : Nat.card (Ideal.inertia Gal(L/ℚ) Q) = Q.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Q.under ℤ) Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under ℤ) Q Gal(L/ℚ)]
  have e2 : Nat.card (Ideal.inertia H Q) = Q.ramificationIdx (𝓞 hFirstFamily) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn P Q, Ideal.ramificationIdxIn_eq_ramificationIdx P Q H]
  have hInertiaCard : Nat.card (Ideal.inertia H Q) = Nat.card (Ideal.inertia Gal(L/ℚ) Q) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have ht := Ideal.ramificationIdx_tower (R := ℤ) P Q
  have hpos : 0 < Q.ramificationIdx (𝓞 hFirstFamily) := Ideal.ramificationIdx_pos Q (𝓞 hFirstFamily)
  rw [← e1, ← hInertiaCard, e2] at ht
  have := ht
  nlinarith [Ideal.ramificationIdx_pos P ℤ]


theorem exists_inertia_moving_of_dvd_discr (μ : L) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ discr (IntermediateField.adjoin ℚ {μ})) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (p : 𝓞 L) ∈ Q ∧
      ∃ τ ∈ Ideal.inertia Gal(L/ℚ) Q, τ μ ≠ μ := by
  set hFirstFamily := IntermediateField.adjoin ℚ {μ}
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hnot : ¬ ∀ (P : Ideal (𝓞 hFirstFamily)) (_ : P.IsPrime), ((p : ℤ) : 𝓞 hFirstFamily) ∈ P →
      Algebra.IsUnramifiedAt ℤ P := fun hNotDvd => (not_dvd_discr_iff_forall_mem hFirstFamily (𝓞 hFirstFamily) hp').2 hNotDvd hd
  simp only [not_forall] at hnot
  obtain ⟨P, hPp, hpP, hPSpec⟩ := hnot
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    have : ((p : ℤ) : 𝓞 hFirstFamily) ≠ 0 := by
      exact_mod_cast hp.ne_zero
    exact this hpP
  have : P.IsMaximal := hPp.isMaximal hP0
  obtain ⟨Q, hMaximal13, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  refine ⟨Q, hMaximal13, ?_, ?_⟩
  · have h1 : ((p : ℤ) : 𝓞 hFirstFamily) ∈ Q.under (𝓞 hFirstFamily) := hQ.over ▸ hpP
    rw [Ideal.under, Ideal.mem_comap, map_intCast] at h1
    exact_mod_cast h1
  · by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    apply hPSpec
    rw [← Ideal.ramificationIdx_eq_one_iff]
    apply ramification_idx_one_of_inertia_fixed hFirstFamily P Q
    intro τ hτ x hx
    have hmem : μ ∈ IntermediateField.fixedField (Subgroup.zpowers τ) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hst : τ ∈ MulAction.stabilizer Gal(L/ℚ) μ := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        exact hno τ hτ
      have := (MulAction.stabilizer Gal(L/ℚ) μ).zpow_mem hst n
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    have := (IntermediateField.adjoin_simple_le_iff.2 hmem) hx
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this τ (Subgroup.mem_zpowers τ)


section Abs

variable {L : Type} [Field L] [NumberField L]

theorem adic_abs_lt_one_iff_mem (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    Core.adicAbs2 w (r : L) < 1 ↔ r ∈ w.asIdeal :=
  w.adicAbv_coe_lt_one_iff (K := L) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) r

theorem adic_abs_eq_one_iff_not_mem (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    Core.adicAbs2 w (r : L) = 1 ↔ r ∉ w.asIdeal :=
  w.adicAbv_coe_eq_one_iff (K := L) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) r

theorem adic_abs_le_one_iff_valuation (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Core.adicAbs2 w x ≤ 1 ↔ w.valuation L x ≤ 1 := by
  rw [Core.adicAbs2, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem adic_abs_mul (w : HeightOneSpectrum (𝓞 L)) (x y : L) :
    Core.adicAbs2 w (x * y) = Core.adicAbs2 w x * Core.adicAbs2 w y := map_mul _ _ _

theorem inertia_sub_adic_abs_lt_one (w : HeightOneSpectrum (𝓞 L)) (σ : Gal(L/ℚ))
    (hσ : σ ∈ Ideal.inertia Gal(L/ℚ) w.asIdeal) (a : L) (ha : Core.adicAbs2 w a ≤ 1) :
    Core.adicAbs2 w (σ a - a) < 1 := by
  have hValLeOne : w.valuation L a ≤ 1 := (adic_abs_le_one_iff_valuation w a).1 ha
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (v := w) (x := a) hValLeOne
  have hSigmaSub : ∀ x : 𝓞 L, σ • x - x ∈ w.asIdeal := hσ
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hSigmaDNotMem : σ • (d : 𝓞 L) ∉ w.asIdeal := by
    intro h
    apply hd
    have := w.asIdeal.sub_mem h (hSigmaSub d)
    simpa using this
  have hnum : (σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) ∈ w.asIdeal := by
    have e : (σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) =
        (σ • n - n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L) - d) := by ring
    rw [e]
    exact w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ (hSigmaSub n)) (w.asIdeal.mul_mem_left _ (hSigmaSub d))
  have hAD : a * ((d : 𝓞 L) : L) = ((n : 𝓞 L) : L) := hnd
  have hsnd : σ a * σ ((d : 𝓞 L) : L) = σ ((n : 𝓞 L) : L) := by
    rw [← map_mul, hAD]
  have key : (σ a - a) * (((σ • (d : 𝓞 L) : 𝓞 L) : L) * ((d : 𝓞 L) : L)) =
      (((σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) : 𝓞 L) : L) := by
    push_cast
    simp only [AlgEquiv.smul_def]
    linear_combination ((d : 𝓞 L) : L) * hsnd - σ ((d : 𝓞 L) : L) * hAD
  have h1 := congrArg (Core.adicAbs2 w) key
  rw [adic_abs_mul, adic_abs_mul, (adic_abs_eq_one_iff_not_mem w _).2 hSigmaDNotMem, (adic_abs_eq_one_iff_not_mem w _).2 hd,
    mul_one, mul_one] at h1
  rw [h1]
  exact (adic_abs_lt_one_iff_mem w _).2 hnum

end Abs

theorem dvd_discr_adjoin_of_embedding {E : Type} [Field E] [NumberField E] (lam : E) {L : Type} [Field L]
    [NumberField L] (ι : E →+* L) (p : ℤ) (h : p ∣ discr (ratAdjoin lam)) :
    p ∣ discr (IntermediateField.adjoin ℚ {ι lam}) := by
  have heq : IntermediateField.map ι.toRatAlgHom (ratAdjoin lam) = IntermediateField.adjoin ℚ {ι lam} := by
    rw [ratAdjoin, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have e : ratAdjoin lam ≃ₐ[ℚ] IntermediateField.adjoin ℚ {ι lam} :=
    ((ratAdjoin lam).equivMap ι.toRatAlgHom).trans (IntermediateField.equivOfEq heq)
  rwa [← discr_eq_discr_of_algEquiv _ e]

end CyclicIsogenyBounds.F.DiscriminantInertia

namespace CyclicIsogenyBounds.F

open NumberField IsDedekindDomain

theorem galois_discriminant_prime_dichotomy : GaloisDiscriminantPrimeDichotomy := by
  intro E _ _ lam L _ _ _ ι p hp hp2 hdvd
  have hd' := DiscriminantInertia.dvd_discr_adjoin_of_embedding lam ι (p : ℤ) hdvd
  by_cases h1 : ∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
      (Core.adicAbs2 v (ι lam) ≠ 1 ∨ Core.adicAbs2 v (1 - ι lam) ≠ 1)
  · exact Or.inl h1
  right
  simp only [not_exists, not_and, not_or, not_not] at h1
  obtain ⟨Q, hMaximal13, hpQ, τ, hτ, hTauSpec⟩ := DiscriminantInertia.exists_inertia_moving_of_dvd_discr (ι lam) p hp hd'
  have hp0 : (p : 𝓞 L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hQNeBot : Q ≠ ⊥ := fun h => hp0 (by rw [h, Ideal.mem_bot] at hpQ; exact hpQ)
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hMaximal13.isPrime, hQNeBot⟩
  have h2 : Core.adicAbs2 w (2 : L) = 1 := by
    have e2 : ((2 : 𝓞 L) : L) = (2 : L) := rfl
    rw [← e2, DiscriminantInertia.adic_abs_eq_one_iff_not_mem]
    intro hMem
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hpk : ((p : ℕ) : 𝓞 L) = 2 * (k : 𝓞 L) + 1 := by rw [hk]; push_cast; ring
    have hOneMem : (1 : 𝓞 L) ∈ Q := by
      have := Q.sub_mem hpQ (Q.mul_mem_right (k : 𝓞 L) hMem)
      rwa [hpk, add_sub_cancel_left] at this
    exact hMaximal13.ne_top ((Ideal.eq_top_iff_one Q).2 hOneMem)
  refine ⟨τ.toRingEquiv, hTauSpec, w, hpQ, ⟨h2, (h1 w hpQ).1, (h1 w hpQ).2, ?_⟩, fun a ha => ?_⟩
  · exact DiscriminantInertia.inertia_sub_adic_abs_lt_one w τ hτ (ι lam) (h1 w hpQ).1.le
  · exact DiscriminantInertia.inertia_sub_adic_abs_lt_one w τ hτ a ha

end CyclicIsogenyBounds.F
