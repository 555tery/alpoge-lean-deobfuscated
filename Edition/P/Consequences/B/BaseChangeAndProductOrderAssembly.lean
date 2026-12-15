/- Reading edition
Combines several conditional estimates for a Weierstrass curve over a Galois extension
using additivity of vanishing orders and compatibility of j with base change.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField Module WeierstrassCurve Finset

section ValuationPowerRelation

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private lemma projective_vanishing_order_mul3 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder w (x * y) = projectiveVanishingOrder w x + projectiveVanishingOrder w y := by
  simp only [projectiveVanishingOrder, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma projective_vanishing_order_pow2 (x : K) (n : ℕ) : projectiveVanishingOrder w (x ^ n) = n * projectiveVanishingOrder w x := by
  simp [projectiveVanishingOrder, WithZero.log_pow]

private lemma projectiveVanishingOrder_prod {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    projectiveVanishingOrder w (∏ i ∈ s, f i) = ∑ i ∈ s, projectiveVanishingOrder w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [projectiveVanishingOrder]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, projective_vanishing_order_mul3 w (hf a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

end ValuationPowerRelation

private lemma j_inv_base_change {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (W : WeierstrassCurve F) : jInv2 (W.baseChange L) = algebraMap F L (jInv2 W) := by
  simp [jInv2, baseChange, map_c₄, map_Δ]

theorem local_result_of_base_change_estimates : ProductInputsImplyPoleAlternative := by
  classical
  intro hEval3 hAuxBound17 hGammaExists hLocal8 hTorsionProd F _ _ W p L hΔ hp hp3 hfin hGalois2 hpL hL v hWitness
  have := Fact.mk hp
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨w, e, he, hValEq, hdvd⟩ := hAuxBound17 F L v
  obtain ⟨E, ⟨hEInj, -⟩, hProdBound⟩ := hTorsionProd F W p hΔ hp3
  have hdesc (u : Fin 2 → ZMod p) :
      ∃ T : (W.baseChange L).toAffine.Point, Affine.Point.map (W' := W) L.val T = E u := by
    refine hGammaExists F W L (E u) fun σ hσ => hL σ hσ _ ?_
    rw [← map_nsmul]
    convert map_zero E
    ext i
    simp
  choose T hT using hdesc
  have hDeltaMapNe : (W.baseChange L).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have horder (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (T u) = p := by
    rw [← addOrderOf_injective _ (Affine.Point.map_injective (W' := W) L.val), hT,
      addOrderOf_injective E hEInj]
    exact addOrderOf_eq_prime (by ext i; simp) hu
  have hloc (u : Fin 2 → ZMod p) (hu : u ≠ 0) :=
    hLocal8 L (W.baseChange L) p (T u) hDeltaMapNe hp hp3 (by convert horder u hu)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 → ZMod p) → L, ∀ u, ρ u = normalizedTorsionProduct (W.baseChange L) p (T u) :=
    ⟨_, fun _ => rfl⟩
  have hRhoProd : (p : L) ^ (12 * (p - 1)) * ∏ u ∈ univ.erase 0, ρ u = 1 := by
    apply L.val.toRingHom.injective
    have hE (u : Fin 2 → ZMod p) : normalizedTorsionProduct _ p (E u) = L.val (ρ u) := by
      rw [hρ, ← hT]
      exact hEval3 _ _ _ W L.val p (T u)
    simpa [hE, map_prod] using hProdBound
  have hRhoPos (u : Fin 2 → ZMod p) (hu : u ∈ univ.erase 0) : ρ u ≠ 0 :=
    hρ u ▸ (hloc u (ne_of_mem_erase hu)).1
  have hsum : 12 * ((p : ℤ) - 1) * (e * projectiveVanishingOrder v (p : F)) +
      ∑ u ∈ univ.erase 0, projectiveVanishingOrder w (ρ u) = 0 := by
    have := congrArg (projectiveVanishingOrder w) hRhoProd
    have hAux3 : projectiveVanishingOrder w (p : L) = e * projectiveVanishingOrder v (p : F) := by
      rw [← hValEq, map_natCast]
    rw [projective_vanishing_order_mul3 w (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) (prod_ne_zero_iff.2 hRhoPos),
      projective_vanishing_order_pow2, projectiveVanishingOrder_prod w _ _ hRhoPos, hAux3] at this
    simpa [Nat.cast_sub hp.one_le, projectiveVanishingOrder] using this
  have hj : projectiveVanishingOrder w (jInv2 (W.baseChange L)) = e * projectiveVanishingOrder v (jInv2 W) := by
    rw [j_inv_base_change, hValEq]
  have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpe : ¬ (p : ℤ) ∣ e := fun h => hpL ((Int.natCast_dvd_natCast.mp h).trans (hdvd hGalois2))
  have hpp : ¬ (p : ℤ) ∣ p - 1 := fun h =>
    hpPrimeInt.not_dvd_one (by simpa using dvd_sub (dvd_refl (p : ℤ)) h)
  have hValAux3 : projectiveVanishingOrder w (jInv2 (W.baseChange L)) < 0 := by
    rw [hj]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast he) hWitness
  by_cases hUpper : ∃ u ∈ univ.erase 0, ¬ projectiveVanishingOrder w (ρ u) ≤ (p - 1) * (e * projectiveVanishingOrder v (jInv2 W))
  · obtain ⟨u, hu, hlt⟩ := hUpper
    have h := ((hloc u (ne_of_mem_erase hu)).2 w).2 hValAux3
    rw [← hρ, hj] at h
    have hDivEq2 : (p : ℤ) ∣ (p - 1) * (e * projectiveVanishingOrder v (jInv2 W)) :=
      ⟨-projectiveVanishingOrder w (ρ u), by linarith [h.resolve_left hlt]⟩
    left
    rcases hpPrimeInt.dvd_or_dvd hDivEq2 with h1 | h2
    · exact absurd h1 hpp
    · exact (hpPrimeInt.dvd_or_dvd h2).resolve_left hpe
  · push Not at hUpper
    right
    have hcard : ((univ.erase (0 : Fin 2 → ZMod p)).card : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      ring
    have hle := sum_le_card_nsmul _ _ _ hUpper
    rw [nsmul_eq_mul, hcard] at hle
    have hc : 0 < ((p : ℤ) - 1) * e := by
      have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      exact mul_pos (by linarith) (by exact_mod_cast he)
    refine le_of_mul_le_mul_left ?_ hc
    linear_combination hle - hsum

end ArithmeticResults
