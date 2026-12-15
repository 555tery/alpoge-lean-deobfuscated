/- Reading edition
Computes finite absolute values on rational elements using ramification indices and
residue degrees, then establishes local norm estimates and the discriminant bound.
-/

import P.ExplicitBounds.L.LocalExpansionAndDiscriminantConditions
import P.ExplicitBounds.F.FinitePlaceResidueCharacteristic
import P.ExplicitBounds.R.RamificationDiscriminantSumBound

section

noncomputable section
namespace ArithBounds.RationalHeights.Elimination3.FinitePlaceDiscriminantBounds
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_nat_of_not_dvd (w : FinitePlace F) {m : ℕ} (h : ¬ IdealPrimes.residueChar w ∣ m) :
    w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [IdealPrimes.natCast_mem_iff_residue_char_dvd]
    exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'

theorem padicNorm_prime_pow (p : ℕ) [Fact p.Prime] (k : ℕ) : padicNorm p ((p : ℚ) ^ k) =
    ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]

theorem finite_place_nat_eq_padicNorm_pow (w : FinitePlace F) {f : ℕ} (hfPos : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = IdealPrimes.residueChar w ^ f) (m : ℕ) :
    w (m : F) = ((padicNorm (IdealPrimes.residueChar w) m : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have := w.maximalIdeal.isPrime
  have : Fact (IdealPrimes.residueChar w).Prime := ⟨IdealPrimes.residue_char_prime w⟩
  have he : 0 < w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.mul_pos he hfPos).ne']
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (IdealPrimes.residue_char_prime
      w).ne_one
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, finite_place_nat_of_not_dvd w hm',
    IdealPrimes.place_residue_char_eq, hf, Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ),
        padicNorm_prime_pow,
    (padicNorm.nat_eq_one_iff m').mpr hm']
  push_cast
  ring

theorem finite_place_int_eq_padicNorm_pow (w : FinitePlace F) {f : ℕ} (hfPos : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = IdealPrimes.residueChar w ^ f) (z : ℤ) :
    w (z : F) = ((padicNorm (IdealPrimes.residueChar w) z : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (IdealPrimes.residueChar w).Prime := ⟨IdealPrimes.residue_char_prime w⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using finite_place_nat_eq_padicNorm_pow w hfPos hf m
  · simpa [padicNorm.neg] using finite_place_nat_eq_padicNorm_pow w hfPos hf m

theorem finite_place_rat_eq_padicNorm_pow (w : FinitePlace F) {f : ℕ} (hfPos : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = IdealPrimes.residueChar w ^ f) (x : ℚ) :
    w (x : F) = ((padicNorm (IdealPrimes.residueChar w) x : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (IdealPrimes.residueChar w).Prime := ⟨IdealPrimes.residue_char_prime w⟩
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, finite_place_int_eq_padicNorm_pow w hfPos hf, finite_place_nat_eq_padicNorm_pow w hfPos hf,
      Rat.cast_div, div_pow]

theorem finite_place_le_inv_norm_of_lt_one (w : FinitePlace F) {x : F} (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  obtain ⟨h2, hPlaceAux⟩ := IdealPrimes.absNorm_ge_two_and_value_pow F w
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast (by omega : 1 ≤ _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    positivity
  obtain ⟨k, hk⟩ := hPlaceAux x hx
  rw [hk] at h ⊢
  have hlt : -k < 0 := by
    by_contra hc
    exact (not_le.mpr h) (one_le_zpow₀ hN (not_lt.mp hc))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hN (by omega)

end ArithBounds.RationalHeights.Elimination3.FinitePlaceDiscriminantBounds

namespace ArithBounds.RationalHeights.Elimination3
open NumberField IsDedekindDomain RationalHeights.Elimination3.FinitePlaceDiscriminantBounds

theorem finite_place_discriminant_bounds : FinitePlaceDiscriminantBounds := by
  intro F _ _
  classical
  have hex : ∀ w : FinitePlace F, ∃ f, 0 < f ∧ Ideal.absNorm w.maximalIdeal.asIdeal =
      IdealPrimes.residueChar w ^ f := by
    intro w
    have := w.maximalIdeal.isMaximal
    obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
    have hpq : IdealPrimes.residueChar w = p :=
      (Nat.prime_dvd_prime_iff_eq (IdealPrimes.residue_char_prime w) hp).mp
          ((IdealPrimes.natCast_mem_iff_residue_char_dvd w p).mp hpP)
    exact ⟨f, hf, hpq ▸ hN⟩
  choose f hfPos hf using hex
  set e : FinitePlace F → ℕ := fun w => w.maximalIdeal.asIdeal.ramificationIdx ℤ
  have he : ∀ w, 0 < e w := fun w => by
    have := w.maximalIdeal.isPrime
    exact Ideal.ramificationIdx_pos _ ℤ
  refine ⟨fun w => ⟨IdealPrimes.residueChar w, IdealPrimes.residue_char_prime w⟩, fun w => e w * f w, fun w =>
    ⟨Nat.mul_pos (he w) (hfPos w), finite_place_rat_eq_padicNorm_pow w (hfPos w) (hf w), ?_, fun x hx =>
        finite_place_le_inv_norm_of_lt_one w hx⟩, fun S => ?_⟩
  · rw [hf w]
    exact Nat.pow_le_pow_right (IdealPrimes.residue_char_prime w).pos (Nat.le_mul_of_pos_left _ (he w))
  ·
    have hdvd : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ^ (e w - 1) ∣ differentIdeal ℤ
        (𝓞 F) := by
      intro w
      have hq := IdealPrimes.residue_char_prime w
      have : (Ideal.span {((IdealPrimes.residueChar w : ℕ) : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
      refine pow_sub_one_dvd_differentIdeal (p := Ideal.span {((IdealPrimes.residueChar w : ℕ) : ℤ)}) ℤ
        w.maximalIdeal.asIdeal _ (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h := pow_multiplicity_dvd w.maximalIdeal.asIdeal
          (Ideal.span {((IdealPrimes.residueChar w : ℕ) : 𝓞 F)})
      rwa [IdealPrimes.multiplicity_residue_char_eq_ramificationIdx] at h
    have hsum := Construction6.sum_mul_log_norm_le_log_abs_discr S (fun w => w.maximalIdeal) (fun w => e w - 1)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => Construction6.isCoprime_pow_of_ne2
        (fun h => hab (FinitePlace.maximalIdeal_injective h)) _ _) fun w _ => hdvd w)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) hsum
    have he1 : 1 ≤ e w := he w
    rw [hf w]
    push_cast [Nat.cast_sub he1]
    rw [Real.log_pow]
    ring

end ArithBounds.RationalHeights.Elimination3
