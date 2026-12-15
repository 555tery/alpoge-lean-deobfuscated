/- Reading edition
Constructs a monic curve model using a shifted reciprocal parameter and a rescaled second
coordinate, controlling heights and representations of the original coordinates.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
public import P.Consequences.S.ShiftedReciprocalMonicModels
public import P.Consequences.S.ShiftedIntegralBasisExpansion

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds

namespace MonicModelReduction

section Bounds
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem degree_compatible_of_reciprocal_shift {t t₀ y : K} {e b : ℕ} {J : ℝ} (hte : t * (t₀ - algebraMap F K e) = 1)
    (hb : 1 ≤ b) (hWitness : ∀ m : ℕ, m ≤ e + 1 → ht (m : F) ≤ J) : DegreeCompatible F t y b J t₀ := by
  have h1 : (C (e : F) * X + 1 : F[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  refine ⟨(C (C (e : F) * X + 1 : F[X]) : F[X][X]), (X : F[X]), X_ne_zero,
    ⟨by rw [natDegree_C]; exact Nat.zero_le _, fun i => ?_⟩,
    by rw [natDegree_X]; exact hb, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]
    split_ifs
    · exact h1.trans hb
    · simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_add, coeff_C_mul_X, coeff_one]
      split_ifs
      · omega
      · simpa using hWitness e (by omega)
      · simpa using hWitness 1 (by omega)
      · simpa using hWitness 0 (by omega)
    · simpa using hWitness 0 (by omega)
  · rw [coeff_X]
    split_ifs
    · simpa using hWitness 1 (by omega)
    · simpa using hWitness 0 (by omega)
  · rw [eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_add, map_mul, aeval_C,
      map_one]
    linear_combination hte

private theorem degree_compatible_of_rescaled_y {t t₀ y₀ : K} {e : F} {a : F[X]} {g b : ℕ} {J : ℝ}
    (hte : t * (t₀ - algebraMap F K e) = 1) (ha : a.natDegree ≤ g) (hgb : 1 ≤ b ∧ g ≤ b)
    (hα : aeval t₀ a ≠ 0) (hWitness : ∀ m : ℕ, m ≤ 1 → ht (m : F) ≤ J)
    (hB : ∀ j, ht ((shiftedReciprocal g e a).coeff j) ≤ J) : DegreeCompatible F t (aeval t₀ a * y₀ * t ^ g) b J y₀ := by
  have hx : t * t₀ = algebraMap F K e * t + 1 := by linear_combination hte
  have hPos12 : t ≠ 0 := left_ne_zero_of_mul_eq_one hte
  have hRealization := aeval_shifted_reciprocal hx ha
  refine ⟨(X : F[X][X]), shiftedReciprocal g e a, fun h => ?_, ⟨natDegree_X_le.trans hgb.1, fun i => ?_⟩,
    (nat_degree_shifted_reciprocal_le _ ha).trans hgb.2, fun i j => ?_, hB, ?_⟩
  · rw [h, map_zero] at hRealization
    exact mul_ne_zero (pow_ne_zero _ hPos12) hα hRealization.symm
  · rw [coeff_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs
    · rw [coeff_one]
      split_ifs
      · simpa using hWitness 1 le_rfl
      · simpa using hWitness 0 (by omega)
    · simpa using hWitness 0 (by omega)
  · rw [hRealization, eval₂_X]
    ring

private theorem shifted_model_height_bounds (G : ℕ → ℕ) (hG : Good G) {P₀ : F[X][X]} {g e : ℕ}
    {H : ℝ} (hg : 1 ≤ g) (hIndexWeightEq : DegreeLe2 P₀ g) (hH : height2 P₀ ≤ H) (he : e ≤ G^[2] g) :
    height2 (monicReciprocalModel P₀ g (e : F)) ≤ G^[3] g * (1 + H) ∧
      ∀ j, ht ((shiftedReciprocal g (e : F) P₀.leadingCoeff).coeff j) ≤ G^[3] g * (1 + H) := by
  have hHNonneg : 0 ≤ H := (height_nonneg14 P₀).trans hH
  have hOneH : (0 : ℝ) ≤ 1 + H := by linarith
  set x := G^[2] g + 2 with hxDef
  have hw : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : G^[2] g = G (G g) := Function.iterate_succ_apply' G 1 g
  have hx2 : (G g + 2) ^ 2 ≤ G^[2] g := by
    rw [h2]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 (G g))
  have hxx : x ^ x ≤ G^[3] g := by
    rw [Function.iterate_succ_apply' G 2 g]; exact hG.2 _
  have hPowLe : 3 * g * g + 2 * g + 7 ≤ x := by nlinarith
  have hx3 : 3 ≤ x := by omega
  have hD : 2 * (g * g) + 1 ≤ x := by nlinarith
  have hex : e ≤ x := by omega
  have hgg : g ≤ g * g := Nat.le_mul_of_pos_left g hg
  have hfin : ∀ k, k ≤ x → ((x : ℝ) ^ k) * (1 + H) ≤ G^[3] g * (1 + H) := fun k hk => by
    refine mul_le_mul_of_nonneg_right ?_ hOneH
    exact_mod_cast (Nat.pow_le_pow_right (by omega) hk).trans hxx
  have hbase : ∀ i, CoeffHeightBound (P₀.coeff i) ((x : ℝ) ^ 0 * (1 + H)) := fun i j => by
    simpa using (coeff_height_le_family_height P₀ i j).trans (by linarith)
  have hlead : CoeffHeightBound P₀.leadingCoeff ((x : ℝ) ^ 0 * (1 + H)) := hbase _
  set E := 3 * g * g + 2 * g + 5 with hE
  have hcoeff : ∀ i, CoeffHeightBound ((monicReciprocalModel P₀ g (e : F)).coeff i) ((x : ℝ) ^ E * (1 + H)) := by
    intro i
    have h0 : (0 : ℝ) ≤ (x : ℝ) ^ E * (1 + H) := by positivity
    simp only [monicReciprocalModel, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h1 h2
    · omega
    · intro j; rw [add_zero, coeff_one]
      split_ifs
      · simpa [ht] using h0
      · simpa [ht] using h0
    · rw [zero_add]
      have hm : P₀.natDegree - 1 - i ≤ g := by have := hIndexWeightEq.1; omega
      have hPowBound8 := coeff_height_bound_pow hHNonneg hx3 hD hlead (hIndexWeightEq.2 _) (P₀.natDegree - 1 - i)
        (Nat.mul_le_mul_right _ hm) hgg
      have hr := coeff_height_bound_mul hHNonneg hx3 hD (hbase i) hPowBound8 ((hIndexWeightEq.2 i).trans hgg)
        (natDegree_pow_le.trans (Nat.mul_le_mul hm (hIndexWeightEq.2 _)))
      have hN : g * (P₀.natDegree - i) ≤ g * g := Nat.mul_le_mul_left _ (by have := hIndexWeightEq.1; omega)
      have hN1 : 1 ≤ g * (P₀.natDegree - i) := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))
      have hs := coeff_height_bound_shifted_reciprocal hHNonneg hx3 (by omega) hex hN1 hr
          (scaled_coeff_nat_degree_le P₀ hIndexWeightEq ‹_›)
      refine coeff_height_bound_mono_exponent hHNonneg (by omega) ?_ hs
      generalize g * (P₀.natDegree - i) = N at hN hN1
      generalize P₀.natDegree - 1 - i = M at hm
      nlinarith
    · intro j; simpa [ht] using h0
  refine ⟨?_, fun j => ?_⟩
  · have hsupp : ∀ {R : Type} [Semiring R] (p : R[X]), p.support.card ≤ p.natDegree + 1 := fun p =>
      (Finset.card_le_card (supp_subset_range_natDegree_succ)).trans (by simp)
    have hcard : (monicReciprocalModel P₀ g (e : F)).support.card ≤ x := by
      have := hsupp (monicReciprocalModel P₀ g (e : F))
      rw [(monic_reciprocal_model_degree P₀ g (e : F)).2] at this
      have := hIndexWeightEq.1
      omega
    have hCardCast : ∀ i, ((monicReciprocalModel P₀ g (e : F)).coeff i).support.card ≤ x := fun i =>
      (hsupp _).trans (by have := monic_model_coeff_nat_degree_le hIndexWeightEq (e : F) i; omega)
    unfold height2
    calc _ ≤ ∑ i ∈ (monicReciprocalModel P₀ g (e : F)).support, (x : ℝ) * ((x : ℝ) ^ E * (1 + H)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.sum_le_sum fun j _ => hcoeff i j).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardCast i) (by positivity)
      _ ≤ (x : ℝ) * ((x : ℝ) * ((x : ℝ) ^ E * (1 + H))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (x : ℝ) ^ (E + 2) * (1 + H) := by ring
      _ ≤ G^[3] g * (1 + H) := hfin _ (by omega)
  · have hs := coeff_height_bound_shifted_reciprocal hHNonneg hx3 (by nlinarith) hex hg hlead (hIndexWeightEq.2 _) j
    exact hs.trans (hfin _ (by nlinarith))

omit [NumberField F] in
private theorem leading_coeff_mul_y_integral {P₀ : F[X][X]} {t₀ y₀ u : K} (hP₀ : importedIsModel P₀ t₀ y₀)
    (hmem : t₀ ∈ Algebra.adjoin F {u}) :
    IsIntegral (Algebra.adjoin F {u}) (aeval t₀ P₀.leadingCoeff * y₀) := by
  set R := Algebra.adjoin F {u}
  let φ : F[X] →ₐ[F] R := aeval (⟨t₀, hmem⟩ : R)
  have hφ : ∀ r : F[X], algebraMap R K (φ r) = aeval t₀ r := fun r => by
    simp only [φ, ← aeval_algebraMap_apply]
    rfl
  have hP0 : P₀ ≠ 0 := fun h => by simpa [h] using hP₀.natDegree_pos
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  have hφa : φ P₀.leadingCoeff ≠ 0 := fun h => hα (by rw [← hφ, h, map_zero])
  have hRoot5 : aeval y₀ (P₀.map φ.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map]
    convert hP₀.root using 2
    ext r
    · exact hφ (C r)
    · exact hφ X
  have h := isIntegral_leadingCoeff_smul (P₀.map φ.toRingHom) y₀ hRoot5
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hφa, Algebra.smul_def] at h
  rwa [show algebraMap R K (φ.toRingHom P₀.leadingCoeff) = aeval t₀ P₀.leadingCoeff from hφ _] at h

end Bounds

end MonicModelReduction

open MonicModelReduction

theorem exists_shifted_reciprocal_model : MonicModelReduction := by
  intro G hG F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ hIndexWeightEq hH
  have hlt : ∀ b, b < G b := fun b =>
    (Nat.lt_succ_self b).trans_le
      ((Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b)))
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    hG.1.monotone_iterate_of_le_map (hlt g).le hij
  obtain ⟨e, he, hloc⟩ := exists_good_shift_integral_expansion G hG hP₀ hIndexWeightEq
  obtain ⟨hModelBound6, hHeightBound36⟩ := shifted_model_height_bounds G hG
    (by have := hP₀.natDegree_pos; have := hIndexWeightEq.1; omega) hIndexWeightEq hH he
  have hHNonneg : 0 ≤ H := (height_nonneg14 P₀).trans hH
  have hn := hP₀.natDegree_pos
  have hng : P₀.natDegree ≤ g := hIndexWeightEq.1
  have hg3 : g ≤ G^[3] g := hmono 0 3 (by norm_num)
  have hgg : g * g ≤ G^[3] g := by
    have h1 : g * g ≤ (g + 2) ^ (g + 2) :=
      (Nat.mul_le_mul (Nat.le_add_right g 2) (Nat.le_add_right g 2)).trans
        (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega))
    exact h1.trans ((hG.2 g).trans (hmono 1 3 (by norm_num)))
  have hSmallE : e + 1 ≤ G^[3] g := by
    have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
    have := hlt (G^[2] g)
    omega
  have hIndexJ : ((G^[3] g : ℕ) : ℝ) ≤ G^[3] g * (1 + H) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hWitness : ∀ m : ℕ, m ≤ e + 1 → ht (m : F) ≤ G^[3] g * (1 + H) := fun m hm =>
    (ht_nat_cast_le11 m).trans ((by exact_mod_cast hm.trans hSmallE : (m : ℝ) ≤ G^[3] g).trans hIndexJ)
  have hNonzero : t₀ - algebraMap F K e ≠ 0 := fun h =>
    hP₀.transcendental (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap _)
  set t := (t₀ - algebraMap F K e)⁻¹ with htDef
  have hte : t * (t₀ - algebraMap F K e) = 1 := inv_mul_cancel₀ hNonzero
  have hPos12 : t ≠ 0 := inv_ne_zero hNonzero
  have hP0 : P₀ ≠ 0 := fun h => by simp [h] at hn
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  have hInvPow2 : t⁻¹ = t₀ - algebraMap F K e := inv_inv _
  have hDenom2 : aeval t₀ P₀.leadingCoeff * y₀ * t ^ g / t ^ g = aeval t₀ P₀.leadingCoeff * y₀ := by
    field_simp
  obtain ⟨hMon, hDegreeEq3⟩ := monic_reciprocal_model_degree P₀ g (e : F)
  refine ⟨t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g, monicReciprocalModel P₀ g e, g,
    is_model_monic_reciprocal hP₀ hIndexWeightEq hte, hMon,
    ⟨hDegreeEq3.le.trans (hng.trans hg3),
      fun i => (monic_model_coeff_nat_degree_le hIndexWeightEq _ i).trans hgg⟩,
    hModelBound6, hg3, degree_compatible_of_reciprocal_shift hte (by omega) hWitness,
    degree_compatible_of_rescaled_y hte (hIndexWeightEq.2 _) (by omega) hα (fun m hm => hWitness m (by omega)) hHeightBound36, ?_, ?_⟩
  · rw [hDenom2, hInvPow2]
    refine leading_coeff_mul_y_integral hP₀ ?_
    have h := add_mem (Algebra.self_mem_adjoin_singleton F (t₀ - algebraMap F K e))
      (Subalgebra.algebraMap_mem (Algebra.adjoin F {t₀ - algebraMap F K e}) (e : F))
    rwa [sub_add_cancel] at h
  · intro f hf
    rw [hInvPow2] at hf ⊢
    obtain ⟨q, c, hq, hqf⟩ := hloc f hf
    refine ⟨q, c, hq, ?_⟩
    rw [hqf, hDegreeEq3, hDenom2]

end ArithmeticResults.Curves2
