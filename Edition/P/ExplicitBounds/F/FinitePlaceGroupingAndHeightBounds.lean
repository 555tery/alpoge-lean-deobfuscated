/- Reading edition
Groups finite places by their matrix and exponent data, defines products of prime ideal
powers, and establishes divisibility, logarithmic height, and numerical bounds.
-/

import P.ExplicitBounds.A.ArithmeticSolutionComponentBounds
import P.ExplicitBounds.B.BoundedIntegerWeightRescaling
import P.ExplicitBounds.S.SmallNonzeroIdealElement
import P.ExplicitBounds.N.NormAndPlaceLogBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore

section NumberFields2
variable {F : Type} [Field F] [NumberField F]

theorem ideal_pow_dvd_span_of_place_le (v : FinitePlace F) (x : 𝓞 F) (n : ℕ)
    (h : v (x : F) ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹) :
    v.maximalIdeal.asIdeal ^ n ∣ Ideal.span {x} := by
  by_cases hx : x = 0
  · subst hx
    rw [Ideal.span_singleton_eq_bot.mpr rfl, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  · have he := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    have hN : (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) with hm
    push_cast at he
    have hpos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m := by positivity
    have hWitness : v (x : F) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ := by
      field_simp
      linarith
    have hnm : n ≤ m := by
      by_contra hlt
      push_neg at hlt
      have hlt' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹ <
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ :=
        inv_strictAnti₀ hpos (pow_lt_pow_right₀ hN hlt)
      linarith
    exact (pow_dvd_pow _ hnm).trans (pow_multiplicity_dvd _ _)

theorem mem_of_ideal_prod_le_maximal (v : FinitePlace F) (s : Finset (FinitePlace F)) (k : FinitePlace F → ℕ)
    (h : ∏ v' ∈ s, v'.maximalIdeal.asIdeal ^ k v' ≤ v.maximalIdeal.asIdeal) : v ∈ s := by
  obtain ⟨v', hv', hle⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp h
  have hle' := Ideal.IsPrime.le_of_pow_le hle
  have heq : v'.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal :=
    v'.maximalIdeal.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top hle'
  have hPlaceEq : v' = v := (FinitePlace.maximalIdeal_inj v'
      v).mp (IsDedekindDomain.HeightOneSpectrum.ext heq)
  exact hPlaceEq ▸ hv'

theorem place_le_of_mul_mem_span (v : FinitePlace F) (z x W : 𝓞 F) (hz : z ∉ v.maximalIdeal.asIdeal)
    (h : z * x ∈ Ideal.span {W}) : v (x : F) ≤ v (W : F) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hZNormOne : v (z : F) = 1 := by
    have h1 := (FinitePlace.norm_eq_one_iff_notMem F v.maximalIdeal z).mpr hz
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hc1 : v (c : F) ≤ 1 := by
    have h1 := FinitePlace.norm_le_one F v.maximalIdeal c
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hcx : ((z : F) * (x : F)) = (c : F) * (W : F) := by exact_mod_cast hc.symm
  have hWitness := congrArg v hcx
  rw [map_mul, map_mul, hZNormOne, one_mul] at hWitness
  rw [hWitness]
  exact mul_le_of_le_one_left (apply_nonneg v _) hc1

theorem finitePlace_nonempty : Nonempty (FinitePlace F) := by
  have hd : Module.finrank ℤ (𝓞 F) ≠ 0 := by
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos.ne'
  have h2 : ¬ IsUnit (2 : 𝓞 F) := by
    intro hu
    have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
    have e : Algebra.norm ℤ (2 : 𝓞 F) = 2 ^ Module.finrank ℤ (𝓞 F) := by
      simpa using Algebra.norm_algebraMap (S := 𝓞 F) (2 : ℤ)
    rw [e, isUnit_pow_iff hd, Int.isUnit_iff] at h
    omega
  have hSpanTwoNeTop : Ideal.span {(2 : 𝓞 F)} ≠ ⊤ := fun h => h2 (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hSpanTwoNeTop
  have hbot : P ≠ ⊥ := by
    intro hb
    have hTwoMemP : (2 : 𝓞 F) ∈ P := hle (Ideal.mem_span_singleton_self _)
    rw [hb, Ideal.mem_bot] at hTwoMemP
    exact two_ne_zero hTwoMemP
  exact ⟨FinitePlace.mk ⟨P, hP.isPrime, hbot⟩⟩

theorem logHouse_pow_le3 (x : 𝓞 F) (n : ℕ) : HeightElimination.logHouse (x ^ n) ≤ n * HeightElimination.logHouse x := by
  unfold HeightElimination.logHouse
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hle : max 1 (house (x : F) ^ n) ≤ (max 1 (house (x : F))) ^ n :=
    max_le (one_le_pow₀ (le_max_left _ _)) (pow_le_pow_left₀ h0 (le_max_right _ _) n)
  calc Real.log (max 1 (house ((x ^ n : 𝓞 F) : F))) = Real.log (max 1 (house (x : F) ^ n)) := by
        push_cast; rw [house_pow]
    _ ≤ Real.log ((max 1 (house (x : F))) ^ n) := Real.log_le_log (by positivity) hle
    _ = n * Real.log (max 1 (house (x : F))) := Real.log_pow _ _

theorem logHouse_nonneg3 (x : 𝓞 F) : 0 ≤ HeightElimination.logHouse x := Real.log_nonneg (le_max_left _ _)

theorem logHouse_le_of_embedding_bound (x : 𝓞 F) (R : ℝ) (h1 : 1 ≤ R) (h : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤ R) :
    HeightElimination.logHouse x ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 ((canonicalEmbedding.norm_le_iff (x : F) R).mpr h))

end NumberFields2

theorem cast_mul_pred_sub_eq_max (l n s : ℕ) :
    ((l * (n - 1) - s : ℕ) : ℝ) = max 0 ((l : ℝ) * ((n : ℝ) - 1) - s) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e1 : l * (0 - 1) - s = 0 := by simp
    rw [e1]
    simp only [Nat.cast_zero]
    rw [max_eq_left (by nlinarith)]
  · have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rcases le_or_gt s (l * (n - 1)) with hsLe | hsLe
    · have hsl' : (s : ℝ) ≤ (l : ℝ) * ((n : ℝ) - 1) := by rw [← h1]; exact_mod_cast hsLe
      rw [Nat.cast_sub hsLe, Nat.cast_mul, h1, max_eq_right (by linarith)]
    · have hsl' : (l : ℝ) * ((n : ℝ) - 1) < s := by rw [← h1]; exact_mod_cast hsLe
      rw [Nat.sub_eq_zero_of_le hsLe.le, Nat.cast_zero, max_eq_left (by linarith)]

theorem group_exponent_le_kappa15 (N q t : ℕ) (g : MatrixMultiIndex N q (importedKappa5 N t)) :
    multiIndexProductExponent N q t g ≤ importedKappa15 N q t := by
  have h1 : ∑ i, (g.2 i : ℕ) ≤ N * importedKappa5 N t := by
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, importedKappa5 N t := Finset.sum_le_sum fun i _ => Fin.is_le (g.2 i)
      _ = N * importedKappa5 N t := by simp
  unfold multiIndexProductExponent importedKappa15
  calc importedKappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) - importedKappa8 N q ≤ importedKappa9 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ importedKappa9 N q t * (N * importedKappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h1)
    _ = importedKappa9 N q t * N * importedKappa5 N t := by ring

theorem card_place_groups_eq_kappa20 (N q t : ℕ) : Fintype.card (MatrixMultiIndex N q (importedKappa5 N t)) = importedKappa20 N q t := by
  simp [MatrixMultiIndex, importedKappa20, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]



theorem two_le_kappa4 {N t : ℕ} (hN : 1 ≤ N) : 2 ≤ importedKappa4 N t := by
  have h1 : 1 ≤ N * (N + 1) * (t + 1) := Nat.mul_pos (Nat.mul_pos hN (by omega)) (by omega)
  unfold importedKappa4
  calc 2 ≤ 24 * 1 := by norm_num
    _ ≤ 24 * (N * (N + 1) * (t + 1)) := Nat.mul_le_mul_left _ h1
    _ = 24 * N * (N + 1) * (t + 1) := by ring

section Types
variable {F : Type} [Field F] [NumberField F]

def finitePlaceGroup (N q t : ℕ) (hN : 1 ≤ N) (hSmulFixed5 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N →
    ℕ)
    (v : FinitePlace F) : MatrixMultiIndex N q (importedKappa5 N t) :=
  (hSmulFixed5 v, fun i => ⟨reducedExponent (importedKappa4 N t) (a v) i,
    Nat.lt_succ_of_le ((scaled_weight_sum_bounds N (importedKappa4 N t) (a v) (two_le_kappa4 hN)).1 i)⟩)

def groupedPrimeIdealProduct (N q t : ℕ) (hN : 1 ≤ N) (T : Finset (FinitePlace F)) (hSmulFixed5 : FinitePlace F → Fin q)
    (a : FinitePlace F → Fin N → ℕ) (g : MatrixMultiIndex N q (importedKappa5 N t)) : Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => finitePlaceGroup N q t hN hSmulFixed5 a v = g), v.maximalIdeal.asIdeal ^ exponentDivisor
      (importedKappa4 N t) (a v)

end Types

theorem kappa21_dominates_height_terms (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * importedKappa15 N q t + 1 ≤ importedKappa21 N q d t ∧ 3 + 6 * N * importedKappa5 N t *
        d ≤ importedKappa21 N q d t := by
  have hr : 1 ≤ importedKappa5 N t := by
    unfold importedKappa5
    have := two_le_kappa4 (N := N) (t := t) (by omega)
    nlinarith
  have hl : 1 ≤ importedKappa9 N q t := by
    show 0 < _
    unfold importedKappa9
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold importedKappa8; omega))
        (by omega)
  have h4 : 4 ≤ importedKappa20 N q t := by
    unfold importedKappa20
    have : 4 ≤ (importedKappa5 N t + 1) ^ N := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
        _ ≤ (importedKappa5 N t + 1) ^ N := Nat.pow_le_pow_left (by omega) N
    nlinarith
  have hgs : importedKappa15 N q t = importedKappa9 N q t * N * importedKappa5 N t := rfl
  have hw : importedKappa15 N q t * importedKappa20 N q t * (8 * d * N + 8) + 4 * N + 4 ≤ importedKappa21 N q d t := by
    unfold importedKappa21; omega
  constructor
  · have : 6 * N * (d + 2) * importedKappa15 N q t ≤ importedKappa15 N q t * importedKappa20 N q t * (8 * d * N + 8) := by
      have h1 : 6 * N * (d + 2) ≤ 4 * (8 * d * N + 8) := by nlinarith
      calc 6 * N * (d + 2) * importedKappa15 N q t ≤ 4 * (8 * d * N +
             8) * importedKappa15 N q t := Nat.mul_le_mul_right _ h1
        _ ≤ importedKappa20 N q t * (8 * d * N + 8) * importedKappa15 N q t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
        _ = importedKappa15 N q t * importedKappa20 N q t * (8 * d * N + 8) := by ring
    omega
  · have hA : 6 * N * importedKappa5 N t * d ≤ N * importedKappa5 N t * (8 * d * N) := by
      have h0 : 6 * (N * importedKappa5 N t * d) ≤ (8 * N) * (N * importedKappa5 N t *
          d) := Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * importedKappa5 N t * d = 6 * (N * importedKappa5 N t * d) := by ring
        _ ≤ (8 * N) * (N * importedKappa5 N t * d) := h0
        _ = N * importedKappa5 N t * (8 * d * N) := by ring
    have hB : 1 ≤ N * importedKappa5 N t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ importedKappa9 N q t * importedKappa20 N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * importedKappa5 N t * d ≤ importedKappa15 N q t * importedKappa20 N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * importedKappa5 N t * d ≤ N * importedKappa5 N t * (8 * d * N) + N * importedKappa5 N t * 8 := by omega
        _ = N * importedKappa5 N t * (8 * d * N + 8) := by ring
        _ ≤ (importedKappa9 N q t * importedKappa20 N q t) * (N * importedKappa5 N t * (8 * d * N +
            8)) := Nat.le_mul_of_pos_left _ hln
        _ = importedKappa15 N q t * importedKappa20 N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

end ArithBounds.SubspaceTheorem2
