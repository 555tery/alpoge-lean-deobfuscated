/- Reading edition
Uses the discriminant bound and the lower bound on prime ideal norms to establish
finiteness of ramified places and derive the ramification cost estimate.
-/

import P.Arithmetic.P.PlaceCostMinorFramework

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module IsDedekindDomain ArithmeticCore.NumberFields

namespace RamificationCostBound

theorem place_lt_one_iff_order_pos3 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) {x : K} (hx : x ≠ 0) :
    w x < 1 ↔ 0 < order w x := by
  have hValuationNeZero : w.maximalIdeal.valuation K x ≠ 0 := by simpa using hx
  have hw : w x = WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation K x) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hmono := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)
  rw [hw, order, Left.neg_pos_iff, WithZero.log_lt_iff_lt_exp hValuationNeZero, WithZero.exp_zero, ← NNReal.coe_one,
    NNReal.coe_lt_coe, ← map_one (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)),
    hmono.lt_iff_lt]

theorem one_le_height {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {e : FinitePlace F → ℤ} (he : IsUniformizerOrderFamily k e) (P : FinitePlace F) : 1 ≤ e P := by
  obtain ⟨w, π, ⟨m, hm, hP⟩, hπ, hPe⟩ := he P
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have hw : w π < 1 := (place_lt_one_iff_order_pos3 w hPiNeZero).2 (by rw [hπ]; exact one_pos)
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hP]
    exact pow_lt_one₀ (apply_nonneg w π) hw hm.ne'
  have h := (place_lt_one_iff_order_pos3 P ((map_ne_zero _).2 hPiNeZero)).1 hlt
  rw [hPe] at h
  exact h

theorem two_le_place_absNorm {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    (2 : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal

theorem finite_ramified_places (hR : RamificationDiscriminantBound) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {e : FinitePlace F → ℤ} (he : IsUniformizerOrderFamily k e) : {P | 2 ≤ e P}.Finite := by
  by_contra hT
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hT
    (⌈(finrank ℚ F * logRootDiscriminant F) / Real.log 2⌉₊ + 1)
  have hsum := hR k F s e (fun P _ => he P)
  have hLogTwoLeTerm : ∀ P ∈ s, Real.log 2 ≤ ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    intro P hP
    have h2 : (2 : ℝ) ≤ e P := by exact_mod_cast (hs hP : 2 ≤ e P)
    have hN := Real.log_le_log two_pos (two_le_place_absNorm P)
    nlinarith
  have hle := Finset.card_nsmul_le_sum s _ _ hLogTwoLeTerm
  rw [hcard, nsmul_eq_mul] at hle
  have hc := Nat.le_ceil ((finrank ℚ F * logRootDiscriminant F) / Real.log 2)
  rw [div_le_iff₀ hLogTwoPos] at hc
  push_cast at hle
  nlinarith

end RamificationCostBound

open RamificationCostBound in
theorem ramification_cost_bound_holds : RamificationCostBound := by
  intro hR k F _ _ _ _ _ d x₀ e hx0 hx1 he
  have hfin : ∀ z : F, z ≠ 0 → {P : FinitePlace F | P z ≠ 1}.Finite :=
    fun z hz => FinitePlace.hasFiniteMulSupport hz
  have hd : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have h1 : (1 - x₀ : F) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  refine ((((hfin _ hd).union (hfin _ hx0)).union (hfin _ h1)).union (finite_ramified_places hR he)).subset ?_
  intro P hP
  simp only [Function.mem_support, placeCostExponent] at hP
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  split_ifs at hP with hOneLeD16 hc
  · right
    have hCastENeOne : (e P : ℝ) ≠ 1 := by
      intro h
      apply hP
      rw [h]
      ring
    have hENeOneCast := one_le_height he P
    have : e P ≠ 1 := fun h => hCastENeOne (by exact_mod_cast h)
    omega
  · left
    by_cases hx : P x₀ = 1
    · exact Or.inr (fun h => hc ⟨hx, h⟩)
    · exact Or.inl (Or.inr hx)
  · left; left; left
    exact hOneLeD16

end ArithmeticCore.UniformExplicitBoundsForm
