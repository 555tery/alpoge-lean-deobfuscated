/- Reading edition
Estimates the error in linearising addition near zero and excludes nonzero torsion in the
reduction kernel when the annihilating integer is a valuation unit.
-/

module
public import P.Consequences.I.IntegralPointsAndReductionKernel
public import P.Consequences.V.ValuationBoundsForMixedDifferences

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace localGroupLawEstimate
variable {S : ProductCompatibility} {O : ValuationSubring S.E}

theorem eq_of_has_of_coord_eq_one2 {p : S.G.RationalPoint2 S.E} {x y : Fin (S.r + 1) → S.E} {o : Fin (S.r + 1)} (hx : p.Has2 x)
    (hy : p.Has2 y) (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.exists_finite_approx_smul hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

theorem mem_of_close_to_integral {e z : Fin (S.r + 1) → S.E} {γ : O.ValueGroup} (he : ∀ l, e l ∈ O) (hγ : γ < 1)
    (hz : ∀ l, O.valuation (z l - e l) ≤ γ) (l : Fin (S.r + 1)) : z l ∈ O := by
  rw [← O.valuation_le_one_iff, show z l = (z l - e l) + e l by ring]
  exact Valuation.map_add_le _ ((hz l).trans hγ.le) ((O.valuation_le_one_iff _).2 (he l))

def normalizedDifference (j : Fin S.G.n) (o : Fin (S.r + 1)) (a w : Fin (S.r + 1) → S.E) : Fin (S.r + 1) → S.E :=
  fun l => aeval (Sum.elim a w) (S.G.law j l) / aeval (Sum.elim a w) (S.G.law j o)

theorem has_normalized_difference {p q : S.G.RationalPoint2 S.E} {a w : Fin (S.r + 1) → S.E} (hp : p.Has2 a) (hq : q.Has2 w)
    {j : Fin S.G.n} {o : Fin (S.r + 1)} (h : aeval (Sum.elim a w) (S.G.law j o) ≠ 0) :
    (p - q).Has2 (normalizedDifference j o a w) ∧ normalizedDifference j o a w o = 1 := by
  refine ⟨?_, by simp [normalizedDifference, h]⟩
  have hs := (S.G.sound _ p q a w hp hq j o h).smul (inv_ne_zero h)
  have he : normalizedDifference j o a w = (aeval (Sum.elim a w) (S.G.law j o))⁻¹ • fun l => aeval (Sum.elim a w) (S.G.law j l) := by
    funext l
    simp [normalizedDifference, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

theorem normalized_difference_mixed_bound (hO : S.IntegralGroupLaw O) {j : Fin S.G.n} {o : Fin (S.r + 1)} {γ γ' :
    O.ValueGroup} (hγ : γ < 1)
    (hγ' : γ' < 1) {x x₀ y y₀ : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) (hx₀ : ∀ l, x₀ l ∈ O)
    (hy : ∀ l, y l ∈ O) (hy₀ : ∀ l, y₀ l ∈ O) (hxx : ∀ l, O.valuation (x l - x₀ l) ≤ γ)
    (hYY : ∀ l, O.valuation (y l - y₀ l) ≤ γ')
    (hc : O.valuation (aeval (Sum.elim x₀ y₀) (S.G.law j o)) = 1) :
    (∀ l, (normalizedDifference j o x y l, normalizedDifference j o x y₀ l, normalizedDifference j o x₀ y l,
        normalizedDifference j o x₀ y₀ l) ∈
      mixedDifferenceSubring O γ γ') ∧ O.valuation (aeval (Sum.elim x y) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x y₀) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x₀ y) (S.G.law j o)) = 1 := by
  have hB := aeval_mem_mixed_difference_subring (S.G.law j o) (hO.1 j o) hx hx₀ hy hy₀ hxx hYY
  refine ⟨fun l => ?_, valuations_eq_one_of_last_eq_one hγ hγ' hB hc⟩
  have hA := aeval_mem_mixed_difference_subring (S.G.law j l) (hO.1 j l) hx hx₀ hy hy₀ hxx hYY
  convert Subring.mul_mem _ hA (inv_mem_mixed_difference_subring hγ hγ' hB hc) using 1
  simp [normalizedDifference, div_eq_mul_inv]

theorem addition_error_le_product (hO : S.IntegralGroupLaw O) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : S.ω.InChart2 o e)
    (h0 : (0 : S.G.RationalPoint2 S.E).Has2 e) (hMemWitt : ∀ l, e l ∈ O) {p q : S.G.RationalPoint2 S.E} {x y : Fin (S.r + 1) → S.E}
    {γ γ' : O.ValueGroup} (hp : p.Has2 x) (hq : q.Has2 y) (hxo : x o = 1) (hyo : y o = 1) (hγ : γ < 1)
    (hγ' : γ' < 1) (hxe : ∀ l, O.valuation (x l - e l) ≤ γ) (hyEq2 : ∀ l, O.valuation (y l - e l) ≤ γ') :
    ∃ z, (p + q).Has2 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ' := by
  have hprim : S.isNormalizedIntegral O e := ⟨hMemWitt, o, he.1, by rw [he.2.1, map_one]⟩
  obtain ⟨j, hj⟩ := hO.2.2 0 0 e e h0 h0 hprim hprim
  have hc : O.valuation (aeval (Sum.elim e e) (S.G.law j o)) = 1 := by
    have hZeroAux := integralReductionSubgroups.has_difference_of_integral_law h0 h0 hj
    rw [sub_zero] at hZeroAux
    obtain ⟨u, -, huAux2⟩ := h0.exists_finite_approx_smul hZeroAux
    have hSelection : aeval (Sum.elim e e) (S.G.law j o) = u := by
      simpa [he.2.1] using congrFun huAux2 o
    obtain ⟨hjMem, o₁, -, ho₁⟩ := hj
    have hValOne15 : O.valuation (aeval (Sum.elim e e) (S.G.law j o₁)) = 1 := ho₁
    have h1 : aeval (Sum.elim e e) (S.G.law j o₁) = u * e o₁ := by
      simpa using congrFun huAux2 o₁
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hjMem o)) ?_
    rw [hSelection]
    calc (1 : O.ValueGroup) = O.valuation u * O.valuation (e o₁) := by rw [← map_mul, ← h1, hValOne15]
      _ ≤ O.valuation u := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hMemWitt o₁))
  have hXIntegral := mem_of_close_to_integral hMemWitt hγ hxe
  have hY5 := mem_of_close_to_integral hMemWitt hγ' hyEq2
  have hee : ∀ l, O.valuation (e l - e l) ≤ γ := fun l => by simp
  have hNormDiffFixed : normalizedDifference j o e e = e := by
    obtain ⟨h, h1⟩ := has_normalized_difference h0 h0 (o := o) (j := j) (fun h => by simp [h] at hc)
    rw [sub_zero] at h
    exact eq_of_has_of_coord_eq_one2 h h0 h1 he.2.1
  obtain ⟨hQ₁, -, -, hd₁⟩ := normalized_difference_mixed_bound hO hγ hγ' hMemWitt hMemWitt hY5 hMemWitt hee hyEq2 hc
  obtain ⟨hn, hno⟩ := has_normalized_difference (j := j) (o := o) h0 hq (fun h => by simp [h] at hd₁)
  set y' := normalizedDifference j o e y
  have hValClose : ∀ l, O.valuation (y' l - e l) ≤ γ' := fun l => by
    have h := (hQ₁ l).2.2.2.2.2.2.1
    rwa [hNormDiffFixed] at h
  have hMemO12 := mem_of_close_to_integral hMemWitt hγ' hValClose
  obtain ⟨hQ, hd, hd', hdAux4⟩ := normalized_difference_mixed_bound hO hγ hγ' hXIntegral hMemWitt hMemO12 hMemWitt hxe hValClose hc
  obtain ⟨hz, hzEq⟩ := has_normalized_difference (j := j) (o := o) hp hn (fun h => by simp [h] at hd)
  obtain ⟨hx', hXOne2⟩ := has_normalized_difference (j := j) (o := o) hp h0 (fun h => by simp [h] at hd')
  obtain ⟨hTransformed, hNormDiffEq⟩ := has_normalized_difference (j := j) (o := o) h0 hn (fun h => by simp [h] at hdAux4)
  rw [sub_zero] at hx'
  rw [zero_sub, sub_neg_eq_add] at hz
  rw [zero_sub, zero_sub, neg_neg] at hTransformed
  have hNormDiffX : normalizedDifference j o x e = x := eq_of_has_of_coord_eq_one2 hx' hp hXOne2 hxo
  have hEvalY2 : normalizedDifference j o e y' = y := eq_of_has_of_coord_eq_one2 hTransformed hq hNormDiffEq hyo
  refine ⟨_, hz, hzEq, fun l => ?_⟩
  have h := (hQ l).2.2.2.2.2.2.2.2
  rwa [hNormDiffX, hEvalY2, hNormDiffFixed] at h

theorem eq_zero_of_unit_smul_eq_zero (hO : S.IntegralGroupLaw O) {u : S.G.RationalPoint2 S.E} {m : ℕ} (hu : S.reducesTo2 O u 0)
    (hm : O.valuation (m : S.E) = 1) (hmAux : m • u = 0) : u = 0 := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := hu
  obtain ⟨hY5, o, ho, hyo⟩ := integralReductionSubgroups.integral_rep_of_congruent hxp hxy
  have hxo : O.valuation (x o) = 1 := by
    rw [show x o = y o + (x o - y o) by ring, Valuation.map_add_eq_of_lt_left _ (by rw [hyo]; exact hxy o), hyo]
  have hNeZero7 : x o ≠ 0 := fun h => by simp [h] at hxo
  have hYNe2 : y o ≠ 0 := fun h => by simp [h] at hyo
  set e : Fin (S.r + 1) → S.E := (y o)⁻¹ • y with heDef2
  set x' : Fin (S.r + 1) → S.E := (x o)⁻¹ • x with hXDef7
  have h0 : (0 : S.G.RationalPoint2 S.E).Has2 e := hy.smul (inv_ne_zero hYNe2)
  have hu : u.Has2 x' := hx.smul (inv_ne_zero hNeZero7)
  have heO : e o = 1 := by simp [heDef2, hYNe2]
  have hXOne2 : x' o = 1 := by simp [hXDef7, hNeZero7]
  have he : S.ω.InChart2 o e := ⟨ho, heO, importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous h0⟩
  have hMemWitt : ∀ l, e l ∈ O := fun l => by
    have hinv : (y o)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hyo, inv_one]
    simp only [heDef2, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hinv (hY5 l)
  have hApprox2 : ∀ l, O.valuation (x' l - e l) < 1 := fun l => by
    have key : x' l - e l = ((x l - y l) * y o + y l * (y o - x o)) * ((x o)⁻¹ * (y o)⁻¹) := by
      simp only [hXDef7, heDef2, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [key, map_mul, map_mul, map_inv₀, map_inv₀, hxo, hyo, inv_one, mul_one, mul_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hyo, mul_one]
      exact hxy l
    · rw [map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hY5 l))).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hxy o
  set γ := Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (x' l - e l) with hGamma8
  have hγ : γ < 1 := (Finset.sup'_lt_iff _).2 fun l _ => hApprox2 l
  have hle : ∀ l, O.valuation (x' l - e l) ≤ γ := fun l =>
    Finset.le_sup' (fun l => O.valuation (x' l - e l)) (Finset.mem_univ l)
  have hGammaMul : γ * γ ≤ γ := mul_le_of_le_one_left' hγ.le
  have step : ∀ k : ℕ, ∃ z, (k • u).Has2 z ∧ z o = 1 ∧ (∀ l, O.valuation (z l - e l) ≤ γ) ∧
      ∀ l, O.valuation (z l - e l - k * (x' l - e l)) ≤ γ * γ := by
    intro k
    induction k with
    | zero => exact ⟨e, by rw [zero_smul]; exact h0, heO, fun l => by simp, fun l => by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, hzEq, hzE, hSizeBound18⟩ := ih
      obtain ⟨z', hz', hNormalized2, hFiberEq2⟩ := addition_error_le_product hO he h0 hMemWitt hz hu hzEq hXOne2 hγ hγ hzE hle
      have hk : ∀ l, O.valuation (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) ≤ γ * γ := fun l => by
        rw [show z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l) =
          (z' l - z l - x' l + e l) + (z l - e l - k * (x' l - e l)) by push_cast; ring]
        exact Valuation.map_add_le _ (hFiberEq2 l) (hSizeBound18 l)
      refine ⟨z', by rw [succ_nsmul]; exact hz', hNormalized2, fun l => ?_, hk⟩
      rw [show z' l - e l = (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) +
        ((k + 1 : ℕ) : S.E) * (x' l - e l) by ring]
      refine Valuation.map_add_le _ ((hk l).trans hGammaMul) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (hle l)
  obtain ⟨z, hz, hzEq, -, hFirstMoment⟩ := step m
  rw [hmAux] at hz
  have hzE : z = e := eq_of_has_of_coord_eq_one2 hz h0 hzEq heO
  have hUpper : ∀ l, O.valuation (x' l - e l) ≤ γ * γ := fun l => by
    have h := hFirstMoment l
    rwa [hzE, sub_self, zero_sub, Valuation.map_neg, map_mul, hm, one_mul] at h
  have hGamma : γ = 0 := by
    by_contra hNonzero
    have h1 : γ ≤ γ * γ := Finset.sup'_le _ _ fun l _ => hUpper l
    have h2 := mul_le_mul_left h1 γ⁻¹
    rw [mul_inv_cancel₀ hNonzero, mul_assoc, mul_inv_cancel₀ hNonzero, mul_one] at h2
    exact absurd hγ (not_lt.2 h2)
  have hEqE : x' = e := funext fun l => by
    have h := hle l
    rw [hGamma] at h
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h zero_le'))
  rw [hEqE] at hu
  exact hu.ext h0

end localGroupLawEstimate

open localGroupLawEstimate in
theorem local_addition_and_torsion : localGroupLawEstimate := fun _ _ hO =>
  ⟨fun _ _ he h0 hMemWitt _ _ _ _ _ _ hp hq hxo hyo hγ hγ' hxe hyEq2 =>
      addition_error_le_product hO he h0 hMemWitt hp hq hxo hyo hγ hγ' hxe hyEq2,
    fun _ _ hu hm hmAux => eq_zero_of_unit_smul_eq_zero hO hu hm hmAux⟩

end ArithmeticResults.LogCotangent2
