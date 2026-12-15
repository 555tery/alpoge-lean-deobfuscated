/- Reading edition
Pulls normalized adic absolute values back along field embeddings and converts residue
ratio estimates into bounds on local valuation contributions.
-/

module
public import P.Arithmetic.L.LocalRatioDeterminantHeightAssembly
public import P.Arithmetic.P.PlaceValuationToolkit
public import P.Arithmetic.A.AveragedProductFormula
public import P.Arithmetic.B.BasicOrbitEigenidentityAndOrder

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open NumberField IsDedekindDomain ArithmeticCore.One ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

namespace ResidueRatioValuationAssembly

section Base
variable {L : Type} [Field L] [NumberField L]

def adicBase (w : pairConsistencyIndicator L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 / (ord2 w (q : L) : ℝ)), by positivity⟩

theorem one_lt_adic_base {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) : 1 < adicBase w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast Unramified3.ord_pos_of_over3 hw))

theorem adic_abv_eq_rpow_neg_normalized_ord {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    w.adicAbv (one_lt_adic_base hw) y = (q : ℝ) ^ (-normalizedValue2 w q y) := by
  have hValYNeZero : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_adic_base hw)) (w.valuation L y) : NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ hValYNeZero, NNReal.coe_zpow]
  have h1 : (WithZero.unzero hValYNeZero).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero hValYNeZero]
    rfl
  rw [h1, show ((adicBase w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (ord2 w (q : L) : ℝ)) from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [normalizedValue2, ord2]
  push_cast
  ring

end Base

section GaloisPlaces
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def inducedAdicAbv (ψ : F →ₐ[ℚ] L) {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) : AbsoluteValue F ℝ :=
  (w.adicAbv (one_lt_adic_base hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective

theorem induced_adic_abv_eq_rpow_neg_normalized_ord (ψ : F →ₐ[ℚ] L) {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {y : F} (hy : y ≠ 0) :
    inducedAdicAbv ψ hw y = (q : ℝ) ^ (-normalizedValue2 w q (ψ y)) :=
  adic_abv_eq_rpow_neg_normalized_ord hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)

theorem is_nonarchimedean_induced_adic_abv (ψ : F →ₐ[ℚ] L) {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) : IsNonarchimedean (inducedAdicAbv ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (one_lt_adic_base hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h

theorem induced_adic_abv_rat_cast_eq_padic_norm (ψ : F →ₐ[ℚ] L) {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) (z : ℚ) :
    inducedAdicAbv ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (ord2 w (q : L) : ℝ) ≠ 0 := by exact_mod_cast (Unramified3.ord_pos_of_over3 hw).ne'
  rw [induced_adic_abv_eq_rpow_neg_normalized_ord ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, normalizedValue2, ProductFormulaProof.valuation_rat_cast_eq_padic_val_mul hw hz,
    padicNorm.eq_zpow_of_nonzero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl

theorem neg_logb_induced_adic_abv_eq_normalized_ord (ψ : F →ₐ[ℚ] L) {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (inducedAdicAbv ψ hw y) = normalizedValue2 w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [induced_adic_abv_eq_rpow_neg_normalized_ord ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]

end GaloisPlaces

theorem pos_parts_sub_neg_part_le_max (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤ max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith


section ImportedBelow
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem normalized_ord_map_eq_ord_div_ord {ψ : F →ₐ[ℚ] L} {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {P : pairConsistencyIndicator F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    normalizedValue2 w q (ψ y) = (ord2 P y : ℝ) / (ord2 P (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have hValPiNeZero : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have hPiNeZero : π ≠ 0 := (Valuation.ne_zero_iff _).1 hValPiNeZero
  have hPsiPiNeZero : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 hPiNeZero
  have key : ∀ z : F, z ≠ 0 → ord2 w (ψ z) = ord2 P z * ord2 w (ψ π) := by
    intro z hz
    have hValZNeZero : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ ord2 P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ hPiNeZero)
    have hLogBound28 : WithZero.log (P.valuation F (z / π ^ ord2 P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div hValZNeZero (zpow_ne_zero _ hValPiNeZero), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [ord2]
    have hValUnit : P.valuation F (z / π ^ ord2 P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), hLogBound28, WithZero.exp_zero]
    have hwu := (Unramified3.valuation_eq_one_iff_of_restriction hP hu).1 hValUnit
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have hValPsiPiNeZero : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 hPsiPiNeZero
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ hValPsiPiNeZero),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show ord2 w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show ord2 w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have hValPiLtOne : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < ord2 w (ψ π) := BasicOrbitEigenBounds.ord_pos_of_valuation_lt_one2 w hPsiPiNeZero ((hP π).1 hValPiLtOne)
  have hq : ord2 w (q : L) = ord2 P (q : F) * ord2 w (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [normalizedValue2, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')

theorem ord_prime_pos_of_compatible_valuation {ψ : F →ₐ[ℚ] L} {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {P : pairConsistencyIndicator F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < ord2 P (q : F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (Unramified3.valuation_nat_cast_lt_one_iff_mem2 w q).2 hw.2
  exact BasicOrbitEigenBounds.ord_pos_of_valuation_lt_one2 P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)

theorem local_contribution_le_max_normalized_ord (ψ : F →ₐ[ℚ] L) {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {y : F} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    localContribution (normalizedValue2 w q) (ψ y) ≤ max (normalizedValue2 w q (ψ y)) (normalizedValue2 w q (ψ (1 - y))) := by
  unfold localContribution
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply pos_parts_sub_neg_part_le_max
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : inducedAdicAbv ψ hw y < 1 := by
    rw [induced_adic_abv_eq_rpow_neg_normalized_ord ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : inducedAdicAbv ψ hw (1 - y) < 1 := by
    rw [induced_adic_abv_eq_rpow_neg_normalized_ord ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := is_nonarchimedean_induced_adic_abv ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end ImportedBelow

end ResidueRatioValuationAssembly

open ResidueRatioValuationAssembly in
theorem residue_ratio_valuation_of_tangent_bound : ResidueRatioValuationAssembly := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 hu2 hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have hQPos : (0 : ℝ) < q := by linarith
  have hDPos : 0 < d := hd ▸ Module.finrank_pos
  have hValuationSpec := induced_adic_abv_rat_cast_eq_padic_norm ψ hw
  set A := inducedAdicAbv ψ hw with hA
  have hAbsLeOne : ∀ f ∈ 𝒮, A (directionalLogDeriv (lmulCharpolyCoeffs d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [hValuationSpec]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 hu2 (Or.inl (is_nonarchimedean_induced_adic_abv ψ hw)) hAbsLeOne
  have hOneSubNeZero : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = normalizedValue2 w q (ψ x₀) := neg_logb_induced_adic_abv_eq_normalized_ord ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = normalizedValue2 w q (ψ (1 - x₀)) := neg_logb_induced_adic_abv_eq_normalized_ord ψ hw hOneSubNeZero
  have lc : -Real.logb q (A (residueRatio x₀ u)) = normalizedValue2 w q (ψ (residueRatio x₀ u)) := neg_logb_induced_adic_abv_eq_normalized_ord ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos hOneSubNeZero
  have pc : 0 < A (residueRatio x₀ u) := A.pos hs
  have hcusp := local_contribution_le_max_normalized_ord ψ hw hx0 hx1
  have hLogbMinLe : Real.logb q (min (A x₀) (A (1 - x₀))) ≤ -max (normalizedValue2 w q (ψ x₀)) (normalizedValue2 w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (normalizedValue2 w q (ψ x₀)) (normalizedValue2 w q (ψ (1 - x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun hdLt => ?_, fun hdLt ρ hρ hcong hRhoAux P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, hValuationSpec, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast d.factorial_ne_zero), padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg hQPos.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have hLogBound28 := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow, Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow hQPos hq.ne'] at hLogBound28
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 hdLt hValuationSpec
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, induced_adic_abv_eq_rpow_neg_normalized_ord ψ hw hx0]
      simp [normalizedValue2, ord2, hRhoAux]
    have hlt := (h2 q hw.1 hdLt hValuationSpec).2 ρ hρ hcong hA1
    have hpos : 0 < normalizedValue2 w q (ψ (residueRatio x₀ u)) := by
      rw [hA, induced_adic_abv_eq_rpow_neg_normalized_ord ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have hValPos : (0 : ℝ) < ord2 P (q : F) := by exact_mod_cast ord_prime_pos_of_compatible_valuation hw hP
    rw [normalized_ord_map_eq_ord_div_ord hw hP hs] at hpos ⊢
    have hPs : 0 < ord2 P (residueRatio x₀ u) := by exact_mod_cast (div_pos_iff_of_pos_right hValPos).1 hpos
    have hOneLeVal : (1 : ℝ) ≤ ord2 P (residueRatio x₀ u) := by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right hOneLeVal hValPos.le

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
