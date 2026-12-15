/- Reading edition
Shows that specialization preserves chart ratios, shifts, weights and coefficients, then
transports the weighted logarithmic Jacobian expansion of each minor.
-/

module
public import P.Consequences.C.ChartMinorExpansionAndIndependence
public import P.Vojta.P.PeriodRepresentationSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightBoundStatement.WeightedCopyFamily
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.importedCharts.AdmissibleBounds

private theorem aeval_int_mem_subring {K σ : Type} [Field K] (A : Subring K) (u : σ → K) (hu : ∀ i, u i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval u P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hu i)

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : WeightedCopyFamily r p γ K)
  {F : Type} [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {c : γ → F} {x : Fin (r + 1) → F}
  (hA : ∀ i, X.W i ∈ z.A) (hCoeffAux4 : ∀ i, (X.W i)⁻¹ ∈ z.A) (hValEq14 : ∀ i, z.val (X.W i) = Sum.elim c x i)
include hA hCoeffAux4 hValEq14

theorem val_coord (l : Fin (r + 1)) : z.val (X.coord5 l) = x l := hValEq14 (.inr l)

theorem ratio_mem (b l : Fin (r + 1)) : X.ratio_const_of_sq_eq b l ∈ z.A := by
  rw [ratio_const_of_sq_eq, div_eq_mul_inv]; exact mul_mem (hA _) (hCoeffAux4 _)

theorem val_ratio (b l : Fin (r + 1)) : z.val (X.ratio_const_of_sq_eq b l) = specializedRatio x b l := by
  rw [ratio_const_of_sq_eq, div_eq_mul_inv, coord5, coord5, mem_and_val_mul z (hA (.inr l)) (hCoeffAux4 (.inr b)),
      hValEq14 (.inr l), specializedRatio, div_eq_mul_inv]
  show _ = x l * (x b)⁻¹
  by_cases hb : X.coord5 b = 0
  · have hxb : x b = 0 := by rw [← X.val_coord z hA hCoeffAux4 hValEq14, hb, val_zero2]
    rw [show X.W (.inr b) = 0 from hb, inv_zero, val_zero2, hxb, inv_zero]
    rfl
  · rw [(val_inv_and_ne_zero3 z (hA _) (hCoeffAux4 _) hb).1, hValEq14 (.inr b)]
    rfl

theorem shifted_ratio_mem (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.shiftedRatio3 b ε l ∈ z.A := by
  unfold shiftedRatio3; split_ifs
  · exact add_mem (one_mem _) (X.ratio_mem z hA hCoeffAux4 hValEq14 b l)
  · exact X.ratio_mem z hA hCoeffAux4 hValEq14 b l

theorem val_shifted_ratio (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.shiftedRatio3 b ε l) = X.specializedShiftedRatio x b ε l := by
  unfold shiftedRatio3 specializedShiftedRatio; split_ifs
  · rw [mem_and_val_add z (one_mem _) (X.ratio_mem z hA hCoeffAux4 hValEq14 b l), val_one2, X.val_ratio z hA hCoeffAux4 hValEq14]
  · exact X.val_ratio z hA hCoeffAux4 hValEq14 b l

theorem weight_mem (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.lossWeight b ε l ∈ z.A := by
  unfold lossWeight; split_ifs
  · exact one_mem _
  · exact X.shifted_ratio_mem z hA hCoeffAux4 hValEq14 b ε l

theorem val_weight (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.lossWeight b ε l) = X.specializedWeight x b ε l := by
  unfold lossWeight specializedWeight; split_ifs
  · exact val_one2 z
  · exact X.val_shifted_ratio z hA hCoeffAux4 hValEq14 b ε l

theorem coeff_mem3 (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : X.coeff b i l ∈ z.A := by
  refine aeval_int_mem_subring z.A _ (fun a => ?_) _
  rcases a with j | j
  · exact hA _
  · exact X.ratio_mem z hA hCoeffAux4 hValEq14 b j

theorem val_coeff (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) :
    z.val (X.coeff b i l) = X.specializedCoeff c x b i l := by
  have hm : ∀ a, Sum.elim (fun j => X.W (.inl j)) (X.ratio_const_of_sq_eq b) a ∈ z.A := fun a => by
    rcases a with j | j
    · exact hA _
    · exact X.ratio_mem z hA hCoeffAux4 hValEq14 b j
  have he : (fun a => z.val (Sum.elim (fun j => X.W (.inl j)) (X.ratio_const_of_sq_eq b) a)) = Sum.elim c (specializedRatio x b) := by
    funext a
    rcases a with j | j
    · exact hValEq14 (.inl j)
    · exact X.val_ratio z hA hCoeffAux4 hValEq14 b j
  rw [coeff, (aeval_mem_and_val_aeval27 z _ hm _).2, specializedCoeff, he]

theorem val_chart_tuple (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    z.val (X.eventual_base_mem b ε φ a) = X.specializedChartTuple c x b ε φ a := by
  rcases a with j | t
  · exact hValEq14 (.inl j)
  · exact X.val_shifted_ratio z hA hCoeffAux4 hValEq14 b ε (φ t)

theorem val_minor_eq_sum_log_jacobians (hX : X.satisfiesStageHypotheses g) {shiftDerivation :
    Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hDerivative : X.IsAdaptedDerivationBasis shiftDerivation)
    (hIndexJ : ∀ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem β.1 β.2.1 β.2.2) ∈ z.A)
    (b : Fin (r + 1)) (hb : x b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    z.val (X.f s) = ∑ φ : X.T → Fin (r + 1), (∏ t, X.specializedCoeff c x b (X.J s t) (φ t) * X.specializedWeight x b ε (φ t)) *
      (∏ j : X.U, c j) * z.val (ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem b ε φ)) := by
  have hXiAux2 : X.coord5 b ≠ 0 := fun h => hb (by rw [← X.val_coord z hA hCoeffAux4 hValEq14, h, val_zero2])
  have hP : ∀ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.lossWeight b ε (φ t)) ∈ z.A := fun φ =>
    prod_mem fun t _ => mul_mem (X.coeff_mem3 z hA hCoeffAux4 hValEq14 _ _ _) (X.weight_mem z hA hCoeffAux4 hValEq14 _ _ _)
  have hU : (∏ j : X.U, X.W (.inl j)) ∈ z.A := prod_mem fun j _ => hA _
  rw [X.minor_eq_sum_log_jacobians hX hDerivative b hXiAux2 ε s, val_sum6 z _ _ fun φ => mul_mem (mul_mem (hP φ) hU) (hIndexJ (b, ε, φ))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mem_and_val_mul z (mul_mem (hP φ) hU) (hIndexJ (b, ε, φ)), mem_and_val_mul z (hP φ) hU,
    val_prod_of_mem3 z _ _ fun t => mul_mem (X.coeff_mem3 z hA hCoeffAux4 hValEq14 _ _ _) (X.weight_mem z hA hCoeffAux4 hValEq14 _ _ _),
    val_prod_of_mem3 z _ _ fun j => hA _]
  congr 2
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [mem_and_val_mul z (X.coeff_mem3 z hA hCoeffAux4 hValEq14 _ _ _) (X.weight_mem z hA hCoeffAux4 hValEq14 _ _ _),
      X.val_coeff z hA hCoeffAux4 hValEq14, X.val_weight z hA hCoeffAux4 hValEq14]
  · exact Finset.prod_congr rfl fun j _ => hValEq14 _

end ArithmeticResults.LogCotangent2.LocalHeightBoundStatement.WeightedCopyFamily
