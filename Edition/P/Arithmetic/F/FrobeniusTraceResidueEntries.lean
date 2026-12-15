/- Reading edition
Defines trace entries built from weighted differentials over a reduced line coordinate,
and expresses the Frobenius matrix entries as sums of residues of these traces using
degree bounds on Witt polynomials.
-/

module
public import P.Arithmetic.W.WittChartRealizationsAndBasisPairings
public import P.Arithmetic.R.ResidueTraceFormula
public import P.Arithmetic.B.BranchFiberSumVanishing

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {b : ChartBranchData s A} {x : WittPoint p A}

omit [Fact p.Prime] in
private theorem wittPoly_natDegree_le {R : Type} [CommRing R] (w : WittVector p R) :
    (Difference.wittChartPolynomial p w).natDegree ≤ p := by
  unfold Difference.wittChartPolynomial Difference.signedWittAddCorrection
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := (Finset.mem_Ioo.1 hm).2
  refine natDegree_mul_le.trans ?_
  have h1 : (((p.choose m / p : ℕ) : (R)[X]) * (X - C (w.coeff 0)) ^ m).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast, zero_add]
    refine natDegree_pow_le.trans ?_
    have := natDegree_X_sub_C_le (w.coeff 0)
    nlinarith
  have h2 : (C (w.coeff 0) ^ (p - m)).natDegree = 0 := by rw [← C_pow, natDegree_C]
  omega

private theorem evalTrunc_eq_aeval_wittPoly {k K : Type} [Field k] [Field K] [Algebra k K] (w : WittVector p k) (t : K) :
    wittShiftCorrection (trunc w) t = aeval t (Difference.wittChartPolynomial p w) := by
  simp only [wittShiftCorrection, Difference.wittChartPolynomial, Difference.signedWittAddCorrection, ArithmeticCore.FrobeniusProjectiveFiltration.signedWittAddCorrection, firstCoeff_trunc, secondCoeff_trunc, map_add,
    map_neg, map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
  congr 2
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem trace_congr_intermediateField2 {k K : Type} [Field k] [Field K] [Algebra k K] {M M' : IntermediateField k K}
    (e : M = M') (y : K) : algebraMap M K (Algebra.trace M K y) = algebraMap M' K (Algebra.trace M' K y) := by
  subst e
  rfl

namespace WittChartRealization

variable (C : WittChartRealization b x)

abbrev reducedLineCoord : C.saturated_of_lift_base.K := (b.filtrationRingMap x.residueMap8).branchParameter C.saturated_of_lift_base

def weightedTraceEntry (u : PrimeCoordinates.PrimeFieldClosure p) (i j : WeightedBasisIndex s.σ.g) (m : ℕ) : (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ :=
  Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
    (u • (C.indexedComponent i ^ m * C.indexedComponent j) / derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ C.reducedLineCoord ^ (p + 1))

variable (hb : b.Valid2)
include hb

theorem reducedLineCoord_separating : IsSeparatingElement (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord :=
  ((hb.map x.residueMap8).branch_conditions C.saturated_of_lift_base).is_separating_parameter2

theorem frobeniusEntry_eq_residue_sum (hp : s.σ.chartDegree2 * s.β.d < p)
    {res : PrimeCoordinates.PrimeFieldClosure p → (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ →ₗ[PrimeCoordinates.PrimeFieldClosure p] PrimeCoordinates.PrimeFieldClosure p}
    (hres : ∀ a g, residueSum (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord (fiberSupportedValue C.reducedLineCoord a g) =
      res a (Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K g))
    (u : PrimeCoordinates.PrimeFieldClosure p) {i j : WeightedBasisIndex s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) (l₀ : Fin s.β.r) :
    u * C.basisPairing i j m = ∑ l, res ((x (b.value2 l)).coeff 0) (C.weightedTraceEntry u i j m *
      aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord)
        (Difference.wittChartPolynomial p (x (b.value2 l)) - Difference.wittChartPolynomial p (x (b.value2 l₀)))) := by
  classical
  have hk : NonzeroNatCastsThrough (PrimeCoordinates.PrimeFieldClosure p) (s.σ.chartDegree2 * s.β.d) := nonzero_nat_casts_of_lt_char _ hp
  have hDeg5 : s.β.d < p := by
    have hAuxBound : 8 ≤ s.σ.chartDegree2 := by
      have := s.σ.two_le
      unfold RectangleRepresentation.chartDegree2
      omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hp
  have hd : ((s.β.d : ℕ) : PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := nonzero_nat_casts_of_lt_char _ hDeg5 _ s.β.d_pos le_rfl
  have hf := C.basis_product_mem_pluricanonical hm
  have hW := C.representation3.functional_eq_sum_branch_values (hb.map x.truncatedRealization).branch hk C.family (C.base_val_eq_origin ▸ hf)
  rw [reduced_branch_eq, C.base_val_eq_origin] at hW
  have hVal2 : ∀ l, BranchSetup.branchValue (b.filtrationRingMap x.truncatedRealization).branch l = trunc (x (b.value2 l)) :=
    fun _ => rfl
  simp only [hVal2, firstCoeff_trunc, evalTrunc_eq_aeval_wittPoly] at hW
  have h0 := ((hb.map x.residueMap8).branch_conditions C.saturated_of_lift_base).sum_fiber_polynomial_terms_eq_zero
    ((b.filtrationRingMap x.residueMap8).base_parameter_separating C.saturated_of_lift_base) hd hf (wittPoly_natDegree_le (x (b.value2 l₀)))
  have hResidue8 : ∀ l, (b.filtrationRingMap x.residueMap8).value2 l = (x (b.value2 l)).coeff 0 := fun _ => rfl
  simp only [hResidue8] at h0
  have hStepError : ∀ (g : C.saturated_of_lift_base.K) (E : (PrimeCoordinates.PrimeFieldClosure p)[X]),
      Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K (g * aeval C.reducedLineCoord E) =
        Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K g *
          aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord) E := by
    intro g E
    have hE : aeval C.reducedLineCoord E = algebraMap (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
        (aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord) E) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [hE, mul_comm g, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hmt : C.weightedTraceEntry u i j m = u • Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
      (C.indexedComponent i ^ m * C.indexedComponent j / derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ C.reducedLineCoord ^ (p + 1)) := by
    rw [weightedTraceEntry, smul_div_assoc, LinearMap.map_smul_of_tower]
  simp only [hres, hStepError] at h0
  rw [basisPairing, hW, hmt]
  simp only [hres, hStepError]
  have key : ∀ l, res ((x (b.value2 l)).coeff 0) (u • Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
      (C.indexedComponent i ^ m * C.indexedComponent j / derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ C.reducedLineCoord ^ (p + 1)) *
        aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord)
          (Difference.wittChartPolynomial p (x (b.value2 l)) - Difference.wittChartPolynomial p (x (b.value2 l₀)))) =
      u * res ((x (b.value2 l)).coeff 0) (Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
        (C.indexedComponent i ^ m * C.indexedComponent j / derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ C.reducedLineCoord ^ (p + 1)) *
          aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord) (Difference.wittChartPolynomial p (x (b.value2 l)))) -
      u * res ((x (b.value2 l)).coeff 0) (Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
        (C.indexedComponent i ^ m * C.indexedComponent j / derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ C.reducedLineCoord ^ (p + 1)) *
          aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord) (Difference.wittChartPolynomial p (x (b.value2 l₀)))) := by
    intro l
    simp only [map_sub, mul_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
    mul_zero, sub_zero]

theorem weightedTraceEntry_mul_eq_aeval (sc : ExtendedBasisIndex s.σ.g → PrimeCoordinates.PrimeFieldClosure p) {i j : WeightedBasisIndex s.σ.g} {m : ℕ}
    (hm : i.1.1 * m + j.1.1 = p + 1) (v : MarkedBranchSet (Fin s.β.r)) {Q : (PrimeCoordinates.PrimeFieldClosure p)[X]}
    (hQ : Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮(b.filtrationRingMap x.residueMap8).lineParameter2 C.saturated_of_lift_base (.inr v)⟯ C.saturated_of_lift_base.K
        ((b.filtrationRingMap x.residueMap8).extendedFrameValues C.saturated_of_lift_base sc (.inr v) (.inl i) ^ m *
          (b.filtrationRingMap x.residueMap8).extendedFrameValues C.saturated_of_lift_base sc (.inr v) (.inl j)) =
      aeval (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) ((b.filtrationRingMap x.residueMap8).lineParameter2 C.saturated_of_lift_base (.inr v))) Q)
    {a : Fin s.β.r → PrimeCoordinates.PrimeFieldClosure p} (ha : a = fun l => (x (b.value2 l)).coeff 0) {T : (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯}
    (hT : T = (AdjoinSimple.gen (PrimeCoordinates.PrimeFieldClosure p) C.reducedLineCoord - algebraMap _ _ (a v.1.2.1)) /
      algebraMap _ _ (a v.1.2.2 - a v.1.2.1)) :
    C.weightedTraceEntry (sc (.inl i) ^ m * sc (.inl j)) i j m * algebraMap _ _ (a v.1.2.2 - a v.1.2.1) ^ (p + 1) *
      aeval T (markedSetPolynomial (Difference.differenceRatio a) v) ^ (p + 1) = aeval T Q := by
  subst ha
  beta_reduce at hT ⊢
  have hb' := hb.map x.residueMap8
  have hinj := (hb'.branch_conditions C.saturated_of_lift_base).injective
  have hρ : (x (b.value2 v.1.2.2)).coeff 0 - (x (b.value2 v.1.2.1)).coeff 0 ≠ 0 :=
    sub_ne_zero.2 fun e => v.2.1 (hinj e).symm
  have hCompactSupport : algebraMap (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.K
      ((x (b.value2 v.1.2.2)).coeff 0 - (x (b.value2 v.1.2.1)).coeff 0) ≠ 0 :=
    (_root_.map_ne_zero _).2 hρ
  have hRewrite3 : (b.filtrationRingMap x.residueMap8).lineParameter2 C.saturated_of_lift_base (.inr v) =
      (C.reducedLineCoord - algebraMap (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.K ((x (b.value2 v.1.2.1)).coeff 0)) /
        algebraMap (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.K ((x (b.value2 v.1.2.2)).coeff 0 - (x (b.value2 v.1.2.1)).coeff 0) :=
    hb'.branch_line_coordinate_eq C.saturated_of_lift_base v
  have htT : C.reducedLineCoord = (b.filtrationRingMap x.residueMap8).lineParameter2 C.saturated_of_lift_base (.inr v) *
      algebraMap (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.K ((x (b.value2 v.1.2.2)).coeff 0 - (x (b.value2 v.1.2.1)).coeff 0) +
        algebraMap (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.K ((x (b.value2 v.1.2.1)).coeff 0) := by
    rw [hRewrite3, div_mul_cancel₀ _ hCompactSupport, sub_add_cancel]
  have hadj : (PrimeCoordinates.PrimeFieldClosure p)⟮(b.filtrationRingMap x.residueMap8).lineParameter2 C.saturated_of_lift_base (.inr v)⟯ =
      (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ := by
    refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
    · rw [hRewrite3]
      exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
    · rw [htT]
      exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
  have hTLeSq : algebraMap (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K T =
      (b.filtrationRingMap x.residueMap8).lineParameter2 C.saturated_of_lift_base (.inr v) := by
    rw [hT, map_div₀, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, hRewrite3]
  have hDual7 : derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ ((b.filtrationRingMap x.residueMap8).lineParameter2 C.saturated_of_lift_base (.inr v)) ≠ 0 :=
    (isSeparating_iff_derivative_ne_zero ((b.filtrationRingMap x.residueMap8).base_parameter_separating C.saturated_of_lift_base)).1 (hb'.line_coordinate_separating C.saturated_of_lift_base _)
  have hDNe : derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ C.reducedLineCoord =
      algebraMap (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.K ((x (b.value2 v.1.2.2)).coeff 0 - (x (b.value2 v.1.2.1)).coeff 0) *
        derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ ((b.filtrationRingMap x.residueMap8).lineParameter2 C.saturated_of_lift_base (.inr v)) := by
    conv_lhs => rw [htT]
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  have hμ : (b.filtrationRingMap x.residueMap8).lineDenominatorValue C.saturated_of_lift_base (.inr v) = algebraMap (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
      (aeval T (markedSetPolynomial (Difference.differenceRatio fun l => (x (b.value2 l)).coeff 0) v)) := by
    rw [hb'.branch_line_multiplier_eq, ← aeval_algebraMap_apply, hTLeSq]
    rfl
  have uniformly_approximable_translates := eq_div_of_mul_eq (pow_ne_zero _ hDual7) (hb'.extendedFrameValues_basis_identity C.saturated_of_lift_base sc (.inr v) i)
  have generalPosition_apply := eq_div_of_mul_eq (pow_ne_zero _ hDual7) (hb'.extendedFrameValues_basis_identity C.saturated_of_lift_base sc (.inr v) j)
  have hK : (b.filtrationRingMap x.residueMap8).extendedFrameValues C.saturated_of_lift_base sc (.inr v) (.inl i) ^ m *
      (b.filtrationRingMap x.residueMap8).extendedFrameValues C.saturated_of_lift_base sc (.inr v) (.inl j) =
      ((sc (.inl i) ^ m * sc (.inl j)) • (C.indexedComponent i ^ m * C.indexedComponent j) /
        derivativeWrt (PrimeCoordinates.PrimeFieldClosure p) C.saturated_of_lift_base.ξ C.reducedLineCoord ^ (p + 1)) *
      algebraMap (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
        (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯
          ((x (b.value2 v.1.2.2)).coeff 0 - (x (b.value2 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (markedSetPolynomial (Difference.differenceRatio fun l => (x (b.value2 l)).coeff 0) v) ^ (p + 1)) := by
    rw [map_mul, map_pow, map_pow, ← hμ, ← IsScalarTower.algebraMap_apply, hDNe, uniformly_approximable_translates, generalPosition_apply, Algebra.smul_def, ← hm]
    simp only [div_pow, mul_pow, ← pow_mul, pow_add, map_mul, map_pow, indexedComponent]
    field_simp
  have hStepError : Algebra.trace (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K
      ((b.filtrationRingMap x.residueMap8).extendedFrameValues C.saturated_of_lift_base sc (.inr v) (.inl i) ^ m *
        (b.filtrationRingMap x.residueMap8).extendedFrameValues C.saturated_of_lift_base sc (.inr v) (.inl j)) =
      C.weightedTraceEntry (sc (.inl i) ^ m * sc (.inl j)) i j m *
        (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯
          ((x (b.value2 v.1.2.2)).coeff 0 - (x (b.value2 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (markedSetPolynomial (Difference.differenceRatio fun l => (x (b.value2 l)).coeff 0) v) ^ (p + 1)) := by
    rw [hK, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  apply (algebraMap (PrimeCoordinates.PrimeFieldClosure p)⟮C.reducedLineCoord⟯ C.saturated_of_lift_base.K).injective
  rw [mul_assoc, ← hStepError, trace_congr_intermediateField2 hadj.symm, hQ, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen, ← aeval_algebraMap_apply, hTLeSq]

end WittChartRealization

end ArithmeticCore.FrobeniusProjectiveFiltration
