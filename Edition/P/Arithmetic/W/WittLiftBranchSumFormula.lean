/- Reading edition
Defines a correction from two Witt coefficients and a function supported over a chosen
value, then expresses the lift functional as a sum over branches.
-/

module
public import P.Arithmetic.R.RegularWittLiftFunctional
public import P.Arithmetic.W.WittLiftNormalizedCoordinateBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial WittTwo
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K]

def wittShiftCorrection (a : WittTwo p k) (t : K) : K :=
  algebraMap k K (secondCoeff a) + signedWittAddCorrection p (t - algebraMap k K (firstCoeff a)) (algebraMap k K (firstCoeff a))

open Classical in
def fiberSupportedValue (t : K) (a : k) (f : K) : Place2 k K → K := fun P => if P.1 (t - algebraMap k K a) < 1 then f else 0

variable {M : WittCurveModel p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem lift_value_eq_witt_shift_correction {φ : M.Lift} {t : A} {a : WittTwo p k}
    (h : φ.secondCoordinate (t - algebraMap (WittTwo p k) A a) = 0) : φ.secondCoordinate t = wittShiftCorrection a (M.red t) := by
  conv_lhs => rw [← sub_add_cancel t (algebraMap (WittTwo p k) A a)]
  rw [φ.second_coord_add, h, φ.second_coord_algebraMap, map_sub, M.red_algebraMap, zero_add, wittShiftCorrection]

theorem RegularLiftFamily.functional_eq_sum_over_branch_fibers (F : RegularLiftFamily M E) (hx : IsSeparatingElement k M.base_proof)
    (hc : ∀ P : Place2 k K, M.HasLocalDifferentialWitness E P) {t : A} (ht : IsSeparatingElement k (M.red t)) {ι : Type} [Fintype ι]
    {a : ι → WittTwo p k} (ha : Function.Injective fun i => firstCoeff (a i))
    (hSecondAux8 : ∀ (i : ι) (P : Place2 k K), P.1 (M.red t - algebraMap k K (firstCoeff (a i))) < 1 →
      M.HasBoundedNormalizedSecondCoordinate E P (t - algebraMap (WittTwo p k) A (a i)) ∧
        ((P.ord2 (M.red t - algebraMap k K (firstCoeff (a i))) : ℤ) : k) ≠ 0)
    (hUpperEstimate : ∀ P : Place2 k K, 1 < P.1 (M.red t) → M.HasBoundedNormalizedSecondCoordinate E P t ∧ ((P.ord2 (M.red t) : ℤ) : k) ≠ 0)
    (hRest : ∀ P : Place2 k K, (∀ i, P.1 (M.red t - algebraMap k K (firstCoeff (a i))) = 1) → P.1 (M.red t) ≤ 1 →
      t ∈ M.regularSubalgebra2 E P ∧ differentialDivisor k (M.red t) P = 0)
    {h : K} (hh : h ∈ pluricanonicalSpace k M.base_proof (p + 1)) :
    F.liftFunctional h = ∑ i, residueSum k (M.red t) (fiberSupportedValue (M.red t) (firstCoeff (a i))
      (h / derivativeWrt k M.base_proof (M.red t) ^ (p + 1) * wittShiftCorrection (a i) (M.red t))) := by
  classical
  have hReductionBound : ∀ i, M.red (t - algebraMap (WittTwo p k) A (a i)) = M.red t - algebraMap k K (firstCoeff (a i)) :=
    fun i => by rw [map_sub, M.red_algebraMap]
  have hdt : derivativeWrt k M.base_proof (M.red t) ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 ht
  have hdi : ∀ i, derivativeWrt k M.base_proof (M.red (t - algebraMap (WittTwo p k) A (a i))) ≠ 0 := fun i => by
    rwa [hReductionBound, map_sub, Derivation.map_algebraMap, sub_zero]
  have hNonzero : ∀ i, M.red t - algebraMap k K (firstCoeff (a i)) ≠ 0 := fun i h0 => hdi i (by rw [hReductionBound, h0, map_zero])
  have hconst : ∀ (P : Place2 k K) (c : k), P.1 (algebraMap k K c) ≤ 1 := fun P c => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (P.2.2 c hc0).le
  have huniq : ∀ (P : Place2 k K) (i j : ι), P.1 (M.red t - algebraMap k K (firstCoeff (a i))) < 1 →
      P.1 (M.red t - algebraMap k K (firstCoeff (a j))) < 1 → i = j := by
    intro P i j hi hj
    refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
    have h2 : algebraMap k K (firstCoeff (a i) - firstCoeff (a j)) =
        (M.red t - algebraMap k K (firstCoeff (a j))) - (M.red t - algebraMap k K (firstCoeff (a i))) := by
      rw [map_sub]; ring
    have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
    rw [← h2, P.2.2 _ hij] at h3
    exact lt_irrefl _ h3
  obtain ⟨phiCut, hφt⟩ := M.exists_lift_second_coord_zero hdt
  choose φ hφ using fun i => M.exists_lift_second_coord_zero (hdi i)
  obtain ⟨ψ, hPsiInv, hAlgebraMapEq⟩ : ∃ ψ : Place2 k K → M.Lift,
      (∀ P i, P.1 (M.red t - algebraMap k K (firstCoeff (a i))) < 1 → ψ P = φ i) ∧
      ∀ P, (∀ i, ¬P.1 (M.red t - algebraMap k K (firstCoeff (a i))) < 1) → ψ P = phiCut := by
    refine ⟨fun P => if hP : ∃ i, P.1 (M.red t - algebraMap k K (firstCoeff (a i))) < 1 then φ hP.choose else phiCut,
      fun P i hi => ?_, fun P hP => ?_⟩
    · have hP : ∃ j, P.1 (M.red t - algebraMap k K (firstCoeff (a j))) < 1 := ⟨i, hi⟩
      simp only [hP, ↓reduceDIte]
      exact congrArg φ (huniq P _ _ hP.choose_spec hi)
    · have hP' : ¬∃ j, P.1 (M.red t - algebraMap k K (firstCoeff (a j))) < 1 := not_exists.mpr hP
      simp only [hP', ↓reduceDIte]
  have hψ : ∀ P, M.IsLocallyBoundedLift E P (ψ P) := by
    intro P
    have hex : ∃ φ' : M.Lift, M.IsLocallyBoundedLift E P φ' := ⟨F.lift P, F.isRegular P⟩
    by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (firstCoeff (a i))) < 1
    · obtain ⟨i, hi⟩ := hP
      have hb := hSecondAux8 i P hi
      rw [← hReductionBound i] at hb
      rw [hPsiInv P i hi]
      exact WittCurveModel.HasBoundedNormalizedSecondCoordinate.locally_bounded_of_second_coordinate_zero hx hb.1 hb.2 hex (hφ i)
    · rw [not_exists] at hP
      rw [hAlgebraMapEq P hP]
      by_cases hLabelBound : 1 < P.1 (M.red t)
      · exact WittCurveModel.HasBoundedNormalizedSecondCoordinate.locally_bounded_of_second_coordinate_zero hx (hUpperEstimate P hLabelBound).1 (hUpperEstimate P hLabelBound).2 hex hφt
      · rw [not_lt] at hLabelBound
        have h1 : ∀ i, P.1 (M.red t - algebraMap k K (firstCoeff (a i))) = 1 := fun i =>
          le_antisymm (P.1.map_sub_le hLabelBound (hconst P _)) (not_lt.mp (hP i))
        obtain ⟨hmem, hDivEq2⟩ := hRest P h1 hLabelBound
        refine WittCurveModel.IsLocallyBoundedLift.regular_of_vanishing_on_witness hx (F.isRegular P) hmem ?_ hφt
        have := congrArg (fun D : Divisor3 k K => D P) (differentialDivisor_change hx ht)
        simp only [Finsupp.add_apply, principal_divisor_apply, hDivEq2] at this
        rw [P.v_eq_sum_V hdt]
        congr 1
        omega
  have hfin : {P | (ψ P).secondCoordinate t ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i => finite_valuation_ne_one3 (hNonzero i)).subset fun P hP => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hno hP
    exact hP (by rw [hAlgebraMapEq P fun i => by rw [hno i]; exact lt_irrefl _, hφt])
  have hmem : ∀ i, fiberSupportedValue (M.red t) (firstCoeff (a i))
      (h / derivativeWrt k M.base_proof (M.red t) ^ (p + 1) * wittShiftCorrection (a i) (M.red t)) ∈ adeleSpace k K := fun i =>
    adeles_mem_of_finite_bad ((finite_valuation_ne_one3 (hNonzero i)).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [fiberSupportedValue, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  rw [F.lift_functional_change_parameter hx hc hh ht hψ hfin]
  refine Eq.trans ?_ (residueSum_finset_sum ht Finset.univ fun i _ => hmem i)
  congr 1
  funext P
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (firstCoeff (a i))) < 1
  · obtain ⟨i, hi⟩ := hP
    rw [Finset.sum_eq_single i]
    · simp only [fiberSupportedValue, hi, ↓reduceIte, hPsiInv P i hi, lift_value_eq_witt_shift_correction (hφ i)]
    · intro j _ hji
      have hj : ¬P.1 (M.red t - algebraMap k K (firstCoeff (a j))) < 1 := fun hj => hji (huniq P j i hj hi)
      simp only [fiberSupportedValue, hj, ↓reduceIte]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · rw [not_exists] at hP
    rw [hAlgebraMapEq P hP, hφt, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => by simp only [fiberSupportedValue, hP i, ↓reduceIte]).symm

end ArithmeticCore.FrobeniusProjectiveFiltration
