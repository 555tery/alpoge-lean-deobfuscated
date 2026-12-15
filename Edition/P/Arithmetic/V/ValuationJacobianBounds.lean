/- Reading edition
Relates a normalized derivation determinant to the raw Jacobian determinant under unit
valuations, lifts a pair coordinate hypothesis to a tuple bound, and proves a valuation
Jacobian bound statement.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Arithmetic.P.PairHeightTransferPreliminaries
import P.Arithmetic.B.BoundedPairLogJacobianSize
import P.Arithmetic.S.ShiftedJacobianSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (alg_of_size_mono2)

namespace ValuationJacobianBound

theorem log_jacobian_eq_jacobian_div_prod2 (P : Pair) (u : Fin P.n → P.K) : P.logJacobian2 u = jacobianDet4 P.shiftDerivation u / ∏ i, u i := by
  unfold Pair.logJacobian2 jacobianDet4
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem valuation_log_jacobian_eq (P : Pair) (O : ValuationSubring P.K) {u : Fin P.n → P.K}
    (hu : ∀ l, O.valuation (u l) = 1) : O.valuation (P.logJacobian2 u) = O.valuation (jacobianDet4 P.shiftDerivation u) := by
  rw [log_jacobian_eq_jacobian_div_prod2, map_div₀, map_prod]
  simp [hu]

theorem jacobian_mem_of_deriv_mem {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K) (D : Fin n → Derivation ℚ K K)
    {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O) (hu : ∀ l, u l ∈ O) : jacobianDet4 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : jacobianDet4 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem has_point_expansion_mono {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : HasBoundedFieldGenerators g z) :
    HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => alg_of_size_mono2 h (hw l), hgen⟩

theorem coord_tuple_bound_of_pair {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : PairBounded2 g P T) :
    HasBoundedFieldGenerators (g + 1) (P.x ∘ T) :=
  ⟨h.2.1, (LogJacobianWitnessAssembly.dimension_le_of_pair_bounded h).trans (Nat.le_succ g), P.M + 1, by have := h.1; omega, P.x,
    fun b => alg_of_size_mono2 (Nat.le_succ g) (h.2.2.1 b), P.auxProof⟩

theorem bounded_monomial_one4 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : Bounded2 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end ValuationJacobianBound

open ValuationJacobianBound in
theorem valuation_jacobian_bound : ValuationJacobianBound := by
  intro hRefinement G G' hG hS hRb hSt g P T e s t b O u hR hTMem8 hu hunit
  obtain ⟨hBControl, hDual3, -, he, ht, hb, hNonneg6, hreg⟩ := hR
  obtain ⟨huLeft, hJNonneg⟩ := hu
  have hGood := hG.1
  have hInd2 : ∀ i, g ≤ G^[i] g := fun i => hGood.le_growth_iterate i g
  have hg1 : ∀ i, 1 ≤ i → g + 1 ≤ G^[i] g := fun i hi => by have := hGood.add_le_iterate i g; omega
  have hn : P.n ≤ g := LogJacobianWitnessAssembly.dimension_le_of_pair_bounded hBControl
  let E := TruncatedLogJacobianTransfer.independentParameterFieldOfPair P T hBControl.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have hInputNeZero : jacobianDet4 P.shiftDerivation u ≠ 0 := fun h => hJNonneg (by rw [log_jacobian_eq_jacobian_div_prod2, h, zero_div])
  obtain ⟨hind, D, hDStep, hchain⟩ := (hRefinement P.K P.n P.shiftDerivation u).2 hInputNeZero
  have hUpdate := (hRefinement P.K P.n D u).1 hDStep
  obtain ⟨hStepBound15, hStepError⟩ := hRb (g + 1) P.K P.n (P.x ∘ T) u (coord_tuple_bound_of_pair hBControl) hind
    fun l => alg_of_size_mono2 (Nat.le_succ g) (huLeft l)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (hS.1 E g b b hb hb).2.2.2.2.2 m hm
  have hFrameCond : ∀ l, E.StructuralData (G g) fun i => P.shiftDerivation l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn.trans (hGood.lowerTail g).le, by rw [hcard]; exact hn.trans (hGood.lowerTail g).le,
      fun i => ?_⟩
    change AlgOfSize2 (G g) (P.x ∘ T) (P.shiftDerivation l (P.x (T i)))
    rw [hDual3 i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have hIndexJ : AlgOfSize2 (G^[3] g) (P.x ∘ T) (jacobianDet4 P.shiftDerivation u) :=
    (hS.2.1 E (G (G g)) (Fin P.n)).2 (Matrix.of fun i j => P.shiftDerivation j (u i))
      (by rw [Fintype.card_fin]; exact hn.trans (hInd2 2))
      fun i l => hS.2.2.2.2.2.2.2.1 E (G g) (P.shiftDerivation l) (u i) (hFrameCond l) (alg_of_size_mono2 (hGood.lowerTail g).le (huLeft i))
  have hc : AlgOfSize2 (G^[4] g) (P.x ∘ T) (b * jacobianDet4 P.shiftDerivation u ^ e) := by
    have hw : ∀ l, AlgOfSize2 (G^[3] g) E.y (![b, jacobianDet4 P.shiftDerivation u] l) := by
      intro l
      fin_cases l
      · exact alg_of_size_mono2 (hInd2 3) hb
      · exact hIndexJ
    have hMon : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, jacobianDet4 P.shiftDerivation u] (1 : MvPolynomial (Fin 2) ℤ) * (b * jacobianDet4 P.shiftDerivation u ^ e) =
        aeval ![b, jacobianDet4 P.shiftDerivation u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hS.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw ⟨X 0 * X 1 ^ e, 1, bounded_monomial_one4 _ hMon ?_,
      bounded_monomial_one4 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hGood.add_le_iterate 3 g
    omega
  have hGLeIterate : G (g + 1) ≤ G^[5] g :=
    (hGood.1 (hg1 4 (by norm_num))).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have hcu : AlgOfSize2 (G^[5] g) u (b * jacobianDet4 P.shiftDerivation u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (hStepError (G^[4] g) (hg1 4 (by norm_num)) _).1 hc
  have htu : ∀ j, AlgOfSize2 (G^[5] g) u (t j) := fun j =>
    alg_of_size_mono2 hGLeIterate ((hStepError (g + 1) le_rfl (t j)).1 (alg_of_size_mono2 (Nat.le_succ g) (ht j)))
  by_cases hCases : ∃ x ∈ O, AlgOfSize2 (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, hXIntegral, hxs, j, hxj⟩ := hCases
    right
    have hxb : AlgOfSize2 (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hStepError _ ((hg1 6 (by norm_num)).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, hDivisor, hBoundE2⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ AlgOfSize2 (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, alg_of_size_mono2 (hGood.iterate_growth_le_tower (by norm_num) le_rfl) hxb⟩
      · have hValLtOne8 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hXIntegral) hx1
        have hA := hS.1 E (G^[7] g) x x hxb hxb
        have h1 : AlgOfSize2 (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have hFirst := hA.2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at hFirst
          exact hFirst
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ hValLtOne8, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (hS.1 E (G^[8] g) 1 x h1 (alg_of_size_mono2 (hGood.iterate_growth_le_tower (by norm_num) le_rfl) hxb)).1
    have hUnit3 : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have hUpdate6 : jacobianDet4 P.shiftDerivation (Function.update u j y) = D j x * jacobianDet4 P.shiftDerivation u := by
      rw [hchain (Function.update u j y), hUpdate j y, hDivisor]
    have hCoeff2 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.logJacobian2 u) < O.valuation (P.logJacobian2 (Function.update u j y)) := by
      rw [valuation_log_jacobian_eq P O hunit, valuation_log_jacobian_eq P O hUnit3, hUpdate6, map_mul]
      have hpos : 0 < O.valuation (jacobianDet4 P.shiftDerivation u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 hInputNeZero
      simpa using mul_lt_mul_of_pos_right hCoeff2 hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, hUnit3, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using alg_of_size_mono2 (hG.le le_rfl (by norm_num : 9 ≤ 99)) hBoundE2
      · simpa [hl] using alg_of_size_mono2 (hG.le (hInd2 0) (by norm_num)) (huLeft l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at hCases
    by_cases hWitness : 1 ≤ O.valuation (b * P.logJacobian2 u ^ e)
    · exact Or.inl hWitness
    exfalso
    push_neg at hWitness
    have hvc : O.valuation (b * jacobianDet4 P.shiftDerivation u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← valuation_log_jacobian_eq P O hunit, ← map_pow, ← map_mul]
    have hOu : ContainsCoords O u := ⟨hTMem8.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', hDivEq2, hDifferentials, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * jacobianDet4 P.shiftDerivation u ^ e)
      (has_point_expansion_mono hGLeIterate hStepBound15) hDStep hOu (mul_ne_zero hNonneg6 (pow_ne_zero _ hInputNeZero)) hcu hvc hCases
    have hDom4 : ContainsCoords O' t := ⟨fun q => by simpa using hDivEq2.1 q, fun j => (hdom _ (htu j)).1 (hTMem8.2 j)⟩
    obtain ⟨u', hUnitAlg, hu'v⟩ := hreg O' hDivEq2 hDom4
    have hc' := (hdom _ hcu).2 hvc
    have hLow3 : O'.valuation (jacobianDet4 D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (jacobian_mem_of_deriv_mem O' D hDifferentials fun l => (O'.valuation_le_one_iff _).1 (hUnitAlg l).le)
    have heq : O'.valuation (b * P.logJacobian2 u' ^ e) =
        O'.valuation (b * jacobianDet4 P.shiftDerivation u ^ e) * O'.valuation (jacobianDet4 D u') ^ e := by
      rw [map_mul, map_pow, valuation_log_jacobian_eq P O' hUnitAlg, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.logJacobian2 u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hLow3 e)) hc'
    exact absurd hu'v (not_le.2 hlt)


end ArithmeticCore.ProofSteps
