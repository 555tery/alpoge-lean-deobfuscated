/- Reading edition
Relates Witt coordinate weights to scaled weights via powers of p, bounds pair products
and triangular factorizations, then combines homogenization, substitution, inverse-power
and relation coefficient laws to derive the relation product transfer.
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions
import P.Arithmetic.E.ExtendedSystemHeightAndWeightBounds
import P.Arithmetic.M.MonomialSupportSpanAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2 ConstantTuple2.CoverStage

namespace Factorization2
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem coord_weight_mul {L : Type} (v : CoordIndex fun _ : L => m + 1) : coordWeight p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [coordWeight]
  field_simp
  ring

theorem indexWeight_mul_pow_eq_scaled (a : WittMultiIndex fun _ : ExtendedIndex2 ι φ s => m + 1) :
    indexWeight p (extendedWeight (m + 1) k τ) a * (p : ℝ) ^ m = scaledCoordWeight p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight, scaledCoordWeight]
  | add a b ha hb => rw [multiIndexWeight_add, add_mul, ha, hb, scaledCoordWeight, scaledCoordWeight, scaledCoordWeight, map_add, Nat.cast_add]
  | single v c =>
    have e : extendedWeight (m + 1) k τ v.1.1 = extendedWeightNat (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [extendedWeight, extendedWeightNat]
    rw [SevenSlotEmbedding.multiIndexWeight_single, scaledCoordWeight, Finsupp.weight_single, mul_assoc, mul_assoc, coord_weight_mul, e, smul_eq_mul]
    push_cast
    rfl

theorem mem_scaledWeightAtMost_iff {N : ℕ} {F : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1} :
    F ∈ scaledWeightAtMost p K (m + 1) k τ N ↔ F ∈ weightAtMost p _ K (extendedWeight (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show scaledCoordWeight p (m + 1) k τ a ≤ N ↔ indexWeight p _ a ≤ _
  rw [le_div_iff₀ hp, indexWeight_mul_pow_eq_scaled, Nat.cast_le]

theorem dehomogenize_mem_scaledWeightAtMost {N : ℕ} {T : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1} (h : T ∈ scaledWeightExact p K (m + 1) k τ N) :
    dehomogenize6 K (m + 1) m.succ_pos T ∈ scaledWeightAtMost p K (m + 1) k τ N := by
  classical
  have key := (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => m + 1) =>
      ((extendedWeightNat (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).aeval_mem_of_homogeneous (WittAuxiliary.C_mem_weightFiltration _)
    (fun v => ((extendedWeightNat (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => dehomogenize6 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [dehomogenize6, aeval_X]
      split_ifs
      · exact WittAuxiliary.weightFiltration_monotone _ (Int.natCast_nonneg _) (WittAuxiliary.Filtration2.one _)
      · exact WittAuxiliary.X_mem_weightFiltration _ v)
    fun a ha => by rw [WittAuxiliary.weight_nat_cast]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => dehomogenize6 K (m + 1) m.succ_pos (X v)) T = dehomogenize6 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WittAuxiliary.mem_weightFiltration_iff.1 (e ▸ key) a ha
  rw [WittAuxiliary.weight_nat_cast] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def rightSummand (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem eval_pairProduct_mem_weights {x : ℝ} {B : CoordPolynomial K fun _ : κ => m + 1} (h : B ∈ weightAtLeast p _ K 1 1 ⊓ weightAtMost p _ K 1 x) :
    ev K _ (fun i => wittVariables p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * wittVariables p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      weightAtLeast p _ K (indicatorWeight2 (rightSummand κ)) 1 ⊓ weightAtMost p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨CoverStage.map_mem_of_support_monomials_mem2 _ fun a ha => ?_, SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WittAuxiliary.HasWittDegreeBound (vanishingFiltration (fun _ : κ ⊕ κ => m + 1) K (m + 1) (rightSummand κ) (0 : CoordinateFamily p _ K))
        (if y ∈ rightSummand κ then -1 else 0) m (wittVariables p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := sub_const_vanishing_degree_bound (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (rightSummand κ) (0 : CoordinateFamily p _ K) y
        (Nat.lt_succ_self m)
      simpa [CoordinateFamily.map] using this
    have h1 := SevenSlotEmbedding.translate_ev_monomial_mem_weightAtLeast (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).of_eq2 (by simp [rightSummand])) a
    rw [translate_witt_zero, AlgHom.id_apply] at h1
    exact mem_weightedDegGeOne.2 fun b hb => (mem_weightedDegGeOne.1 h.1 a ha).trans (mem_weightedDegGeOne.1 h1 b hb)
  · exact ((genericWitt_degreeBound (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (genericWitt_degreeBound (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).of_eq2 (by simp)

theorem exists_triangular_factorization {b : CoordinateFamily p κ (CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1)}
    {r : CoordinateFamily p (RelationIndex κ φ s) (CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ scaledWeightAtMost p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = pairGradingTwist ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ scaledWeightExact p K (m + 1) k τ (e i * p ^ j))
    (a : WittMultiIndex fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1) (a' : WittMultiIndex fun _ : RelationIndex κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (dehomogenize6 K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        dehomogenize6 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ scaledWeightExact p K (m + 1) k τ N ∧ indexWeight p 1 a' = indexWeight p (indicatorWeight2 (rightSummand κ)) a ∧
      (N : ℝ) ≤ c * indexWeight p 1 a * (p : ℝ) ^ m ∧
      β ∈ weightAtMost p _ K (extendedWeight (m + 1) k τ) (m * indexWeight p 1 a) ∧ β ∈ weightAtMost p _ K 1 (m * indexWeight p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : ExtendedIndex2 ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1) ∈ weightAtMost p _ K ω x :=
    fun ω x hx => weightAtMost_mono5 hx (by simpa using pow_mem_weight_le (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : RelationIndex κ φ s => m + 1) r (monomial 0 1) ∈ scaledWeightExact p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : WittMultiIndex fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [indexWeight], by simp [indexWeight], one _ (by simp [indexWeight]), one _ (by simp [indexWeight])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, hFactorEq15, hDegBound25, hHeightBound44, hWeightBound24⟩ := hx
    obtain ⟨N', β', a'', f1, f2, hNAux, hBetaAux, haAux, hWitnessEq⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_of_mem_mul_support hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hv))
    · rw [multiIndexWeight_add, multiIndexWeight_add, hFactorEq15, hNAux]
    · rw [multiIndexWeight_add, Nat.cast_add]
      linarith
    · rw [multiIndexWeight_add, mul_add]
      exact mul_mem_weightAtMost hHeightBound44 haAux
    · rw [multiIndexWeight_add, mul_add]
      exact mul_mem_weightAtMost hWeightBound24 hWitnessEq
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := coord_weight_mul (p := p) v
    have h0 := (coord_weight_pos (p := p) v).le
    simp only [SevenSlotEmbedding.multiIndexWeight_single v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : CoordPolynomial K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_X]
    generalize hv : coordWeight p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := mem_scaledWeightAtMost_iff.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [indexWeight, indicatorWeight2, rightSummand],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_weightAtMost_iff.2 fun z hz => le_trans (le_of_eq ?_) (mem_weightAtMost_iff.1 h1 z hz)⟩
      simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : CoordIndex fun _ : RelationIndex κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have hEvalMonomial : ev K (fun _ : RelationIndex κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : CoordPolynomial K fun _ : RelationIndex κ φ s => m + 1) = X w from rfl, ev_X, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [hEvalMonomial, mul_one]; rfl, hEvalMonomial ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SevenSlotEmbedding.multiIndexWeight_single, ← hv]
        simp [indicatorWeight2, rightSummand, coordWeight, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end Factorization2
open Factorization2

theorem relation_product_transfer_of_laws (hH : HomogenizationLaws) (hΦ : SubstitutionLaws2) (hB : InversePowCoeffBounds) (hP : wittRelationCoefficientIdentities) (hR : homogeneousWittRelationCoefficients) : relationProductTransfer := by
  classical
  intro ι κ φ _ _ _ n s k hn hParam τ ρ u p _ hτ hρ
  rintro _ ⟨B, hBMem, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (PrimeCoordinates.PrimeFieldClosure p)
  have hTauBound := fun l => HeightTransferBounds.hLamSqBound (m + 1) k τ l (hτ l).2
  obtain ⟨dA, hPhiADeg⟩ := (hΦ ι φ (m + 1) s k hn τ p (PrimeCoordinates.PrimeFieldClosure p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_weightAtMost_iff.2 fun a ha => (indexWeight_mono (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (hTauBound l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (Nat.cast_nonneg _))
        simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := exists_triangular_factorization (r := relationWittFamily (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (HeightTransferBounds.weighted_degree_le_total_degree_mul _ (ρ i) _ hTauBound).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (PrimeCoordinates.PrimeFieldClosure p) (weightedDegree2 (ackermannBound2 (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have hBudgetLe : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ degreeBudget2 (m + 1) k := by
    have hPowLeFive : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := hPowLeFive 4 (by norm_num)
    have h3 := hPowLeFive 3 (by norm_num)
    have h4 := hPowLeFive 1 (by norm_num)
    rw [degreeBudget2, stageCount]
    nlinarith
  have hTwoKLe : 2 * k ≤ hSecondCoord k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [hSecondCoord]
    omega
  generalize scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k τ = Φ at dA hPhiADeg phi ⊢
  generalize hz : (Sum.elim (fun i => truncatedInversePow (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1)
    (weightedDegree2 (ackermannBound2 (m + 1) k τ) (ρ i))) fun i => WittVector.map (dehomogenize6 (PrimeCoordinates.PrimeFieldClosure p) (m + 1) m.succ_pos).toRingHom
      (relationWittFamily (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (PrimeCoordinates.PrimeFieldClosure p) _ (originalWittRelations p (m + 1) ρ) B) = ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => wittVariables p (fun _ : κ ⊕ κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (.inl i) *
        wittVariables p (fun _ : κ ⊕ κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (.inr i)) B) := by
    rw [ev_map_eq, ev_map_eq]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) B
    have t := fun y => truncate_map_ev_genericWitt (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (unitShiftedVariables p (PrimeCoordinates.PrimeFieldClosure p) (m + 1)) (hom (s := s) (ackermannBound2 (m + 1) k τ) (weightedDegree2 (ackermannBound2 (m + 1) k τ) (ρ i)) (ρ i))) :=
      WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [CoordinateFamily.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZMem⟩ : ∃ Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weightAtMost p _ _ (extendedWeight (m + 1) k τ) (degreeBudget2 (m + 1) k) ∧ HeightNormalization p _ (m + 1) k hn τ (degreeBudget2 (m + 1) k) (X * Φ A) ∈
        relationSpace p _ (m + 1) (hSecondCoord k) (relationWittFamily (s := s) p (m + 1) k τ ρ u) * weightAtMost p _ _ 1 (2 * (degreeBudget2 (m + 1) k : ℝ)) :=
    ⟨(weightAtMost p _ _ (extendedWeight (m + 1) k τ) (degreeBudget2 (m + 1) k) ⊓ (relationSpace p _ (m + 1) (hSecondCoord k) (relationWittFamily (s := s) p (m + 1) k τ ρ u) *
      weightAtMost p _ _ 1 (2 * (degreeBudget2 (m + 1) k : ℝ))).comap ({
        toFun := HeightNormalization p _ (m + 1) k hn τ (degreeBudget2 (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[PrimeCoordinates.PrimeFieldClosure p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZMem, e]
  refine CoverStage.map_mem_of_support_monomials_mem2 _ fun a ha => ?_
  have lo := mem_weightedDegGeOne.1 (eval_pairProduct_mem_weights hBMem).1 a ha
  have hi := mem_weightAtMost_iff.1 (eval_pairProduct_mem_weights hBMem).2 a ha
  obtain ⟨N, β, a', e1, e2, hFactorEq15, hDegBound25, hHeightBound44, hWeightBound24⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 hDegBound25).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have hMulLe := mul_le_mul_of_nonneg_left hi m0
  have hCastLe := (Nat.cast_le (α := ℝ)).2 hBudgetLe
  have hCubicTermNonneg : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have hMKNonneg : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 hMulLe hCastLe dA hPhiADeg hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * degreeBudget2 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ degreeBudget2 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have hNPrimeEq : (N' : ℝ) / (p : ℝ) ^ m = degreeBudget2 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have hE2App := dehomogenize_mem_scaledWeightAtMost e2
  have hBetaPhiMem : β * Φ A ∈ weightAtMost p _ _ (extendedWeight (m + 1) k τ) (N' / (p : ℝ) ^ m) := weightAtMost_mono5 (by linarith) (mul_mem_weightAtMost hHeightBound44 dA)
  rw [hZMem, e1, mul_assoc]
  refine ⟨weightAtMost_mono5 (by linarith) (mul_mem_weightAtMost (mem_scaledWeightAtMost_iff.1 hE2App) hBetaPhiMem), ?_⟩
  rw [HeightNormalization, Nat.add_sub_cancel, hN', (law N N' _ _).1 hE2App (mem_scaledWeightAtMost_iff.2 hBetaPhiMem), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_weightedDegGeOne.2 fun x hx => ?_, mem_weightAtMost_iff.2 fun x hx => ?_⟩, rfl⟩
    (weightAtMost_mono5 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mul_mem_weightAtMost hWeightBound24 hPhiADeg)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), hFactorEq15]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), hFactorEq15]
    refine ((indexWeight_mono (fun l => ?_) a).trans hi).trans (by exact_mod_cast hTwoKLe)
    unfold indicatorWeight2
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

theorem derive_relation_product_transfer : deriveRelationProductTransfer := fun hH hΦ hB _ hP hR => relation_product_transfer_of_laws hH hΦ hB hP hR

end ArithmeticCore.E.PositivelyHomogeneous
