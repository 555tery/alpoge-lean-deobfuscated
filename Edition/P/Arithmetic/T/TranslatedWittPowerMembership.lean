/- Reading edition
Shows ring maps whose generators are congruent to integer values send polynomials near
their evaluations in weight filtrations, and that high powers land in translated
weight-above submodules.
-/

import P.Arithmetic.W.WeightedProductsAndExpressionImages
import P.Arithmetic.W.WittSubstitutionWeightBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open CoverStage

namespace IndexSet
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def zeroCoordIndex10 (l : L) (h : 0 < dep l) : CoordIndex dep := ⟨(l, 0), h⟩

theorem witt_variables_coeff_zero11 (l : L) (h : 0 < dep l) : (wittVariables p dep K l).coeff 0 = X (zeroCoordIndex10 l h) := by
  simp only [wittVariables, WittVector.coeff_mk]
  exact dif_pos h

theorem translateWitt_X_zeroDigit (y : L → ℤ) (l : L) (h : 0 < dep l) :
    translateWitt dep K (integerWittPoint p K y) (X (zeroCoordIndex10 l h)) = (y l : CoordPolynomial K dep) + X (zeroCoordIndex10 l h) := by
  rw [translateWitt, CoordinateFamily.map_integer_family, ev_X]
  show ((integerWittPoint p (CoordPolynomial K dep) y + wittVariables p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, integerWittPoint_coeff_zero, witt_variables_coeff_zero11 l h]

theorem ringHom_sub_eval_mem_weightAtLeast {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* CoordPolynomial K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω 1 := by
  have mul : ∀ {Q : CoordPolynomial K dep} (R : CoordPolynomial K dep), Q ∈ weightAtLeast p dep K ω 1 → Q * R ∈ weightAtLeast p dep K ω 1 := fun R hQ => by
    simpa using mul_mem_weight_ge hQ (mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg hω a : R ∈ weightAtLeast p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : CoordPolynomial K dep) =
        (ψ F - ((eval g F : ℤ) : CoordPolynomial K dep)) * ψ (X l) + (ψ (X l) - (g l : CoordPolynomial K dep)) * ((eval g F : ℤ) : CoordPolynomial K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))

theorem zero_coord_pow_pow_mem_exact_weight {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (zeroCoordIndex10 l h) ^ p ^ m) ^ j : CoordPolynomial K dep) ∈ exactWeight p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (zeroCoordIndex10 l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * coordWeight p (zeroCoordIndex10 l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact weightedHomog_pow_mem (e ▸ h1) j

theorem mul_pow_mem_translatedWeightAbove [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : CoordinateFamily p L K} {Q : CoordPolynomial K dep} (h : translateWitt dep K y Q ∈ weightAtLeast p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : CoordPolynomial K dep) : R * Q ^ a * R' ∈ translatedWeightAbove dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mul_mem_vanishing_space hω ?_ _
  rw [translatedWeightAbove, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SevenSlotEmbedding.mem_weightAbove_of_atLeast (pow_mem_weight_ge h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

theorem translate_frobeniusLift_sub_eval_mem {T : Finset (AuxiliaryBounds ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : AuxiliaryBounds ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    translateWitt (coordinateDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y) (copyIndex p (m + 1) (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) ∈ weightAtLeast p _ _ (indicatorWeight2 T) 1 := by
  refine ringHom_sub_eval_mem_weightAtLeast (SevenSlotEmbedding.indicatorWeight_nonneg T)
    ((((translateWitt (coordinateDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y)).comp ((copyIndex p (m + 1)).comp
      (wittFrobeniusSubstitution p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < coordinateDepth ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) ((wittVariables p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0) =
      X (zeroCoordIndex10 _ h0) := by
    rw [witt_variables_coeff_zero11 l (Nat.succ_pos m)]
    exact rename_X _ _
  have hPowFixed : ((y (.inl l) : ℤ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) p m) _
  show translateWitt (coordinateDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y) (copyIndex p (m + 1) (wittFrobeniusSubstitution p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, wittFrobeniusSubstitution, aeval_X, map_pow, map_pow, e2, translateWitt_X_zeroDigit, Nat.add_sub_cancel, add_pow_char_pow, hPowFixed,
    add_sub_cancel_left]
  have := SevenSlotEmbedding.mem_weightAtLeast_of_exact (zero_coord_pow_pow_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := indicatorWeight2 T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, indicatorWeight2, if_pos (hT l)] at this
end IndexSet
open IndexSet

theorem frobenius_power_statement_holds : FrobeniusPowerMembership := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ hSlotLabels hWidthFactor _ z ρ u p _ N y' hu _ _ hy i f gg E A hAux _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hCongrSucc : ∀ v l, vertexInput (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ coordinateDepth ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold coordinateDepth; split <;> omega))
  have hBaseCase := (copied_substitution_weight_bounds ι κ φ (m + 1) s k (fun _ => 0) u p hSlotLabels (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : AuxiliaryBounds ι κ φ s → ℤ => translate_frobeniusLift_sub_eval_mem (p := p) (m := m) (T := stageSlots2 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [stageSlots2]) y (u i f)
  generalize copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at hBaseCase iU ⊢
  have h0 : 0 < coordinateDepth ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hValBound := fun y => translateWitt_X_zeroDigit (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) y _ h0
  have hCoordAtZero := fun ω j => zero_coord_pow_pow_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hCoordAtZero
  generalize (X (zeroCoordIndex10 _ h0) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) = π at hValBound hCoordAtZero
  have hPiMem : π ∈ weightAtMost p _ _ 1 k := by
    have := SevenSlotEmbedding.exactWeight_implies_upper_bound (hCoordAtZero 1 1)
    rw [pow_one] at this
    exact weightAtMost_mono5 (by simpa using hk) this
  refine mem_expression_image_iff.1 ?_
  have hBinomRewrite : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [expression_image_inf_eq_sup, hBinomRewrite, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjLeE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hTermMem2 : π ^ j * (U - π) ^ (E - j) * A ∈ truncatedSpace p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le hPiMem j) (pow_mem_weight_le (Submodule.sub_mem _ hBaseCase hPiMem) _)) hA) (by
      rw [Nat.cast_sub hjLeE]
      linarith)
  by_cases hj' : (gg + errorThreshold2 k s) * N < j
  · refine Submodule.mem_sup_right (mem_expression_image_iff.2 ⟨hTermMem2, h1f p _ _ _ _ _ _ (fun l _ => hCongrSucc (.inl ()) l) subset_rfl ?_⟩)
    have e : integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, vanishing_space_zero, mul_assoc]
    refine SevenSlotEmbedding.mul_mem_weightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _)
      (SevenSlotEmbedding.mem_weightAbove_of_atLeast (SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtZero _ j)) ?_) _
    rwa [indicatorWeight2, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : AuxiliaryBounds ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ translatedWeightAbove (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y)
          (indicatorWeight2 (stageSlots2 κ i)) (2 * errorThreshold2 k s * N) := fun y e => by
      have h1 := SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtZero (indicatorWeight2 (stageSlots2 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, indicatorWeight2, if_pos (by simp [stageSlots2])] at h1
      refine mul_pow_mem_translatedWeightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _) ?_ ?_ _ _
      · rw [map_sub, hValBound, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub hjLeE]
        linarith
    have hTermMem : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ LevelVector p (coordinateDepth ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (stageSlots2 κ i) (2 * errorThreshold2 k s))) := fun g =>
      mem_expression_image_iff.2 ⟨hTermMem2, h1f p _ _ _ _ _ _ (fun l _ => hCongrSucc (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [vertexInput]))⟩
    refine Submodule.mem_sup_left (mem_expression_image_joinExpressions (hTermMem _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hTermMem g

end ArithmeticCore.ConstantTuple2
