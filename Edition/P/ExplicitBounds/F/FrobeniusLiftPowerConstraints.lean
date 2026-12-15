/- Reading edition
Uses translation of zeroth Witt coordinates and lower weight bounds on evaluation
differences to establish the constraint for powers of embedded Frobenius lifts.
-/

import P.ExplicitBounds.W.WeightedSubmodulePowersAndConstraints
import P.ExplicitBounds.E.EmbeddedWittPolynomialWeightBounds
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open scoped NNReal BigOperators
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def zeroCoord (l : L) (h : 0 < dep l) : CoordIndex dep := ⟨(l, 0), h⟩

omit [Fact p.Prime] in
private theorem wittVariables_coeff_zero (l : L) (h : 0 < dep l) :
    (wittVariables p dep K l).coeff 0 = X (zeroCoord l h) := by
  simp [wittVariables, WittVector.coeff_mk, h, zeroCoord]

theorem translate_zeroCoord (y : L → ℤ) (l : L) (h : 0 < dep l) :
    translateWitt dep K (integerWittPoint p K y) (X (zeroCoord l h)) = (y l : CoordPolynomial K dep) + X (zeroCoord l h) := by
  rw [translateWitt, CoordinateFamily.map_integer_family, ev_X]
  change ((integerWittPoint p (CoordPolynomial K dep) y + wittVariables p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, integerWittPoint_coeff_zero, wittVariables_coeff_zero l h]

private theorem map_sub_eval_mem_weightAtLeast {ι : Type} (hω : ∀ l, 0 ≤ ω l)
    (ψ : MvPolynomial ι ℤ →+* CoordPolynomial K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω 1 := by
  have mul {Q : CoordPolynomial K dep} (R : CoordPolynomial K dep) (hQ : Q ∈ weightAtLeast p dep K ω 1) :
      Q * R ∈ weightAtLeast p dep K ω 1 := by
    simpa using mul_mem_weight_ge hQ (mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg hω a : R ∈ weightAtLeast p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact add_mem hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : CoordPolynomial K dep) =
        (ψ F - ((eval g F : ℤ) : CoordPolynomial K dep)) * ψ (X l) +
          (ψ (X l) - (g l : CoordPolynomial K dep)) * ((eval g F : ℤ) : CoordPolynomial K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact add_mem (mul _ hF) (mul _ (h l))

theorem zeroCoord_pow_mem_exactWeight {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1)
    (j : ℕ) : ((X (zeroCoord l h) ^ p ^ m) ^ j : CoordPolynomial K dep) ∈ exactWeight p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * coordWeight p (zeroCoord l h)) = ω l := by
    change ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact weightedHomog_pow_mem (e ▸ SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := K) (ω := ω) (zeroCoord l h) (p ^ m)) j

theorem mul_pow_mul_mem_translatedWeightAbove [Finite L] (hω : ∀ l, 0 ≤ ω l)
    {y : CoordinateFamily p L K} {Q : CoordPolynomial K dep} (h : translateWitt dep K y Q ∈ weightAtLeast p dep K ω 1) {a : ℕ} {θ : ℝ}
    (hθ : θ < a) (R R' : CoordPolynomial K dep) : R * Q ^ a * R' ∈ translatedWeightAbove dep K y ω θ := by
  classical
  have := Fintype.ofFinite L
  rw [mul_comm R, mul_assoc]
  refine mul_mem_vanishing_space hω ?_ _
  rw [translatedWeightAbove, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SevenSlotEmbedding.mem_weightAbove_of_atLeast (pow_mem_weight_ge h a) (by rwa [mul_one])

variable {ι κ φ : Type} {m s : ℕ}

theorem translate_lift_sub_eval_weight_ge_one {T : Finset (PrimeDefects ι κ φ s)}
    (hT : ∀ l, Sum.inl l ∈ T) (y : PrimeDefects ι κ φ s → ℤ) (F : MvPolynomial ι ℤ) :
    translateWitt (defectDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y) (embedBase p (m + 1)
             (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ (m + 1) s)) ∈
        weightAtLeast p _ _ (indicatorWeight2 T) 1 := by
  refine map_sub_eval_mem_weightAtLeast (SevenSlotEmbedding.indicatorWeight_nonneg T)
    ((((translateWitt (defectDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y)).comp ((embedBase p (m + 1)).comp
      (wittFrobeniusSubstitution p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p)))).toRingHom).comp
        (MvPolynomial.map (Int.castRingHom _))) _ (fun l => ?_) F
  have h0 : 0 < defectDepth ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : embedBase (κ := κ) (φ := φ) (s := s) p (m + 1)
      ((wittVariables p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0) = X (zeroCoord _ h0) := by
    rw [wittVariables_coeff_zero l (Nat.succ_pos m)]
    exact rename_X _ _
  have hyPowEq : ((y (.inl l) : ℤ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ (m + 1) s)) ^ p ^ m =
      y (.inl l) :=
    map_intCast (iterateFrobenius (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ (m + 1) s)) p m) _
  change translateWitt (defectDepth ι κ φ (m + 1) s) _ (integerWittPoint p _ y) (embedBase p (m + 1)
    (wittFrobeniusSubstitution p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, wittFrobeniusSubstitution, aeval_X, map_pow, map_pow, e2, translate_zeroCoord, Nat.add_sub_cancel,
    add_pow_char_pow, hyPowEq, add_sub_cancel_left]
  have := SevenSlotEmbedding.mem_weightAtLeast_of_exact
    (zeroCoord_pow_mem_exactWeight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := indicatorWeight2 T) h0 rfl 1)
  simpa [indicatorWeight2, hT l] using this

theorem lift_power_constraint : LiftPowerConstraint := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hu hy i f gg E A hf _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hModEq : ∀ v l, evaluationTuple (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ defectDepth ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold defectDepth; split <;> omega))
  have hBase := (embedded_weight_bounds ι κ φ (m + 1) s k (fun _ => 0) u p hn (fun _ => by simp)
    hu).1 i i.2 f
  have iU := fun y : PrimeDefects ι κ φ s → ℤ => translate_lift_sub_eval_weight_ge_one (p := p) (m := m)
    (T := stageSlots (ι := ι) (φ := φ) κ i) (fun l => by simp [stageSlots]) y (u i f)
  generalize embedBase (κ := κ) (φ := φ) (s := s) p (m + 1)
    (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U at hBase iU ⊢
  have h0 : 0 < defectDepth ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hyProp := fun y => translate_zeroCoord (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) y _ h0
  have hOmegaProp := fun ω j => zeroCoord_pow_mem_exactWeight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := ω) (m := 0)
    h0 rfl j
  simp only [pow_zero, pow_one] at hOmegaProp
  generalize (X (zeroCoord _ h0) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ (m + 1) s)) =
      π at hyProp hOmegaProp
  have hPiMem : π ∈ weightAtMost p _ _ 1 k := by
    have := SevenSlotEmbedding.exactWeight_implies_upper_bound (hOmegaProp 1 1)
    rw [pow_one] at this
    exact weightAtMost_mono3 (by simpa using hk) this
  refine mem_satisfyingPolynomials_iff.1 ?_
  rw [satisfyingPolynomials_inf, ← add_sub_cancel π U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjLeE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hTermMem : π ^ j * (U - π) ^ (E - j) * A ∈ truncatedSpace p (defectDepth ι κ φ (m + 1) s)
      (PrimeCoordinates.PrimeFieldClosure p) N :=
    SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le hPiMem j)
        (pow_mem_weight_le (sub_mem hBase hPiMem) _)) hA) (by
      rw [Nat.cast_sub hjLeE]
      linarith)
  by_cases hj' : (gg + baseMargin k s) * N < j
  · refine Submodule.mem_sup_right (mem_satisfyingPolynomials_iff.2 ⟨hTermMem, hmono p _ _ _ _ _ _
      (fun l _ => hModEq (.inl ()) l) subset_rfl ?_⟩)
    have e : integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p)
        (evaluationTuple (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    change π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, vanishing_space_zero, mul_assoc]
    refine SevenSlotEmbedding.mul_mem_weightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _)
      (SevenSlotEmbedding.mem_weightAbove_of_atLeast (SevenSlotEmbedding.mem_weightAtLeast_of_exact (hOmegaProp _ j)) ?_) _
    simpa [indicatorWeight2] using hj'
  · have idx (y : PrimeDefects ι κ φ s → ℤ)
        (e : y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f)) :
        π ^ j * (U - π) ^ (E - j) * A ∈ translatedWeightAbove (defectDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
          (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y) (indicatorWeight2 (stageSlots κ i)) (2 * baseMargin k s * N) := by
      have h1 : π ∈ weightAtLeast p _ _ (indicatorWeight2 (stageSlots κ i)) 1 := by
        simpa [indicatorWeight2, stageSlots] using SevenSlotEmbedding.mem_weightAtLeast_of_exact (hOmegaProp
            (indicatorWeight2 (stageSlots κ i)) 1)
      refine mul_pow_mul_mem_translatedWeightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _) ?_ ?_ _ _
      · rw [map_sub, hyProp, ← sub_sub, e]
        exact sub_mem (iU y) h1
      · rw [Nat.cast_sub hjLeE]
        linarith
    have hTermMemG (g) : π ^ j * (U - π) ^ (E - j) * A ∈ satisfyingPolynomials p (defectDepth ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (stageSlots κ i) (2 * baseMargin k s))) :=
      mem_satisfyingPolynomials_iff.2 ⟨hTermMem, hmono p _ _ _ _ _ _ (fun l _ => hModEq (.inr (.inr (i, g))) l)
        subset_rfl (idx _ (by simp only [evaluationTuple]))⟩
    refine Submodule.mem_sup_left (mem_satisfyingPolynomials_join (hTermMemG _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hTermMemG g

end ArithBounds.PrimeDefectBounds
