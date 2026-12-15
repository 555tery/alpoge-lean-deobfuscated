/- Reading edition
Derives weighted evaluation and translated vanishing bounds from Witt filtrations and
establishes degree estimates for original coordinates, their copies, and their
differences.
-/

import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace WittFiltrationBounds
open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds
  (relax_weight_bound mem_weightAtMost_of_filtration translate_mem_weightAtLeast_of_filtration mem_weightAbove_of_atLeast
      indicatorWeight_univ indicatorWeight_nonneg)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem witt_degree_bound_sub2 {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {g : ℤ} {a b : WittVector p S}
    (ha : WittAuxiliary.HasWittDegreeBound Φ g m a) (hb : WittAuxiliary.HasWittDegreeBound Φ g m b) :
        WittAuxiliary.HasWittDegreeBound Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg2

theorem eval_monomial_mem_filtration2 {S : Type} [CommRing S] [Algebra K S] {Φ : WittAuxiliary.Filtration2 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : CoordinateFamily p σ S} {g : ℤ} (hz : ∀ l, WittAuxiliary.HasWittDegreeBound Φ g m (z l))
    (I : WittMultiIndex (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (slotDegree p I l : ℤ)) :=
  ev_mem_filtration_of_slot_bound Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem scaled_slot_degree_eq_index_weight_mul (g : ℤ) (I : WittMultiIndex (fun _ : σ => m + 1)) :
    ((g * ∑ l, (slotDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * indexWeight p 1 I := by
  rw [indexWeight_eq_sum]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eval_monomial_weight_le (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : CoordinateFamily p σ (CoordPolynomial K dep)} {g : ℤ}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) T) g m (z l)) (I : WittMultiIndex (fun _ : σ => m + 1))
    (c : K) :
    ev K _ z (monomial I c) ∈ weightAtMost p dep K (indicatorWeight2 T) (g * indexWeight p 1 I) := by
  rw [← scaled_slot_degree_eq_index_weight_mul]
  exact mem_weightAtMost_of_filtration hn (eval_monomial_mem_filtration2 (Φ := weightFiltration p dep K (m +
      1) T) (WittAuxiliary.weightFiltration_monotone _)
    (fun c => WittAuxiliary.C_mem_weightFiltration _ c) hz I c)

theorem eval_weight_le (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : CoordinateFamily p σ (CoordPolynomial K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) T) g m (z l)) {A :
        CoordPolynomial K (fun _ : σ => m + 1)}
    (hA : A ∈ weightAtMost p _ K 1 γ) : ev K _ z A ∈ weightAtMost p dep K (indicatorWeight2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => relax_weight_bound (fun _ => le_rfl) ?_ (eval_monomial_weight_le hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (by exact_mod_cast hg)

theorem eval_monomial_translated_weight_above (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : CoordinateFamily p ι K}
    {z : CoordinateFamily p σ (CoordPolynomial K dep)}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep K (m + 1) T y) (-1) m (z l)) {I :
        WittMultiIndex (fun _ : σ => m + 1)}
    (hI : γ < indexWeight p 1 I) : ev K _ z (monomial I 1) ∈ translatedWeightAbove dep K y (indicatorWeight2 T) γ := by
  have h := eval_monomial_mem_filtration2 (K := K) (Φ := vanishingFiltration dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittAuxiliary.weightFiltration_monotone _ hxy hP)
    (fun c => by
      show translateWitt dep K y (algebraMap K _ c) ∈ (WittAuxiliary.weightFiltration2 K _).F 0
      rw [AlgHom.commutes]
      exact WittAuxiliary.C_mem_weightFiltration _ c) hz I 1
  rw [neg_mul] at h
  have h' := translate_mem_weightAtLeast_of_filtration hn h
  rw [scaled_slot_degree_eq_index_weight_mul, Int.cast_one, one_mul] at h'
  exact mem_weightAbove_of_atLeast hI h'
end gen

section periodPoints2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def indexedWittVariables (i : Fin s) : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (coordinateDepth ι κ φ (m + 1) s)) :=
  fun l => extendedWittVariables (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def originalWittFamily : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (coordinateDepth ι κ φ (m + 1) s)) :=
  fun l => extendedWittVariables (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem copy_add_difference_eq_original (i : Fin s) : indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m :=
    m) p i + coordDifferenceWitt (κ := κ) (φ := φ)
    (n := m + 1) p i =
    originalWittFamily (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, indexedWittVariables, originalWittFamily, coordDifferenceWitt]
  abel

theorem eval_original_witt_family (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (originalWittFamily (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1)
      (originalWittFamily (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, copyIndex, rename_X]
    show (wittVariables p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [wittVariables, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < coordinateDepth ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem eval_copy_witt_family (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      copyRename (κ := κ) (φ := φ) p i C := by
  have : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      copyRename (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [ev_X, copyRename, rename_X]
    show (wittVariables p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [wittVariables, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < coordinateDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

theorem witt_variable_degree_bound (T : Finset (AuxiliaryBounds ι κ φ s)) (t : AuxiliaryBounds ι κ φ s) (ht :
    coordinateDepth ι κ φ (m + 1) s t = m + 1) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (extendedWittVariables (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (genericWitt_degreeBound T t m).of_eq2 (by rw [ht, Nat.sub_self, pow_zero])

theorem witt_variable_degree_bound_one (T : Finset (AuxiliaryBounds ι κ φ s)) (t : AuxiliaryBounds ι κ φ s)
    (ht : coordinateDepth ι κ φ (m + 1) s t = m + 1) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) T) 1 m
      (extendedWittVariables (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (witt_variable_degree_bound T t ht).mono (WittAuxiliary.weightFiltration_monotone _) (by split_ifs <;> norm_num)

theorem difference_degree_bound_one (T : Finset (AuxiliaryBounds ι κ φ s)) (i : Fin s) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) T) 1 m
      (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  witt_degree_bound_sub2 (witt_variable_degree_bound_one T _ rfl) (witt_variable_degree_bound_one T _ rfl)

theorem copy_degree_bound_univ (i : Fin s) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (witt_variable_degree_bound Finset.univ _ rfl).of_eq2 (by simp)

theorem copy_degree_bound_zero_of_lt {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots2 κ i')) 0 m
      (indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : AuxiliaryBounds ι κ φ s) ∉ stageSlots2 κ i' := by
    simp [stageSlots2, not_le.2 hi]
  exact (witt_variable_degree_bound (stageSlots2 κ i') _ rfl).of_eq2 (by simp [h])

theorem original_mem_stage_slots (i : Fin s) (l : ι) : (.inl l : AuxiliaryBounds ι κ φ s) ∈ stageSlots2 κ i := by
  simp [stageSlots2]

theorem copy_mem_stage_slots (i : Fin s) (l : ι) :
    (.inr (.inr (.inr (.inl (i, l)))) : AuxiliaryBounds ι κ φ s) ∈ stageSlots2 κ i := by
  simp [stageSlots2]

end periodPoints2

end WittFiltrationBounds

end ArithmeticCore.ConstantTuple2
