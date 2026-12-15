/- Reading edition
Defines a filtration by pivot-supported monomials of bounded scaled weight, proves it is
monotone and contains constants and the pivot tail, and deduces coefficient bounds for the
truncated inverse power.
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial WittAuxiliary

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def pivotSupportSet (N : ℤ) : Set (WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) :=
  {a | (scaledCoordWeight p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = pairGradingTwist ∧ 0 < v.1.2}

def pivotTailFiltration : Filtration2 (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) where
  F N := (restrictSupport K (pivotSupportSet (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [scaledCoordWeight], fun v hWitness => absurd rfl hWitness⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := exists_add_of_mem_mul_support hc
    obtain ⟨hAFirst, hASecond⟩ := ha hd
    obtain ⟨he1, hESq⟩ := hb he
    refine ⟨?_, fun v hWitness => ?_⟩
    · have : scaledCoordWeight p n k τ (d + e) = scaledCoordWeight p n k τ d + scaledCoordWeight p n k τ e := by
        unfold scaledCoordWeight; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add hAFirst he1
    · rw [Finsupp.add_apply] at hWitness
      by_cases h : d v = 0
      · exact hESq v (by rw [h, zero_add] at hWitness; exact hWitness)
      · exact hASecond v h

variable {p K n k τ}

theorem mem_pivotTailFiltration_iff {N : ℤ} {x : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} :
    x ∈ (pivotTailFiltration p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ pivotSupportSet (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem pivotTailFiltration_monotone : Monotone (pivotTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [mem_pivotTailFiltration_iff] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem intCast_hasDegreeBound (m : ℕ) (c : ℤ) :
    HasWittDegreeBound (pivotTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c :
        WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))) := by
  have e : (c : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))) = constantLift p ℤ _ (c : WittVector p ℤ) := by
    rw [WittAuxiliary.constantLift, map_intCast]
  classical
  rw [e]
  refine HasWittDegreeBound.constantLift (fun d => ?_) _
  rw [mem_pivotTailFiltration_iff]
  intro a ha
  have hC : algebraMap ℤ (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [scaledCoordWeight], fun v hWitness => absurd rfl hWitness⟩

theorem pivotTail_hasDegreeBound (m : ℕ) : HasWittDegreeBound (pivotTailFiltration (ι := ι) (φ := φ) (s :=
    s) p K n k τ) 1 m (pivotTailWitt p K n) := by
  classical
  intro j _
  rw [pivotTailWitt, WittVector.coeff_mk]
  split_ifs with h
  · rw [mem_pivotTailFiltration_iff]
    intro a ha
    have ha' : Finsupp.single (⟨(pairGradingTwist, j), h.2⟩ : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n)) 1 = a := by
      by_contra hNonzero
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg hNonzero])
    subst ha'
    refine ⟨?_, fun v hWitness => ?_⟩
    · unfold scaledCoordWeight
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [extendedWeightNat, pairGradingTwist]
    · erw [Finsupp.single_apply] at hWitness
      split_ifs at hWitness with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl hWitness
  · exact zero_mem _

theorem truncatedInversePow_hasDegreeBound (m levelStepCount : ℕ) :
    HasWittDegreeBound (pivotTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) :
        ℤ) m (truncatedInversePow p K n levelStepCount) := by
  unfold truncatedInversePow
  refine HasWittDegreeBound.sum2 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have hPowMono := ((pivotTail_hasDegreeBound (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    pivotTailFiltration_monotone (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((intCast_hasDegreeBound m _).mul hPowMono).of_eq2 (zero_add _)

end

theorem inverse_pow_coeff_bounds : InversePowCoeffBounds := by
  intro ι φ _ _ n s k τ p _ K _ levelStepCount j hj
  have h := truncatedInversePow_hasDegreeBound (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k :=
      k) (τ := τ) j levelStepCount j le_rfl
  rw [mem_pivotTailFiltration_iff] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold scaledWeightAtMost
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show scaledCoordWeight p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end ArithmeticCore.E.PositivelyHomogeneous
