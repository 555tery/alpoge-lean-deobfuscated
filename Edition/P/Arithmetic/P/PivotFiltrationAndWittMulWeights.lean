/- Reading edition
Builds a pivot-tail filtration on Witt coordinate polynomials, proves degree bounds for
the truncated inverse power, a triangular factorization, and weighted homogeneity of Witt
multiplication polynomials.
-/

import P.Arithmetic.W.WittHomogenizationConstraintReduction
import P.Arithmetic.E.ExtendedIndexSetupAndConstants
import P.Arithmetic.M.MonomialSupportSubmoduleMembership

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2 ConstantTuple2.CoverStage

namespace FiltrationFacts
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem coord_weight_mul {L : Type} (v : CoordIndex fun _ : L => m + 1) : coordWeight p v * (p : ℝ) ^ m =
    (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [coordWeight]
  field_simp
  ring

theorem indexWeight_mul_pow_eq_scaled (a : WittMultiIndex fun _ : ExtendedIndex2 ι φ s => m + 1) :
    indexWeight p (extendedWeight (m + 1) k τ) a * (p : ℝ) ^ m = scaledCoordWeight p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight, scaledCoordWeight]
  | add a b ha hb => rw [multiIndexWeight_add, add_mul, ha, hb, scaledCoordWeight, scaledCoordWeight,
      scaledCoordWeight, map_add, Nat.cast_add]
  | single v c =>
    have e : extendedWeight (m + 1) k τ v.1.1 = extendedWeightNat (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [extendedWeight, extendedWeightNat]
    rw [SevenSlotEmbedding.multiIndexWeight_single, scaledCoordWeight, Finsupp.weight_single, mul_assoc, mul_assoc, coord_weight_mul, e,
        smul_eq_mul]
    push_cast
    rfl

theorem mem_scaledWeightAtMost_iff {N : ℕ} {F : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1} :
    F ∈ scaledWeightAtMost p K (m + 1) k τ N ↔ F ∈ weightAtMost p _ K (extendedWeight (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show scaledCoordWeight p (m + 1) k τ a ≤ N ↔ indexWeight p _ a ≤ _
  rw [le_div_iff₀ hp, indexWeight_mul_pow_eq_scaled, Nat.cast_le]

theorem dehomogenize_mem_scaledWeightAtMost {N : ℕ} {T : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s =>
    m + 1} (h : T ∈ scaledWeightExact p K (m + 1) k τ N) :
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

theorem eval_pairProduct_mem_weights {x : ℝ} {B : CoordPolynomial K fun _ : κ =>
    m + 1} (h : B ∈ weightAtLeast p _ K 1 1 ⊓ weightAtMost p _ K 1 x) :
    ev K _ (fun i => wittVariables p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * wittVariables p (fun _ : κ ⊕ κ => m + 1) K
        (.inr i)) B ∈
      weightAtLeast p _ K (indicatorWeight2 (rightSummand κ)) 1 ⊓ weightAtMost p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨CoverStage.map_mem_of_support_monomials_mem2 _ fun a ha => ?_, SevenSlotEmbedding.ev_mem_degreeSubmodule
      (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WittAuxiliary.HasWittDegreeBound (vanishingFiltration (fun _ : κ ⊕ κ => m + 1) K (m + 1) (rightSummand κ)
        (0 : CoordinateFamily p _ K))
        (if y ∈ rightSummand κ then -1 else 0) m (wittVariables p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := sub_const_vanishing_degree_bound (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (rightSummand κ)
          (0 : CoordinateFamily p _ K) y
        (Nat.lt_succ_self m)
      simpa [CoordinateFamily.map] using this
    have h1 := SevenSlotEmbedding.translate_ev_monomial_mem_weightAtLeast (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).of_eq2 (by simp [rightSummand])) a
    rw [translate_witt_zero, AlgHom.id_apply] at h1
    exact mem_weightedDegGeOne.2 fun b hb => (mem_weightedDegGeOne.1 h.1 a ha).trans (mem_weightedDegGeOne.1 h1 b hb)
  · exact ((genericWitt_degreeBound (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (genericWitt_degreeBound (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).of_eq2
          (by simp)

theorem exists_triangular_factorization {b : CoordinateFamily p κ (CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1)}
    {r : CoordinateFamily p (RelationIndex κ φ s) (CoordPolynomial K fun _ : ExtendedIndex2 ι φ s =>
        m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ scaledWeightAtMost p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = pairGradingTwist ∧
          0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ scaledWeightExact p K (m + 1) k τ (e i * p ^ j))
    (a : WittMultiIndex fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1) (a' : WittMultiIndex fun _ : RelationIndex κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (dehomogenize6 K (m + 1) m.succ_pos).toRingHom
          (r (.inl i))) (monomial a 1) =
        dehomogenize6 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ scaledWeightExact p K (m + 1) k τ N ∧ indexWeight p 1 a' =
          indexWeight p (indicatorWeight2 (rightSummand κ)) a ∧
      (N : ℝ) ≤ c * indexWeight p 1 a * (p : ℝ) ^ m ∧
      β ∈ weightAtMost p _ K (extendedWeight (m + 1) k τ) (m * indexWeight p 1 a) ∧ β ∈ weightAtMost p _ K 1 (m * indexWeight p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : ExtendedIndex2 ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => m + 1) ∈ weightAtMost p _ K ω x :=
    fun ω x hx => weightAtMost_mono5 hx (by simpa using pow_mem_weight_le (Q := 0) (γ := x) (p := p) (ω := ω)
                                               (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : RelationIndex κ φ s => m + 1) r (monomial 0 1) ∈ scaledWeightExact p K (m + 1) k τ 0 :=
      fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v =>
      (Finsupp.single v 1 : WittMultiIndex fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [indexWeight], by simp [indexWeight], one _ (by simp [indexWeight]),
              one _ (by simp [indexWeight])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3, hEstimate12, hRelBound, hSix2⟩ := hx
    obtain ⟨N', β', a'', f1, f2, hNAux, hBetaAux, haAux, hWitnessEq⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) =
        monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hWitness, rfl⟩ := exists_add_of_mem_mul_support hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hWitness))
    · rw [multiIndexWeight_add, multiIndexWeight_add, e3, hNAux]
    · rw [multiIndexWeight_add, Nat.cast_add]
      linarith
    · rw [multiIndexWeight_add, mul_add]
      exact mul_mem_weightAtMost hRelBound haAux
    · rw [multiIndexWeight_add, mul_add]
      exact mul_mem_weightAtMost hSix2 hWitnessEq
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := coord_weight_mul (p := p) v
    have h0 := (coord_weight_pos (p := p) v).le
    simp only [SevenSlotEmbedding.multiIndexWeight_single v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : CoordPolynomial K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_X]
    generalize hWitness : coordWeight p v = d at hd h0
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
    · obtain ⟨w, hw⟩ : ∃ w : CoordIndex fun _ : RelationIndex κ φ s => m + 1, w.1 = (.inl i, j) :=
          ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have hEvalSingle : ev K (fun _ : RelationIndex κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : CoordPolynomial K fun _ : RelationIndex κ φ s => m + 1) = X w from rfl,
            ev_X, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [hEvalSingle, mul_one]; rfl, hEvalSingle ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SevenSlotEmbedding.multiIndexWeight_single, ← hWitness]
        simp [indicatorWeight2, rightSummand, coordWeight, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end FiltrationFacts
open FiltrationFacts

end ArithmeticCore.E.PositivelyHomogeneous

end

end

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
    x ∈ (pivotTailFiltration p K n k τ).F N ↔ ∀ a ∈ x.support,
        a ∈ pivotSupportSet (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem pivotTailFiltration_monotone : Monotone (pivotTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [mem_pivotTailFiltration_iff] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem intCast_hasDegreeBound (m : ℕ) (c : ℤ) :
    HasWittDegreeBound (pivotTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m
            (c : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))) := by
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

theorem pivotTail_hasDegreeBound (m : ℕ) : HasWittDegreeBound (pivotTailFiltration (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m
    (pivotTailWitt p K n) := by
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
  have hPowBound8 := ((pivotTail_hasDegreeBound (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) m).pow i).mono
    pivotTailFiltration_monotone (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((intCast_hasDegreeBound m _).mul hPowBound8).of_eq2 (zero_add _)

end

theorem inverse_pow_coeff_bounds : InversePowCoeffBounds := by
  intro ι φ _ _ n s k τ p _ K _ levelStepCount j hj
  have h := truncatedInversePow_hasDegreeBound (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) j levelStepCount j le_rfl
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

end

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def componentWeight (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem weightedHomogeneous_frobenius_term {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ)
    (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem is_weighted_homogeneous_witt_sum {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i))
        (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact weightedHomogeneous_frobenius_term p w (f i) e i n hi' (hf i hi')

theorem is_weighted_homogeneous_rename_witt (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (componentWeight p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := is_weighted_homogeneous_witt_sum p (componentWeight p b) (fun i => X (c, i))
      (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (componentWeight p b) (c, i) using 1
      simp only [componentWeight]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem isWeightedHomogeneous_wittMul (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (componentWeight p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hWittMulBind : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
          (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hWittMulBind
  have hA := is_weighted_homogeneous_rename_witt p b 0 n
  have hB := is_weighted_homogeneous_rename_witt p b 1 n
  have hAB : IsWeightedHomogeneous (componentWeight p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
          (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (componentWeight p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := weightedHomogeneous_frobenius_term p (componentWeight p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (componentWeight p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n)
      (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← hWittMulBind]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem wittMul_support_weights : WittMulSupportWeights := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have hWitness : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j hWitness
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := isWeightedHomogeneous_wittMul p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • componentWeight p b x)
          (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [componentWeight, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end ArithmeticCore.E.PositivelyHomogeneous

end
