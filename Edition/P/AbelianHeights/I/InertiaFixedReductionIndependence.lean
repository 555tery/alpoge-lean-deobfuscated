/- Reading edition
Develops reduction to the residue field, proving additivity and multiplicativity, then
uses coset representatives of decomposition modulo inertia to prove independence of
reduced characters and find decomposition-fixed approximations of inertia-fixed elements.
-/

module

public import P.AbelianHeights.D.DecompositionInertiaSubgroups
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.InertiaResidue
open Polynomial
open scoped NNReal

variable {N : Type*} [Field N] (w : Valuation N ℝ≥0)

abbrev ValuationResidueField2 := IsLocalRing.ResidueField ↥w.valuationSubring

def reduce (x : N) : ValuationResidueField2 w :=
  if h : w x ≤ 1 then IsLocalRing.residue _ ⟨x, (w.mem_valuationSubring_iff x).2 h⟩ else 0

variable {w}

theorem reduce_add3 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x + y) = reduce w x + reduce w y := by
  unfold reduce
  rw [dite_eq_left (w.map_add_le hx hy), dite_eq_left hx, dite_eq_left hy, ← map_add]
  rfl

theorem reduce_mul2 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x * y) = reduce w x * reduce w y := by
  have hxy : w (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  unfold reduce
  rw [dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

theorem reduce_one : reduce w (1 : N) = 1 := by
  unfold reduce
  rw [dite_eq_left (by simp), ← map_one (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem reduce_sum {ι : Type*} (s : Finset ι) (f : ι → N) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    reduce w (∑ i ∈ s, f i) = ∑ i ∈ s, reduce w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold reduce
    rw [Finset.sum_empty, Finset.sum_empty, dite_eq_left (by simp)]
    exact map_zero (IsLocalRing.residue w.valuationSubring)
  | insert a s has_transfer ih =>
    have hs : ∀ i ∈ s, w (f i) ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert has_transfer, Finset.sum_insert has_transfer,
      reduce_add3 (h a (Finset.mem_insert_self a s)) (w.map_sum_le hs), ih hs]

theorem reduce_eq_zero_iff3 {x : N} (hx : w x ≤ 1) : reduce w x = 0 ↔ w x < 1 := by
  unfold reduce
  rw [dite_eq_left hx, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem reduce_sub2 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x - y) = reduce w x - reduce w y := by
  rw [eq_sub_iff_add_eq, ← reduce_add3 (w.map_sub_le hx hy) hy, sub_add_cancel]

theorem reduce_eq_iff {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w x = reduce w y ↔ w (x - y) < 1 := by
  rw [← sub_eq_zero, ← reduce_sub2 hx hy, reduce_eq_zero_iff3 (w.map_sub_le hx hy)]

variable {E : Type*} [Field E] [Algebra E N]

variable (E w) in
private def fixedIntegralSubmonoid : Submonoid N where
  carrier := {x | w x ≤ 1 ∧ ∀ ι ∈ inertiaGroup E w, ι x = x}
  one_mem' := ⟨by simp, fun ι _ => map_one ι⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, fun ι hι => ?_⟩
    · rw [map_mul]; exact mul_le_one' hx.1 hy.1
    · rw [map_mul, hx.2 ι hι, hy.2 ι hι]

private def cosetReduceHom (q : decompositionModInertia E w) : fixedIntegralSubmonoid (E := E) (w := w) →* ValuationResidueField2 w where
  toFun x := reduce w (cosetRep E w q x)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact reduce_one
  map_mul' x y := by
    simp only [Submonoid.coe_mul, map_mul]
    rw [reduce_mul2] <;> rw [cosetRep_mem q]
    exacts [x.2.1, y.2.1]

variable [FiniteDimensional E N]

private theorem cosetReduceHom_injective :
    Function.Injective (cosetReduceHom (E := E) (w := w)) := by
  intro q q' hqNe
  set σ := cosetRep E w q
  set σ' := cosetRep E w q'
  have hσ : σ ∈ decompositionGroup E w := cosetRep_mem q
  have hσ' : σ' ∈ decompositionGroup E w := cosetRep_mem q'
  have hτ : σ⁻¹ * σ' ∈ inertiaGroup E w := by
    refine mem_inertia_of_fixed_reduction (mul_mem (inv_mem hσ) hσ') fun x hx hxI => ?_
    have hReduceNe : reduce w (σ x) = reduce w (σ' x) :=
      DFunLike.congr_fun hqNe ⟨x, hx, hxI⟩
    rw [reduce_eq_iff (by rw [hσ]; exact hx) (by rw [hσ']; exact hx)] at hReduceNe
    have hx' : x = σ⁻¹ (σ x) := (AlgEquiv.symm_apply_apply σ x).symm
    calc w ((σ⁻¹ * σ') x - x) = w (σ⁻¹ (σ' x - σ x)) := by
          congr 1
          rw [map_sub σ⁻¹, AlgEquiv.mul_apply, ← hx']
      _ = w (σ x - σ' x) := by rw [inv_mem hσ, Valuation.map_sub_swap]
      _ < 1 := hReduceNe
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact hτ


theorem exists_trace_residue_ne_zero (t : decompositionModInertia E w → ValuationResidueField2 w) (ht : t ≠ 0) :
    ∃ x, w x ≤ 1 ∧ (∀ ι ∈ inertiaGroup E w, ι x = x) ∧
      ∑ q, t q * reduce w (cosetRep E w q x) ≠ 0 := by
  by_contra hNonzero
  push Not at hNonzero
  have hind := (linearIndependent_monoidHom (fixedIntegralSubmonoid (E := E) (w := w)) (ValuationResidueField2 w)).comp _
    cosetReduceHom_injective
  refine ht (funext fun q => Fintype.linearIndependent_iff.1 hind t (funext fun x => ?_) q)
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact hNonzero x.1 x.2.1 x.2.2

theorem exists_decomp_fixed_same_val {y : N} (hy : ∀ ι ∈ inertiaGroup E w, ι y = y) :
    ∃ z, (∀ ρ ∈ decompositionGroup E w, ρ z = z) ∧ w z = w y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, fun ρ _ => map_zero ρ, rfl⟩
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy0
  have hCosetVal : ∀ q, w (cosetRep E w q y / y) = 1 := fun q => by
    rw [map_div₀, cosetRep_mem q, div_self hwy]
  set t : decompositionModInertia E w → ValuationResidueField2 w := fun q => reduce w (cosetRep E w q y / y)
  have ht : t ≠ 0 := fun h => by
    have h1 := congr_fun h (QuotientGroup.mk 1)
    simp only [t, Pi.zero_apply] at h1
    rw [reduce_eq_zero_iff3 (hCosetVal _).le, hCosetVal _] at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hxI, hsum⟩ := exists_trace_residue_ne_zero t ht
  have hyx : ∀ ι ∈ inertiaGroup E w, ι (y * x) = y * x := fun ι hι => by
    rw [map_mul, hy ι hι, hxI ι hι]
  refine ⟨trace E w (y * x), fun ρ hρ => trace_decomp_invariant hyx hρ, ?_⟩
  have hCosetLe : ∀ q ∈ (Finset.univ : Finset (decompositionModInertia E w)),
      w (cosetRep E w q y / y * cosetRep E w q x) ≤ 1 := fun q _ => by
    rw [map_mul, hCosetVal q, one_mul, cosetRep_mem q]; exact hx
  have hTraceDiv : trace E w (y * x) / y = ∑ q, cosetRep E w q y / y * cosetRep E w q x := by
    simp only [trace, map_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hle : w (trace E w (y * x) / y) ≤ 1 := by rw [hTraceDiv]; exact w.map_sum_le hCosetLe
  have hReduceNe : reduce w (trace E w (y * x) / y) ≠ 0 := by
    rw [hTraceDiv, reduce_sum _ _ hCosetLe]
    refine fun h => hsum ?_
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [reduce_mul2 (hCosetVal q).le (by rw [cosetRep_mem q]; exact hx)]
  have hTraceEq15 : w (trace E w (y * x) / y) = 1 :=
    le_antisymm hle (not_lt.1 fun h => hReduceNe ((reduce_eq_zero_iff3 hle).2 h))
  rwa [map_div₀, div_eq_one_iff_eq hwy] at hTraceEq15

theorem exists_decomposition_fixed_approx {c : N} (hFixed64 : ∀ ι ∈ inertiaGroup E w, ι c = c)
    (hClose8 : ∀ ρ ∈ decompositionGroup E w, w (ρ c - c) < 1) :
    ∃ z, (∀ ρ ∈ decompositionGroup E w, ρ z = z) ∧ w (z - c) < 1 := by
  have ht : (fun _ => 1 : decompositionModInertia E w → ValuationResidueField2 w) ≠ 0 := fun h => by
    simpa using congr_fun h (QuotientGroup.mk 1)
  obtain ⟨u, hu, huBound, hsum⟩ := exists_trace_residue_ne_zero _ ht
  have hCosetLe : ∀ q ∈ (Finset.univ : Finset (decompositionModInertia E w)), w (cosetRep E w q u) ≤ 1 :=
    fun q _ => by rw [cosetRep_mem q]; exact hu
  have hle : w (trace E w u) ≤ 1 := w.map_sum_le hCosetLe
  have hReduceNe : reduce w (trace E w u) ≠ 0 := by
    rw [trace, reduce_sum _ _ hCosetLe]
    simpa only [one_mul] using hsum
  have hTraceEq15 : w (trace E w u) = 1 :=
    le_antisymm hle (not_lt.1 fun h => hReduceNe ((reduce_eq_zero_iff3 hle).2 h))
  have hT : trace E w u ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hTraceEq15]; exact one_ne_zero)
  have hcu : ∀ ι ∈ inertiaGroup E w, ι (c * u) = c * u := fun ι hι => by
    rw [map_mul, hFixed64 ι hι, huBound ι hι]
  refine ⟨trace E w (c * u) / trace E w u, fun ρ hρ => ?_, ?_⟩
  · rw [map_div₀, trace_decomp_invariant hcu hρ, trace_decomp_invariant huBound hρ]
  have hdiff : trace E w (c * u) / trace E w u - c =
      (∑ q, (cosetRep E w q c - c) * cosetRep E w q u) / trace E w u := by
    have hsum' : ∑ q, (cosetRep E w q c - c) * cosetRep E w q u =
        trace E w (c * u) - c * trace E w u := by
      simp only [trace, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum', sub_div, mul_div_assoc, div_self hT, mul_one]
  rw [hdiff, map_div₀, hTraceEq15, div_one]
  refine w.map_sum_lt one_ne_zero fun q _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (by rw [cosetRep_mem q]; exact hu)).trans_lt
    (hClose8 _ (cosetRep_mem q))

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.InertiaResidue
