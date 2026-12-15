/- Reading edition
Defines the decomposition and inertia subgroups of automorphisms preserving a valuation,
proves inertia is normal in decomposition, and defines coset representatives and a trace
over the quotient that is decomposition invariant.
-/

module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.InertiaResidue
open Polynomial
open scoped NNReal

variable (E : Type*) {N : Type*} [Field E] [Field N] [Algebra E N] (w : Valuation N ℝ≥0)

private theorem algEquiv_apply_inv_apply (σ : N ≃ₐ[E] N) (z : N) : σ (σ⁻¹ z) = z := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

private theorem algEquiv_inv_apply_apply (σ : N ≃ₐ[E] N) (z : N) : σ⁻¹ (σ z) = z := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

def decompositionGroup : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | ∀ z, w (τ z) = w z}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [AlgEquiv.mul_apply, ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [← ha, algEquiv_apply_inv_apply]

def inertiaGroup : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | (∀ z, w (τ z) = w z) ∧ ∀ z, w z ≤ 1 → w (τ z - z) < 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [AlgEquiv.mul_apply, ha.1, hb.1], fun z hz => ?_⟩
    have hsum := w.map_add_lt (ha.2 (b z) ((hb.1 z).trans_le hz)) (hb.2 z hz)
    rwa [sub_add_sub_cancel] at hsum
  one_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [← ha.1, algEquiv_apply_inv_apply], fun z hz => ?_⟩
    rw [← ha.1 (a⁻¹ z - z), map_sub a, algEquiv_apply_inv_apply, Valuation.map_sub_swap]
    exact ha.2 z hz

variable {E w}

theorem inertia_le_decomposition : inertiaGroup E w ≤ decompositionGroup E w := fun _ h => h.1

theorem inertia_conj_mem {σ ι : N ≃ₐ[E] N} (hσ : σ ∈ decompositionGroup E w) (hι : ι ∈ inertiaGroup E w) :
    σ⁻¹ * ι * σ ∈ inertiaGroup E w := by
  have hD : σ⁻¹ * ι * σ ∈ decompositionGroup E w :=
    (decompositionGroup E w).mul_mem ((decompositionGroup E w).mul_mem ((decompositionGroup E w).inv_mem hσ) (inertia_le_decomposition hι)) hσ
  have hinv : ∀ y, w (σ⁻¹ y) = w y := (decompositionGroup E w).inv_mem hσ
  refine ⟨hD, fun z hz => ?_⟩
  calc w ((σ⁻¹ * ι * σ) z - z) = w (σ⁻¹ (ι (σ z) - σ z)) := by
        rw [map_sub σ⁻¹, algEquiv_inv_apply_apply]; rfl
    _ = w (ι (σ z) - σ z) := hinv _
    _ < 1 := hι.2 _ ((hσ z).trans_le hz)

theorem decomp_preserves_inertia_fixed {x : N} (hx : ∀ ι ∈ inertiaGroup E w, ι x = x) {σ : N ≃ₐ[E] N}
    (hσ : σ ∈ decompositionGroup E w) : ∀ ι ∈ inertiaGroup E w, ι (σ x) = σ x := by
  intro ι hι
  calc ι (σ x) = σ ((σ⁻¹ * ι * σ) x) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, algEquiv_apply_inv_apply]
    _ = σ x := by rw [hx _ (inertia_conj_mem hσ hι)]

variable (E w)

abbrev decompositionModInertia := ↥(decompositionGroup E w) ⧸ (inertiaGroup E w).subgroupOf (decompositionGroup E w)

def cosetRep (q : decompositionModInertia E w) : N ≃ₐ[E] N := (Quotient.out q : decompositionGroup E w)

variable {E w}

theorem cosetRep_mem (q : decompositionModInertia E w) : cosetRep E w q ∈ decompositionGroup E w := (Quotient.out q).2

theorem cosetRep_mk_apply {σ : N ≃ₐ[E] N} (hσ : σ ∈ decompositionGroup E w) {x : N}
    (hx : ∀ ι ∈ inertiaGroup E w, ι x = x) : cosetRep E w (QuotientGroup.mk ⟨σ, hσ⟩) x = σ x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((inertiaGroup E w).subgroupOf (decompositionGroup E w))
    (⟨σ, hσ⟩ : decompositionGroup E w)
  rw [cosetRep, hh, Subgroup.coe_mul, AlgEquiv.mul_apply, hx _ (Subgroup.mem_subgroupOf.1 h.2)]

theorem decomp_apply_cosetRep {ρ : N ≃ₐ[E] N} (hρ : ρ ∈ decompositionGroup E w) (q : decompositionModInertia E w) {x : N}
    (hx : ∀ ι ∈ inertiaGroup E w, ι x = x) :
    ρ (cosetRep E w q x) = cosetRep E w ((⟨ρ, hρ⟩ : decompositionGroup E w) • q) x := by
  have key : ∀ g : decompositionGroup E w, cosetRep E w (QuotientGroup.mk g) x = (g : N ≃ₐ[E] N) x :=
    fun g => cosetRep_mk_apply g.2 hx
  conv_rhs => rw [← QuotientGroup.out_eq' q, MulAction.Quotient.smul_mk, key]
  rfl

variable [FiniteDimensional E N]

theorem mem_inertia_of_fixed_reduction {τ : N ≃ₐ[E] N} (hτ : τ ∈ decompositionGroup E w)
    (h : ∀ x, w x ≤ 1 → (∀ ι ∈ inertiaGroup E w, ι x = x) → w (τ x - x) < 1) : τ ∈ inertiaGroup E w := by
  classical
  refine ⟨hτ, fun x hx => ?_⟩
  let root : inertiaGroup E w → w.valuationSubring := fun ι =>
    ⟨(ι : N ≃ₐ[E] N) x, (w.mem_valuationSubring_iff _).2 ((ι.2.1 x).trans_le hx)⟩
  let P : N[X] := (∏ ι : inertiaGroup E w, (X - C (root ι))).map w.valuationSubring.subtype
  have hP : P = ∏ ι : inertiaGroup E w, (X - C ((ι : N ≃ₐ[E] N) x)) := by
    simp [P, root, Polynomial.map_prod]
  have hbound : ∀ k, w (P.coeff k) ≤ 1 := fun k => by
    rw [Polynomial.coeff_map]
    exact (w.mem_valuationSubring_iff _).1 (Subtype.prop _)
  have hfix : ∀ k, ∀ ι ∈ inertiaGroup E w, ι (P.coeff k) = P.coeff k := by
    intro k ι hι
    have hMapEq12 : P.map (ι : N →+* N) = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨ι, hι⟩ : inertiaGroup E w)) _ _ (fun _ => rfl)
    simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff k) hMapEq12
  have hZeroTerm : P.eval x = 0 := by
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  have hTauEstimate : w (τ x) ≤ 1 := (hτ x).trans_le hx
  have hPolyMap6 : (P.map (τ : N →+* N)).eval (τ x) = 0 := by
    rw [Polynomial.eval_map, show τ x = (τ : N →+* N) x from rfl, Polynomial.eval₂_at_apply,
      hZeroTerm, map_zero]
  have hUpper : w (P.eval (τ x)) < 1 := by
    have e1 := Polynomial.eval_eq_sum_range' (p := P) (n := P.natDegree + 1) (by omega) (τ x)
    have e2 := Polynomial.eval_eq_sum_range' (p := P.map (τ : N →+* N)) (n := P.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le) (τ x)
    have hdiff : P.eval (τ x) = ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i - τ (P.coeff i)) * τ x ^ i := by
      calc P.eval (τ x) = P.eval (τ x) - (P.map (τ : N →+* N)).eval (τ x) := by
            rw [hPolyMap6, sub_zero]
        _ = _ := by
            rw [e1, e2, ← Finset.sum_sub_distrib]
            simp only [Polynomial.coeff_map, RingHom.coe_coe, sub_mul]
    rw [hdiff]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hTauEstimate)).trans_lt
      (h _ (hbound i) (hfix i))
  have hProdBound : P.eval (τ x) = ∏ ι : inertiaGroup E w, (τ x - (ι : N ≃ₐ[E] N) x) := by
    rw [hP, Polynomial.eval_prod]
    simp
  obtain ⟨ι, hι⟩ : ∃ ι : inertiaGroup E w, w (τ x - (ι : N ≃ₐ[E] N) x) < 1 := by
    by_contra hNotLe7
    push Not at hNotLe7
    rw [hProdBound, map_prod] at hUpper
    exact (Finset.one_le_prod fun i _ => hNotLe7 i).not_gt hUpper
  have hsum := w.map_add_lt hι (ι.2.2 x hx)
  rwa [sub_add_sub_cancel] at hsum

instance : Fintype (decompositionModInertia E w) := Fintype.ofFinite _

variable (E w) in
def trace (x : N) : N := ∑ q : decompositionModInertia E w, cosetRep E w q x

theorem trace_decomp_invariant {x : N} (hx : ∀ ι ∈ inertiaGroup E w, ι x = x) {ρ : N ≃ₐ[E] N}
    (hρ : ρ ∈ decompositionGroup E w) : ρ (trace E w x) = trace E w x := by
  rw [trace, map_sum]
  simp_rw [decomp_apply_cosetRep hρ _ hx]
  exact Fintype.sum_bijective _ (MulAction.bijective (⟨ρ, hρ⟩ : decompositionGroup E w)) _ _ (fun _ => rfl)

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.InertiaResidue
