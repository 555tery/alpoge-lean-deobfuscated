/- Reading edition
Uses products of linear factors over valuation-integral elements to build, for an
inertia-fixed integral element, a polynomial with nearly decomposition-invariant integral
coefficients having it as an approximate simple root.
-/

module

public import P.AbelianHeights.I.InertiaFixedReductionIndependence
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.InertiaResidue
open Polynomial
open scoped NNReal

variable {E N : Type*} [Field E] [Field N] [Algebra E N] [FiniteDimensional E N]
  {w : Valuation N ℝ≥0}

private theorem reduce_coe3 (x : w.valuationSubring) :
    reduce w (x : N) = IsLocalRing.residue _ x := by
  unfold reduce
  split_ifs with h
  · rfl
  · exact absurd ((w.mem_valuationSubring_iff _).1 x.2) h

private theorem val_lt_one_of_residue_zero {x : w.valuationSubring}
    (hx : IsLocalRing.residue _ x = 0) : w (x : N) < 1 := by
  rw [← reduce_coe3] at hx
  exact (reduce_eq_zero_iff3 ((w.mem_valuationSubring_iff _).1 x.2)).1 hx

private theorem val_sub_le_one {x z : N} (hx : w x ≤ 1) (hz : w z ≤ 1) : w (x - z) ≤ 1 :=
  (w.map_sub x z).trans (max_le hx hz)

private theorem map_prod_X_sub_C_coeff {ι F : Type*} [FunLike F N N] [RingHomClass F N N] (φ : F)
    (S : Finset ι) (a : ι → N) (n : ℕ) :
    φ ((∏ q ∈ S, (X - C (a q))).coeff n) = (∏ q ∈ S, (X - C (φ (a q)))).coeff n := by
  change (φ : N →+* N) _ = _
  rw [← coeff_map, Polynomial.map_prod]
  simp

private theorem prod_X_sub_C_map {ι : Type*} (S : Finset ι) (a : ι → N) (ha : ∀ q, w (a q) ≤ 1) :
    ∏ q ∈ S, (X - C (a q)) = (∏ q ∈ S, (X - C (⟨a q, (w.mem_valuationSubring_iff _).2 (ha q)⟩ :
      w.valuationSubring))).map w.valuationSubring.subtype := by
  simp [Polynomial.map_prod]

private theorem prod_X_sub_C_coeff_val_le_one {ι : Type*} (S : Finset ι) (a : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (n : ℕ) : w ((∏ q ∈ S, (X - C (a q))).coeff n) ≤ 1 := by
  rw [prod_X_sub_C_map S a ha, coeff_map]
  exact (w.mem_valuationSubring_iff _).1 (Subtype.property _)

private theorem prod_coeff_sub_val_lt_one {ι : Type*} (S : Finset ι) (a b : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (hb : ∀ q, w (b q) ≤ 1)
    (hab : ∀ q ∈ S, reduce w (a q) = reduce w (b q)) (n : ℕ) :
    w ((∏ q ∈ S, (X - C (a q))).coeff n - (∏ q ∈ S, (X - C (b q))).coeff n) < 1 := by
  rw [prod_X_sub_C_map S a ha, prod_X_sub_C_map S b hb, coeff_map, coeff_map, ← map_sub,
    ValuationSubring.coe_subtype]
  apply val_lt_one_of_residue_zero
  rw [map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, Polynomial.map_prod, Polynomial.map_prod]
  refine congrArg (fun P : (ValuationResidueField2 w)[X] => P.coeff n) (Finset.prod_congr rfl fun q hq => ?_)
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [← reduce_coe3, ← reduce_coe3]
  exact congrArg (fun c => X - C c) (hab q hq)

private theorem prod_eval_val_lt_one {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (hMem141 : q0 ∈ S) (h0 : w (y - a q0) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).eval y) < 1 := by
  classical
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.mul_prod_erase S (fun q => y - a q) hMem141, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le
    (Finset.prod_le_one fun q _ => val_sub_le_one hy1 (ha q))).trans_lt h0

private theorem prod_derivative_eval_val_eq_one {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (hMem141 : q0 ∈ S) (h0 : w (y - a q0) < 1)
    (hNonzero : ∀ q ∈ S, q ≠ q0 → ¬ w (y - a q) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).derivative.eval y) = 1 := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, ← Finset.add_sum_erase S _ hMem141]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  have main : w (∏ q ∈ S.erase q0, (y - a q)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun q hq => ?_
    exact le_antisymm (val_sub_le_one hy1 (ha q))
      (not_lt.1 (hNonzero q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)))
  have hSumLtOne : w (∑ q ∈ S.erase q0, ∏ b ∈ S.erase q, (y - a b)) < 1 := by
    refine w.map_sum_lt one_ne_zero fun q hq => ?_
    rw [← Finset.mul_prod_erase (S.erase q) (fun b => y - a b)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hq).symm, hMem141⟩), map_mul, map_prod]
    exact (mul_le_of_le_one_right zero_le
      (Finset.prod_le_one fun b _ => val_sub_le_one hy1 (ha b))).trans_lt h0
  rw [w.map_add_eq_of_lt_left (main ▸ hSumLtOne), main]
theorem exists_hensel_polynomial {y : N} (hy1 : w y ≤ 1) (hy : ∀ ι ∈ inertiaGroup E w, ι y = y) :
    ∃ P : N[X], (∀ i, w (P.coeff i) ≤ 1 ∧ (∀ ι ∈ inertiaGroup E w, ι (P.coeff i) = P.coeff i) ∧
      ∀ ρ ∈ decompositionGroup E w, w (ρ (P.coeff i) - P.coeff i) < 1) ∧
      w (P.eval y) < 1 ∧ w (P.derivative.eval y) = 1 := by
  classical
  let F : decompositionModInertia E w → N := fun q => cosetRep E w q y
  have hFLeOne : ∀ q, w (F q) ≤ 1 := fun q => ((cosetRep_mem q) y).trans_le hy1
  have hFI : ∀ q, ∀ ι ∈ inertiaGroup E w, ι (F q) = F q := fun q => decomp_preserves_inertia_fixed hy (cosetRep_mem q)
  let one : decompositionModInertia E w := QuotientGroup.mk (⟨1, (decompositionGroup E w).one_mem⟩ : decompositionGroup E w)
  have hFOne : F one = y := (cosetRep_mk_apply (decompositionGroup E w).one_mem hy).trans (AlgEquiv.one_apply y)
  have : Nonempty (decompositionModInertia E w) := ⟨one⟩
  let r : decompositionModInertia E w → ValuationResidueField2 w := fun q => reduce w (F q)
  have hResEq : ∀ p q, r p = r q ↔ w (F p - F q) < 1 := fun p q =>
    reduce_eq_iff (hFLeOne p) (hFLeOne q)
  let repr : decompositionModInertia E w → decompositionModInertia E w := fun q => Function.invFun r (r q)
  have hReprEq : ∀ q, r (repr q) = r q := fun q => Function.invFun_eq ⟨q, rfl⟩
  let S : Finset (decompositionModInertia E w) := Finset.univ.image repr
  have hImgMem : ∀ q, repr q ∈ S := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : ∀ q ∈ S, repr q = q := by
    intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    change Function.invFun r (r (repr p)) = Function.invFun r (r p)
    rw [hReprEq]
  have hinj : ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q := by
    intro p hp q hq h
    rw [← hS p hp, ← hS q hq]
    change Function.invFun r (r p) = Function.invFun r (r q)
    rw [h]
  have hMem141 : repr one ∈ S := hImgMem one
  have h0 : w (y - F (repr one)) < 1 := by
    have h := (hResEq _ _).1 (hReprEq one)
    rwa [hFOne, ← neg_sub, Valuation.map_neg] at h
  have hNonzero : ∀ q ∈ S, q ≠ repr one → ¬ w (y - F q) < 1 := by
    intro q hq hNe h
    refine hNe (hinj q hq _ hMem141 ?_)
    rw [hReprEq, hResEq, hFOne, ← neg_sub, Valuation.map_neg]
    exact h
  refine ⟨∏ q ∈ S, (X - C (F q)), fun i => ⟨prod_X_sub_C_coeff_val_le_one S F hFLeOne i, fun ι hι => ?_,
    fun ρ hρ => ?_⟩, prod_eval_val_lt_one hFLeOne hy1 hMem141 h0, prod_derivative_eval_val_eq_one hFLeOne hy1 hMem141 h0 hNonzero⟩
  · rw [map_prod_X_sub_C_coeff]
    simp only [fun q => hFI q ι hι]
  · let ρ' : decompositionGroup E w := ⟨ρ, hρ⟩
    have hEquivar : ∀ q, ρ (F q) = F (ρ' • q) := fun q => decomp_apply_cosetRep hρ q hy
    let t : decompositionModInertia E w → decompositionModInertia E w := fun q => repr (ρ' • q)
    have ht : Set.InjOn t S := by
      intro p hp q hq h
      have h1 := congrArg r h
      change r (repr (ρ' • p)) = r (repr (ρ' • q)) at h1
      rw [hReprEq, hReprEq, hResEq, ← hEquivar, ← hEquivar, ← map_sub, hρ] at h1
      exact hinj p hp q hq ((hResEq p q).2 h1)
    have himage : S.image t = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun q _ => hImgMem _)
        (Finset.card_image_of_injOn ht).ge
    have hProdEq : ∏ q ∈ S, (X - C (F (t q))) = ∏ q ∈ S, (X - C (F q)) := by
      rw [← Finset.prod_image (f := fun q => X - C (F q)) ht, himage]
    rw [map_prod_X_sub_C_coeff, ← hProdEq]
    simp only [hEquivar]
    exact prod_coeff_sub_val_lt_one S _ _ (fun q => hFLeOne _) (fun q => hFLeOne _)
      (fun q _ => (hReprEq (ρ' • q)).symm) i

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.InertiaResidue
