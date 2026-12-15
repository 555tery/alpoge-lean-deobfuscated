/- Reading edition
Bounds the second-variable degree of specializations, determinants and Sylvester matrix
entries of bivariate polynomials, factors a polynomial with enough roots as a product, and
produces low-degree rational representations for curve pairs.
-/

import Mathlib
import P.AdditionalResults.B.BidegreeBoxesAndPlaneCurves
import P.AdditionalResults.B.BidegreeBoxSubmoduleAndCoordinates
import P.AdditionalResults.A.AuxiliaryPolynomialSetup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem eval_C_eq_swap_map (G : L[X][X]) (y : L) :
    G.eval (Polynomial.C y) = (Bivariate.swap G).map (evalRingHom y) := by
  have hc : (evalRingHom y).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id,
      eval_monomial, Polynomial.map_C]
    simp

theorem nat_degree_eval_const_le (G : L[X][X]) (y : L) :
    (G.eval (Polynomial.C y)).natDegree ≤ degreeInX G := by
  rw [eval_C_eq_swap_map]
  exact natDegree_map_le

theorem eval_const_ne_zero {m : ℕ} {SampleDomain : L[X][X]} (h : IsAdmissibleCurve m SampleDomain) (y : L) :
    SampleDomain.eval (Polynomial.C y) ≠ 0 := by
  rw [eval_C_eq_swap_map]
  exact map_eval_ne_zero (isCurve_swap_iff.mpr h) y

theorem eq_prod_roots_of_card_ge {p : L[X]} (hp : p ≠ 0) {S : Finset L} (hS : ∀ a, a ∈ S ↔ p.eval a = 0)
    (hdeg : p.natDegree ≤ S.card) :
    p.natDegree = S.card ∧ p = Polynomial.C p.leadingCoeff * ∏ a ∈ S, (X - Polynomial.C a) := by
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    exact (mem_roots hp).2 ((hS a).1 ha)
  have h1 : S.card ≤ Multiset.card p.roots := by
    simpa using Multiset.card_le_card hle
  have h2 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (by simp only [Finset.card_val]; omega)
  have hr : Multiset.card p.roots = p.natDegree := by omega
  refine ⟨by omega, ?_⟩
  symm
  rw [Finset.prod_eq_multiset_prod, heq]
  exact C_leadingCoeff_mul_prod_multiset_X_sub_C hr

theorem det_swapDegree_le {k d : ℕ} (M : Matrix (Fin k) (Fin k) L[X][X])
    (hM : ∀ i j, degreeInX (M i j) ≤ d) : degreeInX M.det ≤ k * d := by
  unfold degreeInX
  rw [Matrix.det_apply, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (Bivariate.swap (M (σ i) i)).natDegree ≤ ∑ _i : Fin k, d :=
        Finset.sum_le_sum (fun i _ => hM _ _)
    _ = k * d := by simp

theorem sylvester_entry_swapDegree_le {m1 hStepBound27 : ℕ} (F G : L[X][X][X]) (d : ℕ)
    (hF : ∀ k, degreeInX (F.coeff k) ≤ d) (hG : ∀ k, degreeInX (G.coeff k) ≤ d) (i j : Fin (m1 + hStepBound27)) :
    degreeInX (sylvester F G m1 hStepBound27 i j) ≤ d := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG _
    · simp [degreeInX]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hF _
    · simp [degreeInX]

end C

theorem exists_rational_fiber_discrepancy {m : ℕ} {polyP polyQ : L[X][X]} (h1 : IsAdmissibleCurve m polyP) (h2 : IsAdmissibleCurve m polyQ) :
    ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
      ∀ x : L, Full2 polyP polyQ x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * fiberDiscrepancy polyP polyQ x := by
  classical
  obtain ⟨F, hFDef⟩ : ∃ F : L[X][X][X], F = polyP.map (Polynomial.C : L[X] →+* L[X][X]) := ⟨_, rfl⟩
  obtain ⟨G, hGDef⟩ : ∃ G : L[X][X][X],
      G = polyQ.map (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) := ⟨_, rfl⟩
  obtain ⟨R, hRDef⟩ : ∃ R : L[X][X], R = resultant F G (yDegree polyP) (yDegree polyQ) := ⟨_, rfl⟩
  obtain ⟨n, hnEq2⟩ : ∃ n : ℕ, n = yDegree polyP * degreeInX polyQ := ⟨_, rfl⟩
  have hm : 1 ≤ m := le_trans h1.2.1 h1.2.2.1
  have hOneLeSq : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hnpos : 0 < n := hnEq2 ▸ Nat.mul_pos h1.2.2.2.1 h2.2.1
  have hF : ∀ k, degreeInX (F.coeff k) ≤ degreeInX polyP := by
    intro k
    rw [hFDef, coeff_map]
    unfold degreeInX
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
    exact (C.xDegree_le_iff.mp le_rfl) k
  have hG : ∀ k, degreeInX (G.coeff k) ≤ degreeInX polyP := by
    intro k
    rw [hGDef, coeff_map, coe_mapRingHom]
    unfold degreeInX
    rw [Bivariate.swap_map_C, natDegree_C]
    exact Nat.zero_le _
  have hR : degreeInX R ≤ (yDegree polyP + yDegree polyQ) * degreeInX polyP := by
    rw [hRDef]
    exact C.det_swapDegree_le _ (C.sylvester_entry_swapDegree_le F G _ hF hG)
  have hbound : (yDegree polyP + yDegree polyQ) * degreeInX polyP ≤ 2 * m ^ 2 := by
    calc (yDegree polyP + yDegree polyQ) * degreeInX polyP ≤ (m + m) * m :=
          Nat.mul_le_mul (Nat.add_le_add h1.2.2.2.2 h2.2.2.2.2) h1.2.2.1
      _ = 2 * m ^ 2 := by ring
  have hQ : ∀ k, (R.coeff k).natDegree ≤ 2 * m ^ 2 := fun k =>
    (C.xDegree_le_iff.mp (hR.trans hbound)) k
  refine ⟨Polynomial.C (n : L) * X * R.coeff n + R.coeff (n - 1), R.coeff n, ?_, ?_, ?_⟩
  · have e1 : (Polynomial.C (n : L) * X * R.coeff n).natDegree ≤ 1 + 2 * m ^ 2 :=
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) (hQ n))
    have e2 := hQ (n - 1)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  · have := hQ n
    omega
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨fiberPoly, hFiberDef⟩ : ∃ fiberPoly : L[X], fiberPoly = eval2 polyP x := ⟨_, rfl⟩
  have hFiberNe : fiberPoly ≠ 0 := hFiberDef ▸ C.map_eval_ne_zero h1 x
  obtain ⟨S1, hSOneEq⟩ : ∃ S1 : Finset L, S1 = periodPoints2 polyP x := ⟨_, rfl⟩
  have hS1 : ∀ y, y ∈ S1 ↔ fiberPoly.eval y = 0 := fun y => by
    rw [hSOneEq, hFiberDef]
    unfold periodPoints2
    rw [Multiset.mem_toFinset, mem_roots (hFiberDef ▸ hFiberNe), IsRoot.def]
  have hS1Card : S1.card = yDegree polyP := hSOneEq ▸ hx1
  obtain ⟨-, hFiberProd⟩ := C.eq_prod_roots_of_card_ge hFiberNe hS1
    (by rw [hS1Card, hFiberDef]; unfold eval2; exact natDegree_map_le)
  obtain ⟨g, hg⟩ : ∃ g : L → L[X], ∀ y, g y = eval2 (Bivariate.swap polyQ) y := ⟨_, fun _ => rfl⟩
  have hgne : ∀ y, g y ≠ 0 := fun y => (hg y) ▸ C.map_eval_ne_zero (C.isCurve_swap_iff.mpr h2) y
  obtain ⟨rootSets, hRootsDef⟩ : ∃ rootSets : L → Finset L, ∀ y, rootSets y = periodPoints2 (Bivariate.swap polyQ) y :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ y x', x' ∈ rootSets y ↔ (g y).eval x' = 0 := fun y x' => by
    rw [hRootsDef, hg]
    unfold periodPoints2
    rw [Multiset.mem_toFinset, mem_roots (hg y ▸ hgne y), IsRoot.def]
  have hRootsCard : ∀ y ∈ S1, (rootSets y).card = degreeInX polyQ := by
    intro y hy
    rw [hRootsDef]
    exact hx2 y (hSOneEq ▸ hy)
  have hgProd : ∀ y ∈ S1,
      g y = Polynomial.C (g y).leadingCoeff * ∏ a ∈ rootSets y, (X - Polynomial.C a) := fun y hy =>
    (C.eq_prod_roots_of_card_ge (hgne y) (hS2 y)
      (by rw [hRootsCard y hy, hg]; unfold eval2; exact natDegree_map_le)).2
  have hc : (evalRingHom x).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  have hF' : F.map (Polynomial.mapRingHom (evalRingHom x)) = fiberPoly.map Polynomial.C := by
    rw [hFDef, hFiberDef]
    unfold eval2
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => by simp
  have hG' : G.map (Polynomial.mapRingHom (evalRingHom x)) = polyQ := by
    rw [hGDef, Polynomial.map_map]
    have : (Polynomial.mapRingHom (evalRingHom x)).comp
        (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) = RingHom.id L[X] :=
      RingHom.ext fun c => by simp [hc]
    rw [this, Polynomial.map_id]
  have hResEval : R.map (evalRingHom x) = resultant (fiberPoly.map Polynomial.C) polyQ (yDegree polyP) (yDegree polyQ) := by
    have h := resultant_map_map F G (yDegree polyP) (yDegree polyQ) (Polynomial.mapRingHom (evalRingHom x))
    rw [hF', hG', coe_mapRingHom] at h
    rw [h, hRDef]
  have hMapFactorization : fiberPoly.map Polynomial.C = Polynomial.C (Polynomial.C fiberPoly.leadingCoeff) *
      ∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a)) := by
    conv_lhs => rw [hFiberProd]
    simp [Polynomial.map_prod]
  have hProdNatDegree : (∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a) : L[X][X])).natDegree = yDegree polyP := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hS1Card]
  have hResProd : R.map (evalRingHom x) =
      Polynomial.C (fiberPoly.leadingCoeff ^ yDegree polyQ) * ∏ a ∈ S1, g a := by
    rw [hResEval, hMapFactorization, resultant_C_mul_left]
    conv_lhs => rw [← hProdNatDegree]
    rw [resultant_prod_left S1 (fun a => (X - Polynomial.C (Polynomial.C a) : L[X][X])) polyQ (yDegree polyQ)
      (by simp) le_rfl, map_pow]
    congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (g := polyQ) (n := yDegree polyQ) (r := Polynomial.C a) le_rfl, hg,
      C.eval_C_eq_swap_map]
    rfl
  obtain ⟨T, hTDef⟩ : ∃ T : Finset (L × L),
      T = (S1 ×ˢ S1.biUnion rootSets).filter (fun p => p.2 ∈ rootSets p.1) := ⟨_, rfl⟩
  have hT : ∀ p, p ∈ T ↔ p.1 ∈ S1 ∧ p.2 ∈ rootSets p.1 := by
    intro p
    rw [hTDef, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hMem146, _⟩, h2'⟩
      exact ⟨hMem146, h2'⟩
    · rintro ⟨hMem146, h2'⟩
      exact ⟨⟨hMem146, Finset.mem_biUnion.2 ⟨_, hMem146, h2'⟩⟩, h2'⟩
  obtain ⟨c, hcDef⟩ : ∃ c : L, c = fiberPoly.leadingCoeff ^ yDegree polyQ * ∏ a ∈ S1, (g a).leadingCoeff :=
    ⟨_, rfl⟩
  have hcNe : c ≠ 0 := by
    rw [hcDef]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2 hFiberNe))
      (Finset.prod_ne_zero_iff.2 fun a _ => leadingCoeff_ne_zero.2 (hgne a))
  have hres : R.map (evalRingHom x) = Polynomial.C c * ∏ p ∈ T, (X - Polynomial.C p.2) := by
    rw [hResProd, Finset.prod_congr rfl hgProd, Finset.prod_mul_distrib,
      Finset.prod_finset_product T S1 rootSets hT (f := fun p => X - Polynomial.C p.2), hcDef,
      map_mul, map_prod, mul_assoc]
  have hTcard : T.card = n := by
    rw [Finset.card_eq_sum_ones, Finset.sum_finset_product T S1 rootSets hT]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hRootsCard, Finset.sum_const, smul_eq_mul, hS1Card, hnEq2]
  have hProdMonic : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).Monic :=
    monic_prod_of_monic _ _ (fun p _ => monic_X_sub_C _)
  have hdeg : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).natDegree = n := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hTcard]
  have hnext : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).nextCoeff = -∑ p ∈ T, p.2 :=
    prod_X_sub_C_nextCoeff (s := T) (fun p => p.2)
  have hCoeffEval : ∀ k, (R.coeff k).eval x = (R.map (evalRingHom x)).coeff k := fun k => by
    rw [coeff_map, coe_evalRingHom]
  have hQx : (R.coeff n).eval x = c := by
    rw [hCoeffEval, hres, coeff_C_mul, ← hdeg, hProdMonic.coeff_natDegree, mul_one]
  have hPx : (R.coeff (n - 1)).eval x = c * (-∑ p ∈ T, p.2) := by
    rw [hCoeffEval, hres, coeff_C_mul, ← hnext, nextCoeff_of_natDegree_pos (by omega), hdeg]
  have hsum : ∑ p ∈ T, p.2 = ∑ y ∈ periodPoints2 polyP x, ∑ x' ∈ periodPoints2 (Bivariate.swap polyQ) y, x' := by
    rw [Finset.sum_finset_product T S1 rootSets hT, hSOneEq]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hRootsDef]
  refine ⟨by rw [hQx]; exact hcNe, ?_⟩
  rw [fiberDiscrepancy, ← hsum, ← hnEq2]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hQx, hPx]
  ring

end TwoEmbeddingInterpolation
