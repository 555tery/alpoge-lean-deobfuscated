/- Reading edition
Controls bidegrees under powers, products and rational substitutions of both variables,
and bounds the number and degrees of irreducible factors of a nonzero bivariate polynomial
in a box, including its vertical and horizontal components.
-/

import Mathlib
import P.AdditionalResults.B.BidegreeBoxesAndPlaneCurves
import P.AdditionalResults.B.BidegreeBoxSubmoduleAndCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

namespace C.laws2

variable {L : Type} [Field L]

theorem C_mem_box_natDegree (h : L[X]) : (C h : L[X][X]) ∈ box h.natDegree 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (C h)).natDegree ≤ h.natDegree
    rw [Bivariate.swap_C]
    exact natDegree_map_le
  · show (C h : L[X][X]).natDegree ≤ 0
    rw [natDegree_C]

theorem mapC_mem_box (q : L[X]) : (q.map C : L[X][X]) ∈ box 0 q.natDegree := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (q.map C)).natDegree ≤ 0
    rw [Bivariate.swap_map_C, natDegree_C]
  · show (q.map C).natDegree ≤ q.natDegree
    exact natDegree_map_le

theorem one_mem_box : (1 : L[X][X]) ∈ box 0 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (1 : L[X][X])).natDegree ≤ 0
    rw [map_one, natDegree_one]
  · show (1 : L[X][X]).natDegree ≤ 0
    rw [natDegree_one]

theorem pow_mem_box {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (n : ℕ) :
    G ^ n ∈ box (n * p) (n * q) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact one_mem_box
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul, add_mul, one_mul]
    exact TwoEmbeddingInterpolation.C.mul_mem_box ih hG

noncomputable def clearedSubstitution3 (m : ℕ) (numX denX q : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (m + 1), C (q.coeff i) * numX ^ i * denX ^ (m - i)

theorem natDegree_homogScale_le {m E : ℕ} {numX denX : L[X]} (h0 : numX.natDegree ≤ E)
    (h1 : denX.natDegree ≤ E) (q : L[X]) : (clearedSubstitution3 m numX denX q).natDegree ≤ m * E := by
  unfold clearedSubstitution3
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (q.coeff i) * numX ^ i * denX ^ (m - i)).natDegree
      ≤ (C (q.coeff i) * numX ^ i).natDegree + (denX ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ (0 + i * E) + (m - i) * E :=
        add_le_add (natDegree_mul_le.trans
          (add_le_add (natDegree_C _).le (natDegree_pow_le_of_le i h0)))
          (natDegree_pow_le_of_le _ h1)
    _ = m * E := by rw [zero_add, ← add_mul, Nat.add_sub_cancel' hi']

theorem eval_cleared_substitution {m : ℕ} {numX denX q : L[X]} (hq : q.natDegree ≤ m) (x : L)
    (hx : denX.eval x ≠ 0) :
    (clearedSubstitution3 m numX denX q).eval x = denX.eval x ^ m * q.eval (numX.eval x / denX.eval x) := by
  unfold clearedSubstitution3
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hPowBound8 : denX.eval x ^ m = denX.eval x ^ i * denX.eval x ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  simp only [eval_mul, eval_C, eval_pow]
  rw [hPowBound8, div_pow]
  field_simp

noncomputable def subst (m : ℕ) (numX denX numY hCombinedBound5 : L[X]) (G : L[X][X]) : L[X][X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (clearedSubstitution3 m numX denX (G.coeff j)) * (numY.map C) ^ j * (hCombinedBound5.map C) ^ (m - j)

theorem subst_mem_box {m E : ℕ} {numX denX numY hCombinedBound5 : L[X]} (h0 : numX.natDegree ≤ E)
    (h1 : denX.natDegree ≤ E) (hNumYDeg : numY.natDegree ≤ E) (hDenYDeg : hCombinedBound5.natDegree ≤ E)
    (G : L[X][X]) : subst m numX denX numY hCombinedBound5 G ∈ box (m * E) (m * E) := by
  rw [← TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  rw [TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff]
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a1 : (C (clearedSubstitution3 m numX denX (G.coeff j)) : L[X][X]) ∈ box (m * E) 0 :=
    TwoEmbeddingInterpolation.C.box_mono (natDegree_homogScale_le h0 h1 _) le_rfl (C_mem_box_natDegree _)
  have a2 : (numY.map C) ^ j ∈ box 0 (j * E) :=
    TwoEmbeddingInterpolation.C.box_mono (by simp) (Nat.mul_le_mul_left _ hNumYDeg) (pow_mem_box (mapC_mem_box numY) j)
  have a3 : (hCombinedBound5.map C) ^ (m - j) ∈ box 0 ((m - j) * E) :=
    TwoEmbeddingInterpolation.C.box_mono (by simp) (Nat.mul_le_mul_left _ hDenYDeg)
      (pow_mem_box (mapC_mem_box hCombinedBound5) (m - j))
  have := TwoEmbeddingInterpolation.C.mul_mem_box (TwoEmbeddingInterpolation.C.mul_mem_box a1 a2) a3
  refine TwoEmbeddingInterpolation.C.box_mono (by simp) ?_ this
  have : 0 + j * E + (m - j) * E = (j + (m - j)) * E := by ring
  rw [this, Nat.add_sub_cancel' hj']

theorem evalEval_subst {m : ℕ} {numX denX numY hCombinedBound5 : L[X]} {G : L[X][X]} (hG : G ∈ box m m)
    (x y : L) (hx : denX.eval x ≠ 0) (hy : hCombinedBound5.eval y ≠ 0) :
    evalEval x y (subst m numX denX numY hCombinedBound5 G) = denX.eval x ^ m * hCombinedBound5.eval y ^ m *
      evalEval (numX.eval x / denX.eval x) (numY.eval y / hCombinedBound5.eval y) G := by
  have hNatDegLt : G.natDegree < m + 1 := Nat.lt_succ_of_le hG.2
  have hCoeffDeg : ∀ j, (G.coeff j).natDegree ≤ m := fun j => (TwoEmbeddingInterpolation.C.xDegree_le_iff.mp hG.1) j
  unfold subst
  rw [evalEval_finsetSum]
  conv_rhs => rw [evalEval, eval_eq_sum_range' hNatDegLt, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [evalEval_mul, evalEval_mul, evalEval_C, evalEval_pow, evalEval_pow, evalEval_map_C,
    evalEval_map_C, eval_cleared_substitution (hCoeffDeg j) x hx, eval_mul, eval_pow, eval_C]
  have hPowBound8 : hCombinedBound5.eval y ^ m = hCombinedBound5.eval y ^ j * hCombinedBound5.eval y ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [hPowBound8, div_pow]
  field_simp


theorem xDegree_one : degreeInX (1 : L[X][X]) = 0 := by
  unfold degreeInX
  rw [map_one, natDegree_one]

theorem degrees_of_unit (u : (L[X][X])ˣ) : degreeInX (u : L[X][X]) = 0 ∧ yDegree (u : L[X][X]) = 0 := by
  have h := congrArg (fun G : L[X][X] => (degreeInX G, yDegree G)) u.mul_inv
  simp only [Prod.mk.injEq] at h
  rw [TwoEmbeddingInterpolation.C.xDegree_mul u.ne_zero u⁻¹.ne_zero, TwoEmbeddingInterpolation.C.yDegree_mul u.ne_zero u⁻¹.ne_zero, xDegree_one] at h
  have h2 : yDegree (1 : L[X][X]) = 0 := natDegree_one
  rw [h2] at h
  omega

theorem evalEval_unit_ne_zero (u : (L[X][X])ˣ) (x y : L) : evalEval x y (u : L[X][X]) ≠ 0 := by
  intro h
  have := congrArg (evalEval x y) u.mul_inv
  rw [evalEval_mul, h, zero_mul, evalEval_one] at this
  exact zero_ne_one this

theorem one_le_bidegree_of_irreducible2 {f : L[X][X]} (hf : Irreducible f) : 1 ≤ degreeInX f + yDegree f := by
  by_contra h
  have hX : degreeInX f = 0 := by omega
  have hY : yDegree f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have h2 : (f.coeff 0).natDegree = 0 :=
    Nat.le_zero.mp (TwoEmbeddingInterpolation.C.xDegree_le_iff.mp (le_of_eq hX) 0)
  have h3 : f.coeff 0 = C ((f.coeff 0).coeff 0) := eq_C_of_natDegree_eq_zero h2
  have hc : (f.coeff 0).coeff 0 ≠ 0 := by
    intro hc
    apply hf.ne_zero
    rw [h1, h3, hc, C_0, C_0]
  apply hf.not_isUnit
  rw [h1, h3]
  exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hc))

theorem card_le_bidegree_of_prod_irreducible (s : Multiset L[X][X]) (hs : ∀ f ∈ s, Irreducible f) :
    s.prod ≠ 0 ∧ Multiset.card s ≤ degreeInX s.prod + yDegree s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | cons a s ih =>
    have ha : Irreducible a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, hle⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons]
      exact mul_ne_zero ha.ne_zero h0
    · rw [Multiset.prod_cons, Multiset.card_cons, TwoEmbeddingInterpolation.C.xDegree_mul ha.ne_zero h0,
        TwoEmbeddingInterpolation.C.yDegree_mul ha.ne_zero h0]
      have := one_le_bidegree_of_irreducible2 ha
      omega

theorem degrees_le_of_dvd {f G : L[X][X]} (hG : G ≠ 0) (h : f ∣ G) :
    degreeInX f ≤ degreeInX G ∧ yDegree f ≤ yDegree G := by
  obtain ⟨r, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hG
  have hr : r ≠ 0 := right_ne_zero_of_mul hG
  rw [TwoEmbeddingInterpolation.C.xDegree_mul hf hr, TwoEmbeddingInterpolation.C.yDegree_mul hf hr]
  omega

theorem one_le_yDegree_of_many_points {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : degreeInX f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ zeroLocus3 f)
    (hinj : Set.InjOn Prod.fst (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ yDegree f := by
  classical
  by_contra h
  have hY : yDegree f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have hDegLe72 : (f.coeff 0).natDegree ≤ m := TwoEmbeddingInterpolation.C.xDegree_le_iff.mp hb 0
  have hz : f.coeff 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (P.image Prod.fst)
    · intro x hx
      obtain ⟨z, hzMem, rfl⟩ := Finset.mem_image.mp hx
      have := hP z hzMem
      change evalEval z.1 z.2 f = 0 at this
      rw [h1, evalEval_C] at this
      exact this
    · rw [Finset.card_image_of_injOn hinj]
      omega
  apply hf
  rw [h1, hz, C_0]

theorem swap_ne_zero {f : L[X][X]} (hf : f ≠ 0) : Bivariate.swap f ≠ 0 := by
  intro h
  apply hf
  rw [← Bivariate.swap_swap_apply f, h, map_zero]

theorem one_le_xDegree_of_many_points {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : yDegree f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ zeroLocus3 f)
    (hinj : Set.InjOn Prod.snd (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ degreeInX f := by
  classical
  have key := one_le_yDegree_of_many_points (m := m) (swap_ne_zero hf)
    (by rw [TwoEmbeddingInterpolation.C.xDegree_swap]; exact hb) (P.image Prod.swap) ?_ ?_ ?_
  · rwa [TwoEmbeddingInterpolation.C.yDegree_swap] at key
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [TwoEmbeddingInterpolation.C.mem_zeroLocus_swap_iff, Prod.swap_swap]
    exact hP w hw
  · intro a ha b hb' hab
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have : z = w := hinj (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hw) hab
    rw [this]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective]
    exact hc

theorem finite_vertical_components (G : L[X][X]) (hG : G ≠ 0) :
    ∃ S : Finset L, S.card ≤ degreeInX G ∧ ∀ x : L, G.map (evalRingHom x) = 0 → x ∈ S := by
  classical
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  refine ⟨G.leadingCoeff.roots.toFinset, ?_, fun x hx => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (TwoEmbeddingInterpolation.C.xDegree_le_iff.mp le_rfl G.natDegree))
  · rw [Multiset.mem_toFinset, mem_roots hlc, IsRoot.def]
    have := congrArg (fun P : L[X] => P.coeff G.natDegree) hx
    simpa [coeff_map] using this

theorem coeff_eval_C_eq_swap (G : L[X][X]) (y : L) (i : ℕ) :
    (G.eval (C y)).coeff i = ((Bivariate.swap G).coeff i).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, eval_monomial, ← C_pow, coeff_mul_C]
    simp

end C.laws2

theorem exists_cleared_rational_substitution {L : Type} [Field L] {m E : ℕ} {G : L[X][X]} (hG : G ∈ box m m)
    (numX denX numY hCombinedBound5 : L[X]) (h0 : numX.natDegree ≤ E) (h1 : denX.natDegree ≤ E)
    (hNumYDeg : numY.natDegree ≤ E) (hDenYDeg : hCombinedBound5.natDegree ≤ E) :
    ∃ baseForm ∈ box (m * E) (m * E), ∀ x y : L, denX.eval x ≠ 0 → hCombinedBound5.eval y ≠ 0 →
      evalEval x y baseForm = denX.eval x ^ m * hCombinedBound5.eval y ^ m *
        evalEval (numX.eval x / denX.eval x) (numY.eval y / hCombinedBound5.eval y) G :=
  ⟨C.laws2.subst m numX denX numY hCombinedBound5 G, C.laws2.subst_mem_box h0 h1 hNumYDeg hDenYDeg G,
    fun x y hx hy => C.laws2.evalEval_subst hG x y hx hy⟩

theorem SupportingConditions {L : Type} [Field L] {m : ℕ} {thetaChar : L[X][X]} (hPolyNe6 : thetaChar ≠ 0) (hBox8 : thetaChar ∈ box m m) :
    (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧
      (∀ f ∈ F, Irreducible f ∧ f ∣ thetaChar ∧ f ∈ box m m) ∧
      (∀ f ∈ F, ∀ g ∈ F, Associated f g → f = g) ∧
      (∀ g : L[X][X], Irreducible g → g ∣ thetaChar → ∃ f ∈ F, Associated g f) ∧
      zeroLocus3 thetaChar ⊆ ⋃ f ∈ F, zeroLocus3 f ∧
      (∀ f ∈ F, ∀ P : Finset (L × L), (↑P : Set (L × L)) ⊆ zeroLocus3 f →
        Set.InjOn Prod.fst (↑P : Set (L × L)) → Set.InjOn Prod.snd (↑P : Set (L × L)) →
        m < P.card → IsAdmissibleCurve m f)) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ x : L, thetaChar.map (evalRingHom x) = 0 → x ∈ S) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ y : L, thetaChar.eval (C y) = 0 → y ∈ S) := by
  classical
  set s := UniqueFactorizationMonoid.factors thetaChar with hs
  have hirr : ∀ f ∈ s, Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hPolyNe6
  obtain ⟨hp0, hFactor⟩ := C.laws2.card_le_bidegree_of_prod_irreducible s hirr
  have hUnitDeg := (C.laws2.degrees_of_unit u)
  have hDegSum : degreeInX s.prod + yDegree s.prod = degreeInX thetaChar + yDegree thetaChar := by
    rw [← hu, TwoEmbeddingInterpolation.C.xDegree_mul hp0 u.ne_zero, TwoEmbeddingInterpolation.C.yDegree_mul hp0 u.ne_zero, hUnitDeg.1, hUnitDeg.2]
    omega
  let F : Finset L[X][X] := s.toFinset.image (fun q => Quot.out (Associates.mk q))
  have hRepr : ∀ f ∈ F, ∃ q ∈ s, f = Quot.out (Associates.mk q) := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨q, Multiset.mem_toFinset.mp hq, rfl⟩
  have hOutMem : ∀ q ∈ s, Quot.out (Associates.mk q) ∈ F := by
    intro q hq
    exact Finset.mem_image.mpr ⟨q, Multiset.mem_toFinset.mpr hq, rfl⟩
  have hFactorProps : ∀ f ∈ F, Irreducible f ∧ f ∣ thetaChar ∧ f ∈ box m m := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := hRepr f hf
    have hAssoc := Associates.mk_quot_out q
    have hI : Irreducible (Quot.out (Associates.mk q)) := hAssoc.irreducible_iff.mpr (hirr q hq)
    have hD : Quot.out (Associates.mk q) ∣ thetaChar :=
      (hAssoc.dvd_iff_dvd_left).mpr (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    have hDegLe72 := C.laws2.degrees_le_of_dvd hPolyNe6 hD
    exact ⟨hI, hD, hDegLe72.1.trans hBox8.1, hDegLe72.2.trans hBox8.2⟩
  refine ⟨⟨F, ?_, hFactorProps, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc F.card ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card s := Multiset.toFinset_card_le _
      _ ≤ 2 * m := by
        have := hBox8.1
        have := hBox8.2
        omega
  · intro f hf g hg hfg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hg
    have h : Associates.mk q = Associates.mk q' := Associates.mk_eq_mk_iff_associated.mpr
      (((Associates.mk_quot_out q).symm.trans hfg).trans (Associates.mk_quot_out q'))
    simp only [h]
  · intro g hg hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hPolyNe6 hg hdvd
    exact ⟨Quot.out (Associates.mk q), hOutMem q hq, hgq.trans (Associates.mk_quot_out q).symm⟩
  · intro z hz
    change evalEval z.1 z.2 thetaChar = 0 at hz
    rw [← hu, evalEval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
      obtain ⟨q, hq, hzEq⟩ := Multiset.mem_map.mp hz
      refine Set.mem_iUnion₂.mpr ⟨Quot.out (Associates.mk q), hOutMem q hq, ?_⟩
      obtain ⟨v, hUnitMul⟩ := (Associates.mk_quot_out q).symm
      change evalEval z.1 z.2 (Quot.out (Associates.mk q)) = 0
      rw [← hUnitMul, evalEval_mul, hzEq, zero_mul]
    · exact absurd hz (C.laws2.evalEval_unit_ne_zero u z.1 z.2)
  · intro f hf P hP h1 h2 hc
    obtain ⟨hI, -, hb⟩ := hFactorProps f hf
    have hP' : ∀ z ∈ P, z ∈ zeroLocus3 f := fun z hz => hP (Finset.mem_coe.mpr hz)
    exact ⟨hI, C.laws2.one_le_xDegree_of_many_points hI.ne_zero hb.2 P hP' h2 hc, hb.1,
      C.laws2.one_le_yDegree_of_many_points hI.ne_zero hb.1 P hP' h1 hc, hb.2⟩
  · obtain ⟨S, hS, hVertical2⟩ := C.laws2.finite_vertical_components thetaChar hPolyNe6
    exact ⟨S, hS.trans hBox8.1, hVertical2⟩
  · obtain ⟨S, hS, hVertical2⟩ := C.laws2.finite_vertical_components (Bivariate.swap thetaChar) (C.laws2.swap_ne_zero hPolyNe6)
    refine ⟨S, hS.trans (by rw [TwoEmbeddingInterpolation.C.xDegree_swap]; exact hBox8.2), fun y hy => hVertical2 y ?_⟩
    ext i
    rw [coeff_map, coe_evalRingHom, ← C.laws2.coeff_eval_C_eq_swap, hy]

end TwoEmbeddingInterpolation
