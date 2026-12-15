/- Reading edition
Shows the bidegree box is a submodule linearly isomorphic to a coefficient grid of
dimension (p+1)(q+1), relates bidegrees to variable swapping and products, and bounds
curve fibres by the partial degrees.
-/

import Mathlib
import P.AdditionalResults.B.BidegreeBoxesAndPlaneCurves

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem coeff_swap_coeff (G : L[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem xDegree_le_iff {G : L[X][X]} {p : ℕ} : degreeInX G ≤ p ↔ ∀ j, (G.coeff j).natDegree ≤ p := by
  unfold degreeInX
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j N hN
    have := congrArg (fun f : L[X] => f.coeff j) (h N hN)
    simpa [coeff_swap_coeff] using this
  · intro h N hN
    ext j
    simpa [coeff_swap_coeff] using h j N hN

theorem xDegree_swap (G : L[X][X]) : degreeInX (Bivariate.swap G) = yDegree G := by
  simp [degreeInX, yDegree, Bivariate.swap_swap_apply]

theorem yDegree_swap (G : L[X][X]) : yDegree (Bivariate.swap G) = degreeInX G := by
  rfl

theorem swap_mem_box_iff {p q : ℕ} {G : L[X][X]} : Bivariate.swap G ∈ box q p ↔ G ∈ box p q := by
  simp only [box, Set.mem_ofPred_eq, xDegree_swap, yDegree_swap]
  exact And.comm

theorem evalEval_swap (x y : L) (G : L[X][X]) :
    (Bivariate.swap G).evalEval x y = G.evalEval y x := by
  have h := Bivariate.aevalAeval_swap x y G
  rwa [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h

theorem mem_zeroLocus_swap_iff {G : L[X][X]} {z : L × L} :
    z ∈ zeroLocus3 (Bivariate.swap G) ↔ z.swap ∈ zeroLocus3 G := by
  simp only [zeroLocus3, Set.mem_ofPred_eq, evalEval_swap, Prod.fst_swap, Prod.snd_swap]

theorem swap_dvd_swap_iff {G H : L[X][X]} : Bivariate.swap G ∣ Bivariate.swap H ↔ G ∣ H := by
  exact map_dvd_iff Bivariate.swap

theorem isCurve_swap_iff {m : ℕ} {SampleDomain : L[X][X]} : IsAdmissibleCurve m (Bivariate.swap SampleDomain) ↔ IsAdmissibleCurve m SampleDomain := by
  unfold IsAdmissibleCurve
  rw [xDegree_swap, yDegree_swap, MulEquiv.irreducible_iff (Bivariate.swap (R := L))]
  tauto

theorem IsAdmissibleCurve.ne_zero2 {m : ℕ} {SampleDomain : L[X][X]} (h : IsAdmissibleCurve m SampleDomain) : SampleDomain ≠ 0 := h.1.ne_zero

theorem xDegree_mul_le (G H : L[X][X]) : degreeInX (G * H) ≤ degreeInX G + degreeInX H := by
  unfold degreeInX
  rw [map_mul]
  exact natDegree_mul_le

theorem yDegree_mul_le (G H : L[X][X]) : yDegree (G * H) ≤ yDegree G + yDegree H := by
  exact natDegree_mul_le

theorem xDegree_mul {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : degreeInX (G * H) = degreeInX G + degreeInX H := by
  have hs : ∀ F : L[X][X], F ≠ 0 → Bivariate.swap F ≠ 0 := by
    intro F hF h
    apply hF
    rw [← Bivariate.swap_swap_apply F, h, map_zero]
  unfold degreeInX
  rw [map_mul]
  exact natDegree_mul (hs G hG) (hs H hH)

theorem yDegree_mul {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : yDegree (G * H) = yDegree G + yDegree H := by
  exact natDegree_mul hG hH

theorem mul_mem_box {p q p' q' : ℕ} {G H : L[X][X]} (hG : G ∈ box p q) (hH : H ∈ box p' q') :
    G * H ∈ box (p + p') (q + q') := by
  exact ⟨(xDegree_mul_le G H).trans (add_le_add hG.1 hH.1), (yDegree_mul_le G H).trans (add_le_add hG.2 hH.2)⟩

theorem box_mono {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    (box p q : Set L[X][X]) ⊆ box p' q' := by
  intro G hG
  exact ⟨hG.1.trans hp, hG.2.trans hq⟩

def boxSubmodule (p q : ℕ) : Submodule L L[X][X] where
  carrier := box p q
  add_mem' := by
    intro G H hG hH
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (G + H)).natDegree ≤ p
      rw [map_add]
      exact (natDegree_add_le _ _).trans (max_le hG.1 hH.1)
    · exact (natDegree_add_le _ _).trans (max_le hG.2 hH.2)
  zero_mem' := ⟨by simp [degreeInX], by simp [yDegree]⟩
  smul_mem' := by
    intro c G hG
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (c • G)).natDegree ≤ p
      rw [map_smul]
      exact (natDegree_smul_le _ _).trans hG.1
    · exact (natDegree_smul_le _ _).trans hG.2

theorem mem_boxSubmodule_iff {p q : ℕ} {G : L[X][X]} : G ∈ boxSubmodule p q ↔ G ∈ box p q := Iff.rfl

theorem coe_boxSubmodule (p q : ℕ) :
    ((boxSubmodule p q : Submodule L L[X][X]) : Set L[X][X]) = box p q := rfl

noncomputable def bicoeff (G : L[X][X]) (i j : ℕ) : L := (G.coeff j).coeff i

theorem bicoeff_eq_zero_outside {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) {i j : ℕ}
    (h : p < i ∨ q < j) : bicoeff G i j = 0 := by
  rcases h with h | h
  · exact coeff_eq_zero_of_natDegree_lt ((xDegree_le_iff.mp hG.1 j).trans_lt h)
  · unfold bicoeff
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG.2 h), coeff_zero]

theorem C_mem_box_natDegree {p : ℕ} {f : L[X]} (hf : f.natDegree ≤ p) : (C f : L[X][X]) ∈ box p 0 := by
  refine ⟨?_, by simp [yDegree]⟩
  show (Bivariate.swap (C f)).natDegree ≤ p
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
  exact hf

theorem mapC_mem_box_of_le {q : ℕ} {f : L[X]} (hf : f.natDegree ≤ q) : (f.map C : L[X][X]) ∈ box 0 q := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (f.map C)).natDegree ≤ 0
    simp [Bivariate.swap_map_C]
  · show (f.map C).natDegree ≤ q
    rw [natDegree_map_eq_of_injective C_injective]
    exact hf

theorem natDegree_le_of_mem_degreeLT {f : L[X]} {p : ℕ} (hf : f ∈ degreeLT L (p + 1)) :
    f.natDegree ≤ p :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hf) N (by exact_mod_cast Nat.succ_le_of_lt hN)

theorem ext_bicoeff {G H : L[X][X]} (h : ∀ i j, bicoeff G i j = bicoeff H i j) : G = H := by
  ext j i
  exact h i j

noncomputable def polyOfCoeffs11 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) : L[X][X] :=
  ∑ ij ∈ s, monomial ij.2 (monomial ij.1 (f ij))

theorem bicoeff_monomial (b : ℕ × ℕ) (a : L) (i j : ℕ) :
    bicoeff (monomial b.2 (monomial b.1 a)) i j = if b = (i, j) then a else 0 := by
  obtain ⟨hScaledNOneLe, hANOneLe⟩ := b
  unfold bicoeff
  by_cases h2 : hANOneLe = j <;> by_cases h1 : hScaledNOneLe = i <;> simp [coeff_monomial, h1, h2]

theorem bicoeff_polyOfCoeffs (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (i j : ℕ) :
    bicoeff (polyOfCoeffs11 s f) i j = if (i, j) ∈ s then f (i, j) else 0 := by
  have : bicoeff (polyOfCoeffs11 s f) i j = ∑ b ∈ s, bicoeff (monomial b.2 (monomial b.1 (f b))) i j := by
    unfold bicoeff polyOfCoeffs11
    rw [finsetSum_coeff, finsetSum_coeff]
  rw [this]
  simp only [bicoeff_monomial]
  simp

theorem monomial_mem_box {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (a : L) :
    (monomial j (monomial i a) : L[X][X]) ∈ box p q := by
  refine ⟨xDegree_le_iff.mpr fun k => ?_, (natDegree_monomial_le _).trans hj⟩
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans hi
  · simp

theorem polyOfCoeffs_mem_box {p q : ℕ} (f : ℕ × ℕ → L) :
    polyOfCoeffs11 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ box p q := by
  have : polyOfCoeffs11 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ boxSubmodule (L := L) p q := by
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    exact monomial_mem_box (Nat.lt_succ_iff.mp hb.1) (Nat.lt_succ_iff.mp hb.2) _
  exact this

theorem eq_polyOfCoeffs_of_mem_box {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) :
    G = polyOfCoeffs11 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) (fun ij => bicoeff G ij.1 ij.2) := by
  apply ext_bicoeff
  intro i j
  rw [bicoeff_polyOfCoeffs]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h
    apply bicoeff_eq_zero_outside hG
    omega

noncomputable def boxCoeffMap (p q : ℕ) : boxSubmodule (L := L) p q →ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) where
  toFun G := fun ij => bicoeff (G : L[X][X]) ij.1 ij.2
  map_add' := by
    intro G H
    funext ij
    simp [bicoeff]
  map_smul' := by
    intro c G
    funext ij
    simp [bicoeff]

theorem boxCoeffMap_bijective (p q : ℕ) : Function.Bijective (boxCoeffMap (L := L) p q) := by
  constructor
  · intro G H h
    apply Subtype.ext
    apply ext_bicoeff
    intro i j
    by_cases hij : i ≤ p ∧ j ≤ q
    · have := congrFun h (⟨i, Nat.lt_succ_of_le hij.1⟩, ⟨j, Nat.lt_succ_of_le hij.2⟩)
      exact this
    · have h' : p < i ∨ q < j := by omega
      rw [bicoeff_eq_zero_outside G.2                h', bicoeff_eq_zero_outside H.2 h']
  · intro f
    let F : ℕ × ℕ → L := fun ij =>
      if h : ij.1 < p + 1 ∧ ij.2 < q + 1 then f (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else 0
    refine ⟨⟨polyOfCoeffs11 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F, polyOfCoeffs_mem_box F⟩, ?_⟩
    funext ij
    have := bicoeff_polyOfCoeffs (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F ij.1 ij.2
    simp only [boxCoeffMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [this]
    have h1 : (ij.1 : ℕ) ≤ p := Nat.lt_succ_iff.mp ij.1.2
    have h2 : (ij.2 : ℕ) ≤ q := Nat.lt_succ_iff.mp ij.2.2
    simp [F, h1, h2]

noncomputable def boxCoeffEquiv (p q : ℕ) : boxSubmodule (L := L) p q ≃ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) :=
  LinearEquiv.ofBijective (boxCoeffMap p q) (boxCoeffMap_bijective p q)

instance instFiniteDimensionalBox (p q : ℕ) :
    FiniteDimensional L (boxSubmodule (L := L) p q) :=
  LinearEquiv.finiteDimensional (boxCoeffEquiv p q).symm

end C

theorem finrank_bidegree_space (p q : ℕ) : Module.finrank L (C.boxSubmodule (L := L) p q) = (p + 1) * (q + 1) := by
  rw [LinearEquiv.finrank_eq (C.boxCoeffEquiv p q), Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

namespace C

theorem span_product_basis_eq_box {ι ι' : Type*} (g : ι → L[X]) (g' : ι' → L[X]) {p q : ℕ}
    (hg : Submodule.span L (Set.range g) = Polynomial.degreeLT L (p + 1))
    (hg' : Submodule.span L (Set.range g') = Polynomial.degreeLT L (q + 1)) :
    Submodule.span L (Set.range fun ij : ι × ι' => C (g ij.1) * (g' ij.2).map C) =
      boxSubmodule p q := by
  let B : L[X] →ₗ[L] L[X] →ₗ[L] L[X][X] := LinearMap.mk₂ L (fun u v => C u * v.map C)
    (by intros; simp [add_mul])
    (by intro c u v; rw [← Polynomial.smul_C, smul_mul_assoc])
    (by intros; rw [Polynomial.map_add, mul_add])
    (by
      intro c u v
      rw [← mul_smul_comm]
      congr 1
      ext n : 1
      simp [coeff_map, coeff_smul, Polynomial.smul_C])
  have hS : Submodule.span L (Set.range fun ij : ι × ι' => C (g ij.1) * (g' ij.2).map C) =
      Submodule.map₂ B (Submodule.span L (Set.range g)) (Submodule.span L (Set.range g')) := by
    rw [Submodule.map₂_span_span, Set.image2_range]
    rfl
  rw [hS, hg, hg']
  apply le_antisymm
  · rw [Submodule.map₂_le]
    intro u hu v hv
    have := mul_mem_box (C_mem_box_natDegree (natDegree_le_of_mem_degreeLT hu))
      (mapC_mem_box_of_le (natDegree_le_of_mem_degreeLT hv))
    show C u * v.map C ∈ box p q
    simpa using this
  · intro G hG
    rw [eq_polyOfCoeffs_of_mem_box hG]
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    have h1 : (monomial b.1 (bicoeff G b.1 b.2) : L[X]) ∈ degreeLT L (p + 1) := by
      rw [mem_degreeLT]
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast hb.1)
    have h2 : ((X : L[X]) ^ b.2) ∈ degreeLT L (q + 1) := by
      rw [mem_degreeLT]
      exact (degree_X_pow_le _).trans_lt (by exact_mod_cast hb.2)
    have := Submodule.apply_mem_map₂ B h1 h2
    convert this using 1
    simp [B, Polynomial.map_pow, C_mul_X_pow_eq_monomial]

theorem eval_map_eq_eval_eval (x y : L) (G : L[X][X]) :
    (G.map (evalRingHom x)).eval y = G.evalEval x y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, evalEval_add, hp, hq]
  | monomial n a => simp [Polynomial.evalEval, eval_monomial]

theorem eq_zero_of_vanish_on_grid {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (xs ys : Finset L)
    (hx : p + 1 ≤ xs.card) (hy : q + 1 ≤ ys.card)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, G.evalEval x y = 0) : G = 0 := by
  have hcol : ∀ x ∈ xs, G.map (evalRingHom x) = 0 := by
    intro x hx
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ys
    · intro y hy
      rw [eval_map_eq_eval_eval]
      exact h x hx y hy
    · exact (natDegree_map_le.trans hG.2).trans_lt (by omega)
  ext j i
  have hj : G.coeff j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ xs
    · intro x hx
      have := congrArg (fun P : L[X] => P.coeff j) (hcol x hx)
      simpa [coeff_map] using this
    · exact (xDegree_le_iff.mp hG.1 j).trans_lt (by omega)
  simp [hj]

theorem map_eval_ne_zero {m : ℕ} {SampleDomain : L[X][X]} (hPointProp : IsAdmissibleCurve m SampleDomain) (x : L) :
    SampleDomain.map (evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : C (X - C x) ∣ SampleDomain := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have : (SampleDomain.map (evalRingHom x)).coeff i = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, coe_evalRingHom] at this
    exact dvd_iff_isRoot.mpr this
  obtain ⟨r, hr⟩ := hdvd
  rcases hPointProp.1.isUnit_or_isUnit hr with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.mp hu)
  · have h1 := hPointProp.2.2.2.1
    have : yDegree SampleDomain = 0 := by
      unfold yDegree
      rw [hr, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero x)) hu.ne_zero, natDegree_C,
        natDegree_eq_zero_of_isUnit hu]
    omega

theorem card_fibre_le_yDegree {m : ℕ} {SampleDomain : L[X][X]} (hPointProp : IsAdmissibleCurve m SampleDomain) (x : L) (ys : Finset L)
    (h : ∀ y ∈ ys, (x, y) ∈ zeroLocus3 SampleDomain) : ys.card ≤ yDegree SampleDomain := by
  have hP := map_eval_ne_zero hPointProp x
  have hsub : ys.val ⊆ (SampleDomain.map (evalRingHom x)).roots := by
    intro y hy
    rw [mem_roots hP, IsRoot.def, eval_map_eq_eval_eval]
    exact h y hy
  exact (card_le_degree_of_subset_roots hsub).trans natDegree_map_le

theorem card_horizontal_le_xDegree {m : ℕ} {SampleDomain : L[X][X]} (hPointProp : IsAdmissibleCurve m SampleDomain) (y : L) (xs : Finset L)
    (h : ∀ x ∈ xs, (x, y) ∈ zeroLocus3 SampleDomain) : xs.card ≤ degreeInX SampleDomain := by
  have := card_fibre_le_yDegree (isCurve_swap_iff.mpr hPointProp) y xs (fun x hx => by
    rw [mem_zeroLocus_swap_iff]
    exact h x hx)
  rwa [yDegree_swap] at this

theorem finite_vertical_fiber {m : ℕ} {SampleDomain : L[X][X]} (hPointProp : IsAdmissibleCurve m SampleDomain) (x : L) :
    {y : L | (x, y) ∈ zeroLocus3 SampleDomain}.Finite := by
  classical
  apply ((SampleDomain.map (evalRingHom x)).roots.toFinset.finite_toSet).subset
  intro y hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (map_eval_ne_zero hPointProp x), IsRoot.def, eval_map_eq_eval_eval]
  exact hy

theorem exists_cofactor_mem_box {SampleDomain G : L[X][X]} (hPointProp : SampleDomain ≠ 0) {p q : ℕ} (hG : G ∈ box p q)
    (h : SampleDomain ∣ G) : ∃ R ∈ box (p - degreeInX SampleDomain) (q - yDegree SampleDomain), G = SampleDomain * R := by
  obtain ⟨R, rfl⟩ := h
  by_cases hR : R = 0
  · subst hR
    exact ⟨0, ⟨by simp [degreeInX], by simp [yDegree]⟩, by simp⟩
  · refine ⟨R, ⟨?_, ?_⟩, rfl⟩
    · have := hG.1
      rw [xDegree_mul hPointProp hR] at this
      show degreeInX R ≤ p - degreeInX SampleDomain
      omega
    · have := hG.2
      rw [yDegree_mul hPointProp hR] at this
      show yDegree R ≤ q - yDegree SampleDomain
      omega

end C

end TwoEmbeddingInterpolation
