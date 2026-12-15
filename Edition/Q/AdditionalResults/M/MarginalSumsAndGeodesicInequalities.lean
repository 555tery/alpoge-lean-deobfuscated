/- Reading edition
Studies sums over auxiliary coordinates of related functions, shows such marginalization
commutes with products, and derives quadratic distance inequalities along geodesics and
for four points in limiting spectral distances.
-/

module
public import Q.AdditionalResults.W.WeightCountsAndParallelogramLaw
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Real.Cardinality
public import Q.AdditionalResults.T.TensorFunctionalExtensionsByAveraging

@[expose] public section
namespace Place2
open Finset TensorRestrictions Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {K V J X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y] {φ : FiniteTensor K V → ℝ}
instance : Inhabited (V ⊕ J) := ⟨.inl default⟩
def contractRight (f : J → X → K) (T : (V ⊕ J → X) → K) (x : V → X) : K := ∑ t : J → X, (∏ j, f j (t j)) * T (Sum.elim x t)
def ignoreExtra (J : Type) (T : (V → X) → K) (z : V ⊕ J → X) : K := T fun v => z (.inl v)
lemma exists_related_marginal {S : (V ⊕ J → X) → K} {T : (V ⊕ J → Y) → K} (h : RatRestricts S T) (f) : ∃ f',
    RatRestricts (contractRight f S) (contractRight f' T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j s => ∑ t, f j t * A (.inr j) t s, fun v => A (.inl v), fun x => ?_⟩
  simp only [contractRight, hA, Fintype.prod_sum, mul_sum, sum_mul]
  rw [sum_comm, ← (Equiv.sumArrowEquivProdArrow V J Y).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum_type, prod_mul_distrib]
  show _ * ((∏ v, A _ (x v) (y v)) * (∏ j, A _ (t j) (s j)) * T (Sum.elim y s)) = _
  ring
lemma marginal_prod_apply (f : J → X × Y → K) (S : (V ⊕ J → X) → K) (T : (V ⊕ J → Y) → K) (x) : contractRight f (tensor2 S T) x =
    ∑ s : J → X, ∑ t : J → Y, (∏ j, f j (s j, t j)) * (S (Sum.elim (fun v => (x v).1) s) *
      T (Sum.elim (fun v => (x v).2) t)) := by
  rw [contractRight, ← (Equiv.arrowProdEquivProdArrow J (fun _ => X) (fun _ => Y)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [tensor2]; congr 3 <;> ext (_ | _) <;> rfl
lemma marginal_prod_ignoreExtra (f : J → X × Y → K) (S : (V → X) → K) (T : (V ⊕ J → Y) → K) :
    contractRight f (tensor2 (ignoreExtra J S) T) = tensor2 S (contractRight (fun j t => ∑ s, f j (s, t)) T) := funext fun x => by
  rw [marginal_prod_apply, sum_comm]
  simp only [tensor2, contractRight, Fintype.prod_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => mul_left_comm ..

variable {Z : Type} {D : Z → Z → ℝ} (h : Spec K Z D)
include h
lemma geodesic_midpoint_sq_ineq {γ : ℝ → Z} {l : ℝ} (relativeMass : 0 < l)
    (g : ∀ s ∈ Set.Icc (-1:ℝ) 2, ∀ t ∈ Set.Icc (-1:ℝ) 2, D (γ s) (γ t) = |s - t| * l) (z) :
    2 * D (γ 0) z ^ 2 + 2 * l ^ 2 ≤ D (γ 1) z ^ 2 + D (γ (-1)) z ^ 2 := by
  have I := spec_metricClass K
  obtain ⟨N, n, n0, n1⟩ := M.IsGeodesicProfile.flat I (L := fun s => l⁻¹ * D (γ s) z)
    ⟨Z, _, z, γ, I.scale h _ (inv_pos.2 relativeMass), fun s a t b => by simp only [g s a t b]; field_simp, fun _ => rfl⟩
  have nn : ∀ u, 0 ≤ N u := fun u => by simpa using I.o153732 n.1 u 0
  have := (parallelogram_law n (0, -1) (1, 0)).ge.trans (add_le_add
    (pow_le_pow_left₀ (nn _) (by simpa using n1 1 (by norm_num)) 2)
    (pow_le_pow_left₀ (nn _) (by simpa using n1 (-1) (by norm_num)) 2))
  rw [n0, n.2.2] at this; field_simp at this; linarith
lemma four_point_sq_ineq (x y v u) : D x v ^ 2 + D y u ^ 2 ≤ D x y ^ 2 + D v y ^ 2 + D v u ^ 2 + D x u ^ 2 := by
  have I := spec_metricClass K
  obtain ⟨Z, E, i, m, hSpace, hi, m1, hSegmentProperty, -⟩ := I.sat h
  have hm : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, E (m x v r) (m x v r') = |r - r'| * D x v :=
    fun r hr r' hr' => by
      refine le_antisymm (hSegmentProperty x v r hr r' hr') ?_
      have a1 := (m1 x v r hr).1; have a2 := (m1 x v r' hr').1
      rw [hi] at a1 a2
      rw [← abs_of_nonneg (I.o153732 h x v), ← abs_mul, abs_le]
      constructor <;> linarith [I.degree_blockSum_ge hSpace (i x) (m x v r) (m x v r'),
          I.degree_blockSum_ge hSpace (i x) (m x v r') (m x v r),
        I.comm hSpace (m x v r) (m x v r')]
  have k : ∀ z, 2 * E (m x v (1 / 2)) (i z) ^ 2 + D x v ^ 2 / 2 ≤ D x z ^ 2 + D v z ^ 2 := fun z => by
    have a1 : E (m x v 0) (i z) ≤ D x z := by
      linarith [I.degree_blockSum_ge hSpace (m x v 0) (i x) (i z), I.comm hSpace (m x v 0) (i x), (m1 x v 0 (by simp)).1, hi x z]
    have a2 : E (m x v 1) (i z) ≤ D v z := by
      linarith [I.degree_blockSum_ge hSpace (m x v 1) (i v) (i z), (m1 x v 1 (by simp)).2, hi v z]
    have a1 := pow_le_pow_left₀ (I.o153732 hSpace ..) a1 2; have a2 := pow_le_pow_left₀ (I.o153732 hSpace ..) a2 2
    rcases (I.o153732 h x v).eq_or_lt with relativeMass | relativeMass
    · have b := fun r hr => pow_le_pow_left₀ (I.o153732 hSpace ..) ((I.degree_blockSum_ge hSpace (m x v (1 / 2)) (m x v r) (i z)).trans_eq
        (by rw [hm _ (by norm_num) r hr, ← relativeMass, mul_zero, zero_add])) 2
      rw [← relativeMass]; linarith [b 0 (by simp), b 1 (by simp)]
    have b := fun (c σ : ℝ) (e : |σ| = 1 / 4) (H : ∀ s ∈ Set.Icc (-1:ℝ) 2, c + s * σ ∈ Set.Icc (0:ℝ) 1) =>
      geodesic_midpoint_sq_ineq hSpace (γ := fun s => m x v (c + s * σ)) (l := D x v / 4) (by positivity) (fun s a t b => by
        rw [hm _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, e]; ring) (i z)
    have hFirstQuarter := b (1 / 4) (1 / 4) (by norm_num) fun s a => ⟨by linarith [a.1], by linarith [a.2]⟩
    have hMidQuarter := b (1 / 2) (1 / 4) (by norm_num) fun s a => ⟨by linarith [a.1], by linarith [a.2]⟩
    have hReverseQuarter := b (3 / 4) (-(1 / 4)) (by norm_num) fun s a => ⟨by linarith [a.2], by linarith [a.1]⟩
    norm_num at hFirstQuarter hMidQuarter hReverseQuarter ⊢; linarith
  have := pow_le_pow_left₀ (I.o153732 hSpace ..) (I.degree_blockSum_ge hSpace (i y) (m x v (1 / 2)) (i u)) 2
  rw [hi, I.comm hSpace (i y)] at this
  linarith [k y, k u, sq_nonneg (E (m x v (1 / 2)) (i y) - E (m x v (1 / 2)) (i u))]
omit h

variable {L P Q Θ : Type} [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P] [Fintype Q] [Fintype Θ]

end
end Place2
