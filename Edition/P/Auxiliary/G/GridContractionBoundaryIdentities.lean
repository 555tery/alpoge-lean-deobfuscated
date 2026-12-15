/- Reading edition
Gives combinatorial identities for grid contractions over axis sections. It covers cell
edge surjectivity, vanishing factors and conditional factors, then evaluates opposite-side
deltas and tensor powers of the line estimate tensor.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts
public import P.Auxiliary.L.LogComplexityFunctionals

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion.MonicPolynomialData
variable {g k : ℕ} {Q : Type}

def axisSection (i : Fin 2) (a n : Fin g) : ImportedHeightTransferSite g := fun t => if t = i then a else n

theorem cellEdge_axisSection (i : Fin 2) (a n : Fin g) (b : Bool) :
    cellEdge (axisSection i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi : i.rev ≠ i := by revert i; decide
  simp [cellEdge, axisSection, hi]

theorem exists_cellEdge_eq (v : GridEdge g) : ∃ s l, cellEdge s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨axisSection i a n, (i, false), by simp [cellEdge_axisSection]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨axisSection i (Fin.last g) n, (i, true), by simp [cellEdge_axisSection]⟩

theorem edge_constant_iff (e : GridEdge g → Q) :
    (∀ s i, e (cellEdge s (i, true)) = e (cellEdge s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (axisSection i a n) i
      simp only [cellEdge_axisSection, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem gridContraction_oppositeSideDelta : gridContraction2 (fun _ : ImportedHeightTransferSite g =>
    oppositeSideDelta Q) = line_estimates g Q := by
  funext x
  have hAssignmentWeightEq : ∀ e : GridEdge g → Q,
      (if ∀ p, e (boundaryEdge p) = x p then ∏ s : ImportedHeightTransferSite g, oppositeSideDelta Q (fun l => e (cellEdge s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then line_estimates g Q x else 0 := by
    intro e
    simp only [oppositeSideDelta, Fintype.prod_boole, edge_constant_iff, line_estimates, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [gridContraction2, hAssignmentWeightEq, sum_ite_eq', mem_univ, ite_true]

theorem gridContraction_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : ImportedHeightTransferSite g → ι → (CellSide → Q) → ℚ) :
    gridContraction2 (fun s => ∑ i, B s i) = ∑ i : ImportedHeightTransferSite g → ι, gridContraction2 fun s => B s (i s) := by
  funext x
  simp only [gridContraction2, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem gridContraction_eq_zero_of_factor {B : ImportedHeightTransferSite g → (CellSide → Q) →
    ℚ} {s : ImportedHeightTransferSite g} (h : B s = 0) : gridContraction2 B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem gridContraction_ite (c : ImportedHeightTransferSite g → Prop) [DecidablePred c] (B :
    ImportedHeightTransferSite g → (CellSide → Q) → ℚ) :
    gridContraction2 (fun s => if c s then B s else 0) = if ∀ s, c s then gridContraction2 B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact gridContraction_eq_zero_of_factor (s := s) (by simp [hs])

theorem abs_gridContraction_le (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) (x) : |(gridContraction2 B x :
    ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : GridEdge g → Q) (s : ImportedHeightTransferSite g) (l : CellSide) => e (cellEdge s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := exists_cellEdge_eq v
    exact congrFun (congrFun h s) l
  calc |(gridContraction2 B x : ℝ)| ≤ ∑ e : GridEdge g → Q, ∏ s, |(B s (fun l => e (cellEdge s l)) : ℝ)| := by
        rw [gridContraction2, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : ImportedHeightTransferSite g → CellSide → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : ImportedHeightTransferSite g → CellSide → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem intRestricts_push_boundary (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) :
    IntRestricts (push boundaryEdge (gridContraction2 B)) (bigTensor fun s => push (cellEdge s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, boundaryEdge p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [localApply_sum_kernel fun (v : GridEdge g) (q : Q) (x : Compatibility g → Q) (y : ImportedHeightTransferSite g → CellSide → Q) =>
    if y = fun _ _ => q then (if ∀ p, boundaryEdge p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, gridContraction2, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (localApply_functional (Y := fun _ => ImportedHeightTransferSite g → CellSide → Q)
    (fun (v : GridEdge g) (x : Compatibility g → Q) => if ∀ p, boundaryEdge p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem val_gridContraction_le {P : Type} (F : TensorValuation P) (B : ImportedHeightTransferSite g → (CellSide →
    Q) → ℚ) (Φ : GridEdge g → P) :
    F.val (mkLabeled (gridContraction2 B) (Φ ∘ boundaryEdge)) ≤ ∑ s, F.val (mkLabeled (B s) (Φ ∘ cellEdge s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.upper_companion (intRestricts_push_boundary B).upper_companion Φ).trans_eq ?_
    rw [F.bigTensor _ fun s => push_ne_zero (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [gridContraction_eq_zero_of_factor (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.nonneg2 _

omit [Fintype Q] in
theorem tensorPow_lineEstimates (n : ℕ) (x : Compatibility g → Fin n → Q) :
    scale2 n (line_estimates g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [scale2, line_estimates, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem exists_tensorPow_grid_refinement [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : Compatibility (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : Compatibility a → Fin n → Q,
      scale2 n (line_estimates a Q) x = scale2 j (line_estimates (a * h) (Fin k → Q)) fun e => r e (x (coarsenBoundary e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [tensorPow_lineEstimates, tensorPow_lineEstimates]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [coarsenBoundary]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [coarsenBoundary, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end TensorWordExpansion.MonicPolynomialData

end AuxiliaryTheory
