/- Reading edition
Combines endpoint comparisons with convexity in a new vertex label to bound the value of a
double copy along a segment.
-/

module

public import P.Auxiliary.T.TensorLabelExtensionDefinitions

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section TensorValuation2
variable (F : TensorValuation P) (y : V → P) (q p : P)

theorem val_le_copy_label_at_source : F.val (mkLabeled T y) ≤ F.val (mkLabeled (copyLabel T u c) (extendLabels (y u) y)) := by
  have hy : extendLabels (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.val_le_of_factorization (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [copyLabel]) y

theorem val_extend_twice_swap_le : F.val (mkLabeled (eq_zero_of_zsmul_eq_zero T u c) (extendLabelsTwice q p y)) ≤
    F.val (mkLabeled (eq_zero_of_zsmul_eq_zero T u c) (extendLabelsTwice p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : extendLabelsTwice p q y = extendLabelsTwice q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.val_le_of_factorization (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem val_double_copy_at_source_le :
    F.val (mkLabeled (eq_zero_of_zsmul_eq_zero T u c) (extendLabelsTwice (y u) p y)) ≤ F.val (mkLabeled (copyLabel T u c)
        (extendLabels p y)) := by
  have hy : extendLabelsTwice (y u) p y = extendLabels p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.upper_companion (RatRestricts.sub2 (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ hWitness => by simp [hWitness]) (by simp)]
  simp only [push, eq_zero_of_zsmul_eq_zero, copyLabel, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem val_double_copy_same_point_le :
    F.val (mkLabeled (eq_zero_of_zsmul_eq_zero T u c) (extendLabelsTwice p p y)) ≤ F.val (mkLabeled (copyLabel T u c)
        (extendLabels p y)) := by
  have hy : extendLabelsTwice p p y = extendLabels p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.upper_companion (RatRestricts.sub2 (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ hWitness => by simp [hWitness]) (by simp)]
  simp only [push, eq_zero_of_zsmul_eq_zero, copyLabel, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end TensorValuation2

variable (F : Flat)

theorem convexOn_val_extend_labels {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → EuclideanPlane) : ConvexOn ℝ Set.univ fun q => F.val (mkLabeled S (extendLabels q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : extendLabels (a • q + b • q') y = a • extendLabels q y + b • extendLabels q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.convexOn_val S).2 trivial trivial ha hb hab

theorem val_extend_twice_le_of_mem_segment {y : V → EuclideanPlane} {a b : EuclideanPlane} (ha : a ∈ segment ℝ (y u) b) :
    F.val (mkLabeled (eq_zero_of_zsmul_eq_zero T u c) (extendLabelsTwice a b y)) ≤ F.val (mkLabeled (copyLabel T u c)
        (extendLabels b y)) :=
  ((convexOn_val_extend_labels F (eq_zero_of_zsmul_eq_zero T u c) (extendLabels b y)).le_on_segment trivial trivial ha).trans
    (max_le (val_double_copy_at_source_le T u c F.toTensorValuation y b) (val_double_copy_same_point_le T u c F.toTensorValuation y b))

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
