/- Reading edition
Bounds the value of a double label copy twisted by group elements using diagonal
indicators, with a second bound available under label symmetry.
-/

module

public import P.Auxiliary.T.TensorLabelExtensionDefinitions

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]

theorem restricts_attach_label {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    RatRestricts S fun z : W → Y × M => if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := RatRestricts.linear_combination2 (X := fun _ : W => Y) q (fun _ _ => 1) fun (t : M) x => if j x = t then S x else 0
  convert h using 2 with z z
  · simp
  · rfl

theorem diagonal_indicator_erase_apply {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p) (z : W → M) :
    diagonalIndicator (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  have key : (∀ a ∈ univ.erase p, ∀ b ∈ univ.erase p, z a = z b) ↔ ∀ a, a ≠ p → z a = z u := by
    refine ⟨fun h a ha => h a (by simpa) u (by simpa), fun h a ha b hb => ?_⟩
    rw [h a (ne_of_mem_erase ha), h b (ne_of_mem_erase hb)]
  simp only [diagonalIndicator, key]

variable (F : TensorValuation P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem val_double_copy_tensor_diagonal (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => extendLabelsTwice q p y v) = Set.range (extendLabels b y)) :
    F.val (mkLabeled (tensor2 (eq_zero_of_zsmul_eq_zero T u c) (diagonalIndicator (A := J) (univ.erase o))) (extendLabelsTwice q p y)) ≤
      F.val (mkLabeled (eq_zero_of_zsmul_eq_zero T u c) (extendLabelsTwice q p y)) + F.g (extendLabels b y) *
          Real.log (Fintype.card J) := by
  refine (F.val_prod_le_add ..).trans (le_of_eq ?_)
  rw [F.val_uniform, F.g_eq_of_range_eq h]

theorem val_twisted_copy_le_of_outer_label :
    F.val (mkLabeled (frobeniusRootMatrix w T u c) (extendLabelsTwice q p y)) ≤
      F.val (mkLabeled (eq_zero_of_zsmul_eq_zero T u c) (extendLabelsTwice q p y)) + F.g (extendLabels q y) *
          Real.log (Fintype.card J) := by
  refine le_trans (F.upper_companion ((restricts_attach_label _ (fun z => (z (some (some u))).2) none).trans ?_) _)
    (val_double_copy_tensor_diagonal F T u c y q p (some none) ?_)
  · refine RatRestricts.sub' (fun o a => o.elim ((a.1.1.1, (w a.2)⁻¹ • a.1.1.2), a.2) fun _ => a.1) fun z => ?_
    simp only [tensor2, frobeniusRootMatrix, eq_zero_of_zsmul_eq_zero, diagonal_indicator_erase_apply (u :=
        some (some u)) (p := some none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, Option.some.injEq, eq_inv_smul_iff]
    by_cases h : (z (some (some u))).1.2 = (z none).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

theorem val_twisted_copy_le_of_symmetry (hG : HasLabelSymmetry G T u c) :
    F.val (mkLabeled (frobeniusRootMatrix w T u c) (extendLabelsTwice q p y)) ≤
      F.val (mkLabeled (eq_zero_of_zsmul_eq_zero T u c) (extendLabelsTwice q p y)) + F.g (extendLabels p y) *
          Real.log (Fintype.card J) := by
  choose r hT hc using hG
  refine le_trans (F.upper_companion ((restricts_attach_label _ (fun z => (z (some (some u))).2) (some none)).trans ?_) _)
    (val_double_copy_tensor_diagonal F T u c y q p none ?_)
  · refine RatRestricts.sub' (fun o a => o.elim a.1 fun o' => o'.elim ((a.1.1.1, w a.2 • a.1.1.2), a.2)
      fun v => ((r (w a.1.2) v a.1.1.1, a.1.1.2), a.1.2)) fun z => ?_
    simp only [tensor2, frobeniusRootMatrix, eq_zero_of_zsmul_eq_zero, diagonal_indicator_erase_apply (u :=
        some (some u)) (p := none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, hc]
    by_cases h : (z (some (some u))).1.2 = (z (some none)).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, hT, smul_left_cancel_iff, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
