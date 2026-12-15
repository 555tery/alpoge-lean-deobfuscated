/- Reading edition
Uses polynomial degenerations and tensor powers to bound the valuation cost of requiring a
designated coordinate to record the common color on a nonempty subset.
-/

module

public import P.Auxiliary.L.LogComplexityFunctionals
import P.Auxiliary.T.TensorDegenerationByInterpolation
import P.Auxiliary.P.PolynomialDiagonalCoefficientExtraction

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem DegeneratesWith.tensorPow_eq_sum_localApply (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, DegeneratesWith A e S T → scale2 n S = ∑ j, localApply (B j) (scale2 n T) := by
  refine ⟨TensorDegeneration.indexWeight A, fun n => ⟨fun j v a b => (if v =
      o then (TensorDegeneration.lagrangeBasis j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (TensorDegeneration.branchSpace j), fun j v hWitness a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right hWitness, ha, Polynomial.eval_C, one_mul]
  · simp only [TensorDegeneration.tensor_pow_eq_interpolation_sum h n x, Finset.sum_apply,
      TensorDegeneration.local_apply_scale_one_factor]

theorem TensorValuation.val_le_of_degenerates_with {P : Type} (F : TensorValuation P) {A : ∀ v, X v → Y v →
    Polynomial ℚ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : DegeneratesWith A e S T) (y : V → P) : F.val (mkLabeled S y) ≤ F.val (mkLabeled T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.preservesRelation2 S y fun u => hV.elim u, F.preservesRelation2 T y fun u => hV.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.nonneg2 _
  obtain ⟨D, hD⟩ := DegeneratesWith.tensorPow_eq_sum_localApply A e o
  refine TensorDegeneration.le_of_mul_le_mul_add_log2 D (F.g_nonneg2 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.val_sum_le_log_card (fun j => localApply (B j) (scale2 n T)) y (s := F.val (mkLabeled (scale2 n T) y))
    (fun j _ => F.upper_companion ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ tensorPow_ne_zero hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum

def diagonalColorTensor {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0

theorem exists_diagonalColor_degeneration [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty) (q : V)
    (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        DegeneratesWith A e (diagonalColorTensor S q c T) (tensor2 T (diagonalIndicator (A :=
            Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨TensorDegeneration.extendedLocalWeight (insert q S) (TensorDegeneration.degenerationFactor _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v hWitness a b => ite_eq_right hWitness, fun T hT x i hi => ?_⟩
  rw [TensorDegeneration.sum_extendedWeight_tensor_diagonal (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [diagonalColorTensor, h0]
  · rw [TensorDegeneration.coeff_sum_prod_weights_eq_indicator hq hs c x (hT _ h0) rfl hi]
    simp only [diagonalColorTensor, ite_mul, one_mul, zero_mul]

private def colorConstraintTensor {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem color_val_le_with_overhead {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : colorConstraintTensor S q c T ≠ 0) :
    F.val (mkLabeled (colorConstraintTensor S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (mkLabeled T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := exists_diagonalColor_degeneration (Fintype.card M) S hS q hq fun v a => e (c v a)
  have hMappedSpec := F.val_le_of_degenerates_with (hA T fun x hx u hu v hWitness => congrArg e (hc x hx u hu v hWitness)) y
  have hres : RatRestricts (tensor2 (colorConstraintTensor S q c T) (diagonalIndicator (A :=
      M) S)) (diagonalColorTensor S q (fun v a => e (c v a)) T) := by
    refine RatRestricts.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v hWitness => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem hWitness hq)]
    simp only [tensor2, colorConstraintTensor, diagonalIndicator, diagonalColorTensor, e.apply_eq_iff_eq,
        ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.upper_companion hres y
  have h2 := F.val_prod_le_add T (diagonalIndicator (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y h0 (diagonal_ne_zero S), F.val_uniform] at h1
  rw [F.val_uniform, Fintype.card_fin] at h2
  exact h1.trans (hMappedSpec.trans h2)

omit [∀ v, Fintype (X v)] in
private theorem tensorPow_colorConstraintTensor {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) : scale2 n (colorConstraintTensor S q c T) z =
      colorConstraintTensor S q (fun v a i => c v (a i)) (scale2 n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [colorConstraintTensor, scale2, Fintype.prod_ite_zero, funext_iff, h]

private theorem log_mul_pow_add_one_le {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith

private theorem color_val_le_of_notMem {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : colorConstraintTensor S q c T ≠ 0) :
    F.val (mkLabeled (colorConstraintTensor S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (mkLabeled T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (Fintype.card M) := by
  refine TensorDegeneration.le_of_linear_const_bound (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1))
    fun n => ?_
  have hres : RatRestricts (scale2 n (colorConstraintTensor S q c T)) (colorConstraintTensor S q (fun v a i => c v (a i)) (scale2 n T)) :=
    RatRestricts.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (tensorPow_colorConstraintTensor S q c T n)
  have hColorEq : ∀ x, scale2 n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v hWitness => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hWitness
  have h1 := color_val_le_with_overhead F (scale2 n T) y hS hColorEq hq (hres.ne_zero_of_ne_zero (tensorPow_ne_zero h0 n))
  have h2 := F.upper_companion hres y
  have h3 := mul_le_mul_of_nonneg_left (log_mul_pow_add_one_le (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.g_nonneg2 fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem TensorValuation.val_colorConstraint_le {P : Type} (F : TensorValuation P) {M : Type} [Fintype M]
    [DecidableEq M] (T : (∀ v, X v) → ℚ)
    (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (mkLabeled (fun z : ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (mkLabeled T y) +
        ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  change F.val (mkLabeled (colorConstraintTensor S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.g_mono_of_range_subset fun _ ⟨v, hWitness⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, hWitness⟩
  have hDiffMulLogNonneg := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0 : colorConstraintTensor S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg2 _) hDiffMulLogNonneg
  by_cases hq : q ∈ S
  · refine (F.upper_companion (RatRestricts.sub2 (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right hDiffMulLogNonneg)
    by_cases hz : T (fun v => (z v).1) = 0
    · simp [colorConstraintTensor, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have : Nonempty M := ⟨(z q).2⟩
    have := color_val_le_of_notMem F T y hS hc hq h0
    linarith

end AuxiliaryTheory
