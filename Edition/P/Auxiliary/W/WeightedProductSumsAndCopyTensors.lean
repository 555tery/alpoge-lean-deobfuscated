/- Reading edition
Develops rational indicator identities and local restrictions for weighted sums of
products, then computes flat valuations of copy tensors from half-perimeters and label
cardinalities.
-/

module

public import P.Auxiliary.P.PlanarHalfPerimeterFacts

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors

open Classical in
def indicator2 (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem boolIndicator_of_true (h : p) : indicator2 p = 1 := ite_eq_left h
theorem boolIndicator_of_false (h : ¬p) : indicator2 p = 0 := ite_eq_right h
@[simp] theorem boolIndicator_true : indicator2 True = 1 := boolIndicator_of_true trivial
@[simp] theorem boolIndicator_false : indicator2 False = 0 := boolIndicator_of_false id
theorem boolIndicator_congr (h : p ↔ q) : indicator2 p = indicator2 q := by rw [propext h]
theorem boolIndicator_eq_ite [Decidable p] : indicator2 p = if p then 1 else 0 := by
  split_ifs with h
  exacts [boolIndicator_of_true h, boolIndicator_of_false h]
theorem of_boolIndicator_ne_zero (h : indicator2 p ≠ 0) : p := by_contra fun hp => h (boolIndicator_of_false hp)

theorem boolIndicator_and : indicator2 (p ∧ q) = indicator2 p * indicator2 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem prod_boolIndicator {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, indicator2 (r i) = indicator2 (∀ i, r i) := by
  by_cases h : ∀ i, r i
  · rw [boolIndicator_of_true h, prod_eq_one fun i _ => boolIndicator_of_true (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [boolIndicator_of_false h, prod_eq_zero (mem_univ i) (boolIndicator_of_false hi)]

theorem sum_boolIndicator_eq_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, indicator2 (i = a) * g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [boolIndicator_of_false hi, zero_mul], boolIndicator_of_true rfl, one_mul]

theorem sum_boolIndicator_eq_mul_rev {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, indicator2 (a = i) * g i = g a := by
  simp only [eq_comm (a := a), sum_boolIndicator_eq_mul]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']

def weightedProductSum (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.sum2 {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, indicator2 (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_boolIndicator_eq_mul (r y' i) fun y => a y' i * f k y).symm

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) : Loc S f' f :=
  Loc.sum2 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]

theorem Loc.reindex4 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]

theorem Loc.readCoordinate {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = indicator2 (k = φ h)) (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.sum2 G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), sum_boolIndicator_eq_mul]

theorem Loc.of_equivalence_indicator {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = indicator2 (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  let rep : Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep : ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have hRepEq : ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y' * indicator2 (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← sum_boolIndicator_eq_mul (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← boolIndicator_and, mul_comm]
  congr 1
  refine boolIndicator_congr ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (hRepEq _ _ r)⟩
  rw [e]
  exact ⟨(hRepEq _ _ (hrep _)).symm, hrep _⟩

end loc

theorem weightedProductSum_ratRestricts [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ} {f : ∀ p, H → X p → ℚ}
    (e : H' ≃ H) (hc : ∀ h, c' h = c (e h)) (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    RatRestricts (weightedProductSum c' f') (weightedProductSum c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [localApply, weightedProductSum, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0 : c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring

omit [DecidableEq P] in
theorem tensor_weightedProductSum (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    tensor2 (weightedProductSum c f) (weightedProductSum c' f') =
      weightedProductSum (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext x
  simp only [tensor2, weightedProductSum, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem bigTensor_unweightedProductSum {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)] {X : ι → P → Type}
    (f : ∀ i p, H i → X i p → ℚ) :
    bigTensor (fun i => weightedProductSum (fun _ => 1) (f i)) =
      weightedProductSum (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [bigTensor, weightedProductSum, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem growth_subtype_eq_half_support_integral (F : Flat) (y : P → EuclideanPlane) (S : Finset P) : F.g (fun v : S =>
    y v) = halfSupportIntegral2 (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : halfSupportIntegral2 ∅ = 0 := le_antisymm (halfPerimeter_singleton 0 ▸ halfPerimeter_mono
      (Set.empty_subset _) Bornology.isBounded_singleton)
      (halfPerimeter_nonneg Bornology.isBounded_empty)
    rw [TensorValuation.g, F.preservesRelation2 _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.g_eq_half_support_integral, halfSupport_eq_halfPerimeter, Set.image_eq_range]
    rfl

def equalityTensor (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  weightedProductSum (fun _ : A => 1) fun p l x => indicator2 (p ∈ S → x = l)

omit [DecidableEq P] in
theorem copy_eq_smul_diagonal {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ equalityTensor A S = c • diagonalIndicator S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [equalityTensor, weightedProductSum, diagonalIndicator]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [equalityTensor, weightedProductSum, one_mul, prod_boolIndicator, one_smul, diagonalIndicator, ← boolIndicator_eq_ite]
  rw [Fintype.sum_eq_single (x u) fun l hl => boolIndicator_of_false fun h => hl (h u hu).symm]
  exact boolIndicator_congr ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩

theorem copy_ne_zero {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : equalityTensor A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := copy_eq_smul_diagonal (A := A) S
  rw [h]
  exact smul_ne_zero hc (diagonal_ne_zero S)

theorem val_copy (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → EuclideanPlane) :
    F.val (mkLabeled (equalityTensor A S) y) = halfSupportIntegral2 (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := copy_eq_smul_diagonal (A := A) S
  rw [h, F.smul hc, F.val_uniform, growth_subtype_eq_half_support_integral]

omit [Fintype P] [DecidableEq P] in
def isComparisonPoint {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop := ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem agreement_equivalence {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (isComparisonPoint (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩

theorem prod_equivalence {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R) (h' : Equivalence R') :
    Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩

section combinedTensor
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)] (S : N → Finset P)

def combinedTensor : (P → ∀ n, L n) → ℚ := weightedProductSum (fun _ : ∀ n, L n => 1) fun p l x => indicator2 (isComparisonPoint S p x l)

omit [DecidableEq P] in
theorem multiCopy_eq_bigTensor : combinedTensor L S = bigTensor (X := fun n (_ : P) => L n) fun n => equalityTensor (L n) (S n) := by
  simp only [equalityTensor, bigTensor_unweightedProductSum, prod_boolIndicator, combinedTensor, isComparisonPoint]

variable [∀ n, Nonempty (L n)]

theorem multiCopy_ne_zero : combinedTensor L S ≠ 0 := multiCopy_eq_bigTensor L S ▸ bigTensor_ne_zero fun n => copy_ne_zero (S n)

theorem val_multiCopy (F : Flat) (y : P → EuclideanPlane) :
    F.val (mkLabeled (combinedTensor L S) y) = ∑ n, halfSupportIntegral2 (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [multiCopy_eq_bigTensor, F.bigTensor _ fun n => copy_ne_zero (S n)]
  simp only [val_copy]

end combinedTensor

end AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
