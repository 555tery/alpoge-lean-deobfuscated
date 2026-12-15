/- Reading edition
Bounds the valuation cost of extending coordinate agreement from nonempty sets to larger
sets by half-perimeter increments times the logarithm of the label cardinality.
-/

module

public import P.Auxiliary.W.WeightedProductSumsAndCopyTensors

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def ConstantOnCoordinates (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop := ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem val_agreement_insert_le (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p →
    M) {S : Finset P} (hS : S.Nonempty)
    (hT : ∀ x, T x ≠ 0 → ConstantOnCoordinates S c x) (q : P) :
    F.val (mkLabeled (fun x => indicator2 (ConstantOnCoordinates (insert q S) c x) * T x) y) ≤
      F.val (mkLabeled T y) + (halfSupportIntegral2 (y '' (insert q S : Finset P)) - halfSupportIntegral2 (y '' S)) *
          Real.log (Fintype.card M) := by
  classical
  rw [← growth_subtype_eq_half_support_integral F, ← growth_subtype_eq_half_support_integral F]
  refine le_trans (F.upper_companion (RatRestricts.sub' (fun v x => (x, c v x)) fun x => ?_) y) (F.val_colorConstraint_le T y S hS c hT q)
  by_cases h0 : T x = 0
  · simp [h0]
  have h : ConstantOnCoordinates (insert q S) c x ↔ ∀ u ∈ S, c u (x u) = c q (x q) := by
    refine ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self ..), fun h u hu v hWitness => ?_⟩
    have key : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw => by
      rcases mem_insert.1 hw with rfl | hw
      exacts [rfl, h w hw]
    rw [key u hu, key v hWitness]
  simp only [boolIndicator_congr h, boolIndicator_eq_ite, ite_mul, one_mul, zero_mul]

theorem val_agreement_union_le (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → ConstantOnCoordinates S c x) (R : Finset P) :
    F.val (mkLabeled (fun x => indicator2 (ConstantOnCoordinates (R ∪ S) c x) * T x) y) ≤
      F.val (mkLabeled T y) + (halfSupportIntegral2 (y '' (R ∪ S : Finset P)) - halfSupportIntegral2 (y '' S)) *
          Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have e : (fun x => indicator2 (ConstantOnCoordinates (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, boolIndicator_of_true (hT x h0), one_mul]
    rw [e, empty_union, sub_self, zero_mul, add_zero]
  | insert q R _ ih =>
    have h := val_agreement_insert_le F y (fun x => indicator2 (ConstantOnCoordinates (R ∪ S) c x) * T x) c (hS.mono subset_union_right)
      (fun x hx => of_boolIndicator_ne_zero (left_ne_zero_of_mul hx)) q
    have e : (fun x => indicator2 (ConstantOnCoordinates (insert q R ∪ S) c x) * T x) =
        fun x => indicator2 (ConstantOnCoordinates (insert q (R ∪ S)) c x) * (indicator2 (ConstantOnCoordinates (R ∪
            S) c x) * T x) := funext fun x => by
      rw [← mul_assoc, ← boolIndicator_and, insert_union]
      congr 1
      exact boolIndicator_congr ⟨fun h => ⟨h, fun u hu v hWitness => h u (mem_insert_of_mem hu) v (mem_insert_of_mem hWitness)⟩, And.left⟩
    rw [e, insert_union]
    linarith

theorem val_agreement_family_le (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M) {S S' : B → Finset P}
    (hS : ∀ b, (S b).Nonempty) (hTripleNormLimit : ∀ b, S b ⊆ S' b) (hT : ∀ x, T x ≠ 0 → ∀ b, ConstantOnCoordinates (S b) (c b) x)
    (β : Finset B) :
    F.val (mkLabeled (fun x => indicator2 (∀ b ∈ β, ConstantOnCoordinates (S' b) (c b) x) * T x) y) ≤
      F.val (mkLabeled T y) + (∑ b ∈ β, (halfSupportIntegral2 (y '' S' b) - halfSupportIntegral2 (y '' S b))) *
          Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | insert b β hb ih =>
    have h := val_agreement_union_le F y (fun x => indicator2 (∀ b ∈ β, ConstantOnCoordinates (S' b) (c b) x) * T x) (c b) (hS b)
      (fun x hx => hT x (right_ne_zero_of_mul hx) b) (S' b)
    rw [union_eq_left.2 (hTripleNormLimit b)] at h
    simp only [forall_mem_insert, boolIndicator_and, mul_assoc, sum_insert hb]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem agreeThrough_of_product_sum_ne_zero [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : ∀ p, X p → M} {S : Finset P} {ζ : H → M}
    (hf : ∀ u ∈ S, ∀ h x, f u h x ≠ 0 → c u x = ζ h) (x : ∀ p, X p) (hx : weightedProductSum w f x ≠ 0) :
        ConstantOnCoordinates S c x := by
  obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  have key : ∀ u ∈ S, c u (x u) = ζ h := fun u hu =>
    hf u hu h _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) u (mem_univ u))
  exact fun u hu v hWitness => (key u hu).trans (key v hWitness).symm

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem agreement_product_sum_eq [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M} {S S' : B → Finset P}
    {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (hTripleNormLimit : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    weightedProductSum w (fun p h x => f p h x * indicator2 (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      indicator2 (∀ b, ConstantOnCoordinates (S' b) (c b) x) * weightedProductSum w f x := by
  simp only [weightedProductSum, mul_sum, prod_mul_distrib, prod_boolIndicator]
  refine sum_congr rfl fun h _ => ?_
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, ConstantOnCoordinates (S' b) (c b) x := by
    refine ⟨fun k b u hu v hWitness => (k u b hu).trans (k v b hWitness).symm, fun k p b hp => ?_⟩
    obtain ⟨u, hu⟩ := hS b
    exact (k b p hp u (hTripleNormLimit b hu)).trans (hf b u hu h _ (prod_ne_zero_iff.1 h0 u (mem_univ u)))
  rw [boolIndicator_congr key]
  ring

theorem val_agreement_product_sum_le [Fintype H] [Fintype B] (F : Flat) (y : P → EuclideanPlane) (w : H → ℚ) {f : ∀ p, H → X p → ℚ}
    (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M) (hS : ∀ b, (S b).Nonempty)
    (hTripleNormLimit : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (mkLabeled (weightedProductSum w fun p h x => f p h x * indicator2 (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (mkLabeled (weightedProductSum w f) y) + (∑ b, (halfSupportIntegral2 (y '' S' b) -
          halfSupportIntegral2 (y '' S b))) * Real.log (Fintype.card M) := by
  have h := val_agreement_family_le F y (weightedProductSum w f) c hS hTripleNormLimit (fun x hx b =>
      agreeThrough_of_product_sum_ne_zero (hf b) x hx) univ
  simp only [mem_univ, forall_true_left] at h
  rwa [funext (agreement_product_sum_eq w hS hTripleNormLimit hf)]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem ne_zero_of_agreement_sum_ne_zero [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (hTripleNormLimit : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (weightedProductSum w fun p h x => f p h x * indicator2 (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) :
        weightedProductSum w f ≠ 0 := fun h =>
  h0 (funext fun x => by rw [agreement_product_sum_eq w hS hTripleNormLimit hf, h]; simp)

end AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
