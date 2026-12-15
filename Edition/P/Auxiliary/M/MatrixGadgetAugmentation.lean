/- Reading edition
Builds matrix gadgets from a family of compatibility tensors, embeds their states into a
reweighted product construction, computes the resulting exponent, and shows augmentation
by an identity block degenerates suitably.
-/

module

public import P.Auxiliary.B.BlockReplicationExponents
public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def combinedLabels (a : ι → Compatibility A) : LabelSpace where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  weight_blank _ := rfl

@[reducible] def matrixGadget (a : ι → Compatibility A) (v : Matrix ρ ι ℚ) : Condition (combinedLabels a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * WeightedTensor.embedBranch (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).w0

def constantFamily (ρ A : Type) [Fintype A] (c : ℝ) : ρ → Compatibility A := fun _ => (Compatibility.basis2 A).up c

open Classical in
def indicatorPoint (c : ℝ) (k : ρ × A) : ∀ l, (Compatibility.matrixBlock (constantFamily ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem indicatorPoint_injective (c : ℝ) : Function.Injective (indicatorPoint (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, indicatorPoint c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem T_indicatorPoint (c : ℝ) (k : ρ × A) : (Compatibility.matrixBlock (constantFamily ρ A c)).T k (indicatorPoint c k) = 1 := by
  refine (ite_eq_left rfl).trans ((single_eq (X := fun r => (constantFamily ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem eq_indicatorPoint_of_T_ne_zero {c : ℝ} {k : ρ × A} {z} (h : (Compatibility.matrixBlock
    (constantFamily ρ A c)).T k z ≠ 0) : z = indicatorPoint c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := single_ne_zero_cases h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → Compatibility A) (v : Matrix ρ ι ℚ)

def embedState (i : ι) (k : ρ × A) (x : ∀ l, (combinedLabels a).X l) : ∀ l, (matrixPair s (constantFamily ρ A c) a v).X l :=
  Sum.rec (indicatorPoint c k) (Option.rec i x)

theorem matrix_pair_tensor_apply (i k x) : (matrixPair s (constantFamily ρ A c) a v).T (embedState s c a v i k x) =
    (matrixGadget a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (indicatorPoint_injective c (eq_indicatorPoint_of_T_ne_zero h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (T_indicatorPoint c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem exists_embedState_of_T_ne_zero (z) (h : (matrixPair s (constantFamily ρ A c) a v).T z ≠ 0) : ∃ i k x,
    z = embedState s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := eq_indicatorPoint_of_T_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem weight_embedState (i k x) : (matrixPair s (constantFamily ρ A c) a v).UpperStack (embedState s c a v i k x) =
    c + ((a i).w0 + ∑ l, (combinedLabels a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (Compatibility.matrixBlock (constantFamily ρ A c)).wt l (indicatorPoint c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (indicatorPoint c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases indicatorPoint c k (some p) <;> rfl
  have h2 : ∑ l, (Compatibility.matrixBlock a).wt l (Option.rec (motive := (Compatibility.matrixBlock a).X) i x l) =
      (a i).w0 + ∑ l, (combinedLabels a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem ex_eq_exp_mul_ex_matrixGadget (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (matrixPair s (constantFamily ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (matrixGadget a v).ex F s s G := by
  let b := ((matrixGadget a v).toTensor3 s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.Reaches (matrixPair s (constantFamily ρ A c) a v) ∧ (matrixPair s (constantFamily ρ A c) a v).Reaches b := by
    refine degenerates_both_of_injective (fun x => embedState s c a v (x .o) (x .t) fun l =>
        x (.auxiliaryBlockCompatibility l)) ?_ (fun x x' e => ?_)
      (fun x => (matrix_pair_tensor_apply s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (indicatorPoint c) this) l
      exacts [e .o rfl, e (.auxiliaryBlockCompatibility p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, indicatorPoint_injective c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := exists_embedState_of_T_ne_zero s c a v z hz
      exact ⟨CellSide.assemble2 i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := CellSide.exists_assemble_eq x
      refine Eq.trans ?_ (weight_embedState s c a v i k x).symm
      have := (matrixGadget a v).weight_toTensor_assemble s s i () k x
      simp only [WeightedTensor.UpperStack, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.ex_le F hG) (key.1.ex_le F hG)).trans (WeightedTensor.ex_up F _ _)

@[reducible] def augmentedGadget : Condition (combinedLabels a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (matrixGadget a v).T (Condition.leftBlankBlock (combinedLabels a) (ρ × A)).T
  w := Sum.elim (matrixGadget a v).w fun _ => 0

theorem intervalModel_restricts_augmented : (Condition.leftBlankBlock (combinedLabels a) (ρ × A)).RatRestricts (augmentedGadget a v) :=
  .of_maps .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem augmented_sub_inl : (augmentedGadget a v).sub2 .inl = matrixGadget a v := rfl

def appendConstant (ρ : Type) (a : ι → Compatibility A) : ι ⊕ ρ → Compatibility A := Sum.elim a (constantFamily ρ A 0)

open Classical in
def extendState (o : ι ⊕ ρ × A) (x : ∀ l, (combinedLabels a).X l) : ∀ l, (combinedLabels (appendConstant ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem single_eq_single_extend (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    WeightedTensor.embedBranch (X := fun i => (a i).X) i T x =
      WeightedTensor.embedBranch (X := fun j => (appendConstant ρ a j).X) (.inl i) T (extendState a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (single_eq h1 hy).trans (single_eq (X := fun j => (appendConstant ρ a j).X) (i := .inl i) (x := y)
      (z := extendState a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := single_ne_zero_cases h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := single_ne_zero_cases h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem single_inr_extend (k : ρ × A) (ω : A) (x) :
    WeightedTensor.embedBranch (X := fun j => (appendConstant ρ a j).X) (.inr k.1) ((Compatibility.basis2 A).T ω)
        (extendState a (.inr k) x) =
      if k.2 = ω ∧ x = (combinedLabels a).blank then 1 else 0 := by
  by_cases hx : x = (combinedLabels a).blank
  · refine (single_eq (X := fun j => (appendConstant ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (single_ne_zero_cases h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem sum_wt_extendState (o : ι ⊕ ρ × A) (x) :
    ∑ l, (combinedLabels (appendConstant ρ a)).wt l (extendState a o x l) = ∑ l, (combinedLabels a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (extendState a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases extendState a o x ⟨.inr r, l⟩ <;> rfl

theorem augmented_degenerates_fromCols [DecidableEq ρ] (h : ℝ) :
    ((augmentedGadget a v).toTensor3 h s).Reaches ((matrixGadget (appendConstant ρ a) (Matrix.fromCols v 1)).toTensor3 h s) := by
  classical
  refine comparison_of_local_map (fun x => CellSide.assemble2 (Sum.map id Prod.fst (x .o)) () (x .t)
      (extendState a (x .o) fun l => x (.auxiliaryBlockCompatibility l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.auxiliaryBlockCompatibility ⟨i, l⟩) rfl,
      congrArg (fun o => extendState a o (fun l => x₁ (.auxiliaryBlockCompatibility l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := CellSide.exists_assemble_eq x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (single_eq_single_extend a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (single_inr_extend a k' k.2 x).symm)
      change (Condition.leftBlankBlock (combinedLabels a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := CellSide.exists_assemble_eq x
    refine (Condition.weight_toTensor_assemble _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_
        (Condition.weight_toTensor_assemble _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (sum_wt_extendState a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end AuxiliaryTheory.PlanarValuation.BlockCalculus
