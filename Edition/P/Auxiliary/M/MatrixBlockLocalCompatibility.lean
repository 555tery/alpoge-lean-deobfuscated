/- Reading edition
Constructs coordinate embeddings and local kernels for matrix blocks to prove that
componentwise compatibility comparisons extend to the entire block.
-/

module

public import P.Auxiliary.L.LocalCompatibilityTransformations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Compatibility
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def copyIndex (a : ι → Compatibility A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (matrixBlock a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → Compatibility A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem copy_index_same (l) : copyIndex a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem copy_index_ne (h : j ≠ i) (l) : copyIndex a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem eq_copy_index_iff {z : ∀ o, (matrixBlock a).X o} : z = copyIndex a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => copy_index_ne y h l, copy_index_same y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (copy_index_same y l).symm
      · exact (h₁ j l h).trans (copy_index_ne y h l).symm

theorem copy_index_injective : Function.Injective (copyIndex a i) := fun y y' h => funext fun l =>
  Option.some.inj ((copy_index_same y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (copy_index_same y' l)))

theorem upper_stack_copy_index : (matrixBlock a).UpperStack (copyIndex a i y) = (a i).UpperStack y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (matrixBlock a).wt (some p) (copyIndex a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [copy_index_ne y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [copy_index_same y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (matrixBlock a).wt o (copyIndex a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem matrix_block_tensor_expansion (a : ι → Compatibility A) (ω : ι × A) (z) :
    (matrixBlock a).T ω z = ∑ y, ratIndicator (z = copyIndex a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (ite_eq_rat_indicator_mul _).trans ((congrArg _ ((ite_eq_rat_indicator_mul _).trans
    (congrArg _ (sum_congr rfl fun _ _ => ite_eq_rat_indicator_mul _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [eq_copy_index_iff, rat_indicator_and, mul_assoc]
  rfl

theorem matrix_block_tensor_copy_index (a : ι → Compatibility A) (i : ι) (ω : A) (y) : (matrixBlock a).T (i,
    ω) (copyIndex a i y) = (a i).T ω y := by
  simp only [matrix_block_tensor_expansion, copy_index_injective.eq_iff, sum_indicator_eq_mul_rev]

theorem exists_copy_index_of_tensor_ne_zero {a : ι → Compatibility A} {ω : ι × A} {z} (h : (matrixBlock a).T ω z ≠ 0) :
    ∃ y, z = copyIndex a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (matrix_block_tensor_expansion a ω z ▸ h)
  exact ⟨y, rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hy)⟩

theorem matrix_block_tensor_zero_of_tag_ne {a : ι → Compatibility A} {ω : ι × A} {z : ∀ o, (matrixBlock a).X o}
    (h : z none ≠ ω.1) : (matrixBlock a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := exists_copy_index_of_tensor_ne_zero h'; h (hy ▸ rfl)

theorem matrix_block_sum_eq_selected_sum [Fintype A] (a : ι → Compatibility A) (f : ι × A → ℚ) (z : ∀ o, (matrixBlock a).X o) :
    ∑ α, f α * (matrixBlock a).T α z = ∑ ω, f (z none, ω) * (matrixBlock a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [matrix_block_tensor_zero_of_tag_ne hi.symm, mul_zero]

theorem copy_index_indicator_mem (a : ι → Compatibility A) (i : ι) :
    (fun z y => ratIndicator (z = copyIndex a i y)) ∈ localKernelMonoid (matrixBlock a).X (a i).X (matrixBlock a).d (a i).d := by
  refine indicator_mem_of_local_forall (matrixBlock a).d (fun o z y => z o = copyIndex a i y o) (fun o _ _ y y' h h' =>
      ?_) fun _ _ => funext_iff
  have e : copyIndex a i y o = copyIndex a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [copy_index_same, copy_index_same, h' l rfl]
      · rw [copy_index_ne y hj, copy_index_ne y' hj]
  simp only [e, h o rfl]

theorem matrix_block_comap_loc_component (a : ι → Compatibility A) (i : ι) : ((matrixBlock a).comap2 (Prod.mk i)).Loc (a i) :=
  ⟨_, copy_index_indicator_mem a i, fun ω z => matrix_block_tensor_expansion a (i, ω) z, fun _ _ y _ h =>
      (rat_indicator_ne_zero_iff.1 h).symm ▸ (upper_stack_copy_index y).le⟩

theorem component_loc_matrix_block_comap (a : ι → Compatibility A) (i : ι) : (a i).Loc ((matrixBlock a).comap2 (Prod.mk i)) := by
  refine Loc.of_finite_expansion (fun _ => copyIndex a i) (a i).T (fun ω z => matrix_block_tensor_expansion a (i,
      ω) z) (local_kernel_swap (copy_index_indicator_mem a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [copy_index_injective.eq_iff, sum_indicator_eq_mul2]
  · obtain rfl : y' = y := copy_index_injective (rat_indicator_ne_zero_iff.1 h)
    exact (upper_stack_copy_index y').ge

theorem Loc.of_matrix_block_relations {a : ι → Compatibility A} {e : Compatibility (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, ratIndicator (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.UpperStack (n i y) ≤ (a i).UpperStack y)
    {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ l, e.X l) → (∀ o, (matrixBlock a).X o) → Prop)
    (hR : ∀ j, DependsOnLabel e.d (matrixBlock a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (copyIndex a i y)) ↔ x = n i y) :
    e.Loc (matrixBlock a) := by
  refine Loc.of_finite_expansion (fun ω => copyIndex a ω.1) (fun ω => (a ω.1).T ω.2) (matrix_block_tensor_expansion a)
      (indicator_mem_of_local_forall z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (rat_indicator_ne_zero_iff.1 hx)
  exact (hw _ y).trans (upper_stack_copy_index y).ge

theorem matrix_block_comap_loc_reindexed (a : ι → Compatibility A) (g : P → ι) : ((matrixBlock a).comap2
    (Prod.map g id)).Loc (matrixBlock fun p => a (g p)) := by
  refine Loc.of_matrix_block_relations (fun p => copyIndex a (g p)) (fun ω => matrix_block_tensor_expansion a _)
      (fun _ y => (upper_stack_copy_index y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (eq_copy_index_iff y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, hNotMem⟩
    refine hNotMem (copy_index_ne (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := copy_index_same (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((copy_index_same y l).trans (copy_index_same (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (copy_index_ne (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (copy_index_same (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (copy_index_ne y hj l)

open Classical in
private def choosePairValue {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def blockActiveAt (a : ι → Compatibility A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (matrixBlock a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def blockMatchesAt (a : ι → Compatibility A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (matrixBlock a).X o) (y : ∀ l,
    (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def blockEmptyAt (a : ι → Compatibility A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (matrixBlock a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def liftBlockKernel (a a' : ι → Compatibility A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : EuclideanPlane)
    (x : ∀ o, (matrixBlock a).X o) (x' : ∀ o, (matrixBlock a').X o) : ℚ :=
  ratIndicator (blockActiveAt a' i z x') * choosePairValue B (fun p => blockMatchesAt a i z x p.1 ∧ blockMatchesAt a' i z x' p.2) +
    ratIndicator (¬blockActiveAt a' i z x') * ratIndicator (blockEmptyAt a i z x)

section factor
variable {a a' : ι → Compatibility A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : EuclideanPlane}

private theorem block_predicates_congr {x₁ x₂ : ∀ o, (matrixBlock a).X o} (h : ∀ o, (matrixBlock a).d o = z → x₁ o = x₂ o) :
    blockActiveAt a i z x₁ = blockActiveAt a i z x₂ ∧ blockMatchesAt a i z x₁ = blockMatchesAt a i z x₂ ∧
        blockEmptyAt a i z x₁ = blockEmptyAt a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem lift_block_kernel_local : DependsOnLabel (matrixBlock a).d (matrixBlock a').d z (liftBlockKernel a a' i B z) :=
    fun _ _ _ _ h h' => by
  rw [liftBlockKernel, liftBlockKernel, (block_predicates_congr h').1, (block_predicates_congr h').2.1, (block_predicates_congr h).2.1,
    (block_predicates_congr h).2.2]

private theorem lift_block_kernel_other_copy {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    liftBlockKernel a a' i B z x (copyIndex a' j y') = ratIndicator (blockEmptyAt a i z x) := by
  have h : ¬blockActiveAt a' i z (copyIndex a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (copy_index_ne y' hj l)
  rw [liftBlockKernel, rat_indicator_of_false h, rat_indicator_of_true h, zero_mul, zero_add, one_mul]

private theorem lift_block_kernel_same_copy (x) (y' : ∀ l, (a' i).X l) : liftBlockKernel a a' i B z x (copyIndex a' i y') =
    choosePairValue B fun p => blockMatchesAt a i z x p.1 ∧ blockMatchesAt a' i z (copyIndex a' i y') p.2 := by
  have h : blockActiveAt a' i z (copyIndex a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (copy_index_same y' l).symm.trans e⟩
  rw [liftBlockKernel, rat_indicator_of_true h, rat_indicator_of_false (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem lift_block_kernel_copy_copy (hB : DependsOnLabel (a i).d (a' i).d z B) (y) (y') :
    liftBlockKernel a a' i B z (copyIndex a i y) (copyIndex a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, blockMatchesAt a i z (copyIndex a i y) p.1 ∧
      blockMatchesAt a' i z (copyIndex a' i y') p.2 :=
    ⟨(y, y'), fun l _ => copy_index_same y l, fun l _ => copy_index_same y' l⟩
  refine (lift_block_kernel_same_copy _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (copy_index_same y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (copy_index_same y' l))

private theorem exists_some_of_lift_kernel_ne_zero {x} {y'} (h : liftBlockKernel a a' i B z x (copyIndex a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((lift_block_kernel_same_copy x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem matrix_block_directions_included {a a' : ι → Compatibility A} (h : ∀ i, (a i).DirectionsIncluded (a' i)) :
    (matrixBlock a).DirectionsIncluded (matrixBlock a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem matrix_block_loc {a a' : ι → Compatibility A} (ho : ∀ i, (a i).DirectionsIncluded (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (matrixBlock a).Loc (matrixBlock a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset EuclideanPlane := fun i => insert 0 (univ.image (a' i).d)
  have hMemZIff (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB hPreliminary using fun i => exists_label_factorization (hK i) (Z i) ((hMemZIff i 0).2 (Or.inl rfl))
      (fun l => (hMemZIff i _).2 (ho i l))
    fun l => (hMemZIff i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (matrixBlock a).X o) → (∀ o, (matrixBlock a').X o) → ℚ := fun x x' =>
    ratIndicator ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, liftBlockKernel a a' i (B i z) z x x'
  have hL : L ∈ localKernelMonoid (matrixBlock a).X (matrixBlock a').X (matrixBlock a).d (matrixBlock a').d :=
    mul_mem_local_kernel_monoid (DependsOnLabel.mem_hom_iff_intertwines (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (prod_mem_local_kernel_monoid _ fun i _ => prod_mem_local_kernel_monoid _ fun z _ =>
          lift_block_kernel_local.mem_hom_iff_intertwines)
  have hLCopyIndexEqK (i y y') : L (copyIndex a i y) (copyIndex a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (rat_indicator_of_true rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (lift_block_kernel_other_copy hj ((hMemZIff j z).1 hz) _ _).trans (rat_indicator_of_true fun l _ => copy_index_ne y hj l)
    · rw [one_mul, hPreliminary]
      exact prod_congr rfl fun z _ => lift_block_kernel_copy_copy (hB i z) y y'
  have hsupp (i x y') (h : L x (copyIndex a' i y') ≠ 0) : ∃ y, x = copyIndex a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((hMemZIff j _).2 (ho j l))
    choose y hy using fun l => exists_some_of_lift_kernel_ne_zero (hf i l) rfl
    refine ⟨y, (eq_copy_index_iff y).2 ⟨rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact rat_indicator_ne_zero_iff.1 ((lift_block_kernel_other_copy hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.of_finite_expansion (fun ω => copyIndex a' ω.1) (fun ω =>
      (a' ω.1).T ω.2) (matrix_block_tensor_expansion a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = copyIndex a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [hLCopyIndexEqK, ← hT]
      exact matrix_block_tensor_copy_index a ω.1 ω.2 y
    · rw [not_not.1 (mt exists_copy_index_of_tensor_ne_zero hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [upper_stack_copy_index, upper_stack_copy_index]
    exact hw _ _ y y' h (hLCopyIndexEqK _ y y' ▸ h')

theorem matrix_block_mono2 {a a' : ι → Compatibility A} (h : ∀ i, (a i).Reaches (a' i)) : (matrixBlock a).Reaches (matrixBlock a') :=
  Relation.ReflTransGen.lift matrixBlock (fun _ _ h => forward_step_iff_directions_and_loc.2
      ⟨matrix_block_directions_included fun i => (forward_step_iff_directions_and_loc.1 (h i)).1,
    matrix_block_loc (fun i => (forward_step_iff_directions_and_loc.1 (h i)).1) fun i =>
        (forward_step_iff_directions_and_loc.1 (h i)).2⟩) _ _
    (refl_trans_gen_pi_of_finite (r := fun _ => ForwardStep) (fun _ => ForwardStep.refl2) h)

end AuxiliaryTheory.PlanarValuation.Compatibility
