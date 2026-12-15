/- Reading edition
Establishes monotonicity under simultaneous polynomial degenerations and bounds changes in
graded valuations and node costs when labels move or a position is added.
-/

module

public import P.Auxiliary.G.GradedLabelCostsAndBinaryCopies

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : GradedValuation P B G)

def extendByUnit {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_prod_of_unit_delta {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (extendByUnit y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => extendByUnit y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => extendByUnit y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (extendByUnit y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : StructuralData B Z W V X) (x : ∀ p, sumFamily X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def extendPolynomialKernel {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, sumFamily X (fun _ : Unit => Λ) p → sumFamily Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem val_le_of_degenerates_with (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : StructuralData B Z W V X} {T : StructuralData B Z W V Y} (h : ∀ z w, DegeneratesWith A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact nonneg2 ..
  have hd : DegeneratesWith (extendPolynomialKernel ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sum_prod_of_unit_delta (fun p => extendPolynomialKernel _ A p (x p)) (x (.inr ())) (by simp [extendPolynomialKernel])
      fun b hb => by simp [extendPolynomialKernel, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := DegeneratesWith.tensorPow_eq_sum_localApply (extendPolynomialKernel ((B → Z) × (B →
      W)) A) e (.inl (Classical.arbitrary V))
  refine le_of_nat_mul_le_add_log D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have hRightLabel := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (ite_eq_of_iff Iff.rfl)
  have key : S.scale2 n = ∑ j, fun z w => localApply (fun v => L j (.inl v)) (T.scale2 n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (extendByUnit x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sum_prod_of_unit_delta (fun p => L j p (extendByUnit (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [hRightLabel]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [hRightLabel]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.scale2 n ≠ 0 := gradedBigTensor_ne_zero (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (val_sum_le_log_card ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : TensorValuation P}

theorem val_tensor_const (hF : ψ.ExtendsTensorValuation F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T :
    StructuralData B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensor2 (T z w) U : StructuralData B Z W V _) y = ψ.val T y + F.val (mkLabeled U y) := by
  have e : ψ.val (StructuralData.trivialGrading B U) y = F.val (mkLabeled U y) := hF U y
  rw [← e, ← ψ.mul y hT (trivialGrading_ne_zero_iff.2 hU)]
  exact val_eq_of_mutual_local_restrictions ψ (LocallyRestricts.reindex_pullback (Equiv.prodPUnit _).symm (fun w =>
      (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (LocallyRestricts.reindex_pullback (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def singleNodeLabels (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem singleNodeLabels_nonempty (m : ℕ) [NeZero m] (b b' : B) : (singleNodeLabels m b b').Nonempty := by
  unfold singleNodeLabels; split_ifs <;> simp

theorem val_shiftedStep_singleNode (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (component2 (fun _ : A => b) (singleNodeLabels m b)) pos = ψ.I b pos * Real.log m := by
  rw [val_labelCopy_eq_sum ψ _ pos (singleNodeLabels_nonempty m b), sum_eq_single b (fun b' _ h => by simp [singleNodeLabels,
      h]) (by simp)]
  congr 1
  · exact nodeCost_comp_surjective ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [singleNodeLabels]

theorem shiftedStep_support_of_ne_zero {node : A → B} {choices : B → Finset M} {z w x} (h : component2 node choices z w x ≠ 0) :
    (∀ b, z b ∈ choices b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem nodeCost_option_log_bound (hG : 0 < G) (hF : ψ.ExtendsTensorValuation F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : StructuralData B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    component2 (fun _ : A => b) (singleNodeLabels m b) z w fun a => x (some a)
  have hT : LocallyRestricts T y (component2 (fun _ : A => b) (singleNodeLabels m b)) pos :=
    LocallyRestricts.reindex_pullback (.refl _) id (IsLocalMap.of_coordinate_maps (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have hTNeZero : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 (labelCopy_ne_zero (fun _ : A => b) (singleNodeLabels_nonempty m b))
    exact graded_ne_zero_iff.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := exists_diagonalColor_degeneration (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := val_le_of_degenerates_with ψ hG (S := fun z w => diagonalColorTensor S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (shiftedStep_support_of_ne_zero hx).2
      exact (this u).trans (this v).symm) y
  rw [val_tensor_const ψ hF hTNeZero (diagonal_ne_zero _), F.val_uniform, Fintype.card_fin, card_map, card_univ,
    F.g_eq_of_range_eq (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : LocallyRestricts (fun z w => tensor2 (component2 (fun _ : Option A => b) (singleNodeLabels m b) z w)
      (diagonalIndicator (A := Fin m) S)) y
      (fun z w => diagonalColorTensor S none (fun _ => id) (T z w)) y := by
    refine LocallyRestricts.reindex_pullback (.refl _) id (IsLocalMap.of_coordinate_maps (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [tensor2, diagonalColorTensor, T, component2, diagonalIndicator, hS, Option.forall, Option.elim,
        id, Equiv.refl_apply, ← ite_and]
    refine (ite_one_zero_and_eq_mul ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have hPsiLow := val_mono2 ψ low
  rw [val_tensor_const ψ hF (labelCopy_ne_zero _ (singleNodeLabels_nonempty m b)) (diagonal_ne_zero _),
      val_shiftedStep_singleNode, F.val_uniform,
    Fintype.card_fin, F.g_eq_of_range_eq (y' := pos) (by ext p; simp [S, y])] at hPsiLow
  have up := val_mono2 ψ hT
  rw [val_shiftedStep_singleNode] at up
  linarith

theorem nodeCost_option_le (hG : 0 < G) (hF : ψ.ExtendsTensorValuation F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have routing_lower_bound : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (le_of_nat_mul_le_add_const (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) routing_lower_bound
  have h := nodeCost_option_log_bound ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.g_nonneg2 fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.ExtendsTensorValuation F id id) [Nonempty M] (T : StructuralData B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.d_nonneg ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := controlledTensor_move_control (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have hUpdateReachesNone : LocallyRestricts T (Function.update y v q) (fun z w => controlledTensor none (H z w)) y' := by
    refine LocallyRestricts.reindex_pullback (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [controlledTensor, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have hSomeReachesT : LocallyRestricts (fun z w => controlledTensor (some v) (H z w) : StructuralData B Z W _ _) y' T y := by
    refine LocallyRestricts.reindex_pullback (.refl _) id (IsLocalMap.of_coordinate_maps (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have hNoneReaches : LocallyRestricts (fun z w => controlledTensor none (H z w) : StructuralData B Z W _ _) y'
      (fun z w => tensor2 (controlledTensor (some v) (H z w)) (diagonalIndicator (A := M) {some v, none})) y' :=
    LocallyRestricts.of_rat_restricts ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => controlledTensor (some v) (H z w) : StructuralData B Z W _ _) ≠ 0 := fun h =>
      (hUpdateReachesNone.trans hNoneReaches).ne_zero_of_ne_zero h0 (by
    funext z w x; simp only [tensor2, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := val_mono2 ψ (hUpdateReachesNone.trans hNoneReaches)
  rw [val_tensor_const ψ hF h1 (diagonal_ne_zero _), F.val_uniform_pair] at this
  exact this.trans (add_le_add_left (val_mono2 ψ hSomeReachesT) _)

theorem val_le_move_all (hF : ψ.ExtendsTensorValuation F id id) [Nonempty M] (T : StructuralData B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hWitness ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ hWitness] at this
      rw [piecewise_insert, sum_insert hWitness]
      linarith
  simpa using key univ

theorem nodeCost_le_add_sum_dist (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have routing_lower_bound : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := val_le_move_all ψ hF (StructuralData.binaryCopy b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [GradedValuation.I, GradedValuation.I, div_le_iff₀ routing_lower_bound, add_mul, div_mul_cancel₀ _ routing_lower_bound.ne']
  exact this

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
