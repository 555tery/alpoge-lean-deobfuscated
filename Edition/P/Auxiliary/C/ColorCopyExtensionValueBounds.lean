/- Reading edition
Adds fresh vertices that copy the color of a chosen vertex, inserting equality constraints
one at a time, and bounds how the value changes by the integral increment times the
logarithm of the color count.
-/

module

public import P.Auxiliary.S.StackedConfigurationValueAdditivity
public import P.Auxiliary.E.EquivariantCoordinateValueGain
import P.Auxiliary.C.CopyingCommonTensorLabels

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor MultiplicitySlices
open Flat (halfSupportIntegral)

theorem value_increment_le_of_symmetry {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    (ofFlat F.toTensorValuation y).weightedValue T wt + ((halfSupportIntegral fun v : (insert q S : Finset V) =>
        y v) - halfSupportIntegral fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (ofFlat F.toTensorValuation y).weightedValue (copyColorToTag {u} q c T) fun v a => wt v a.1 := by
  have hCoordAux {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v hWitness v' hv'
    rw [mem_singleton.1 hWitness, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine WeightedValuationBounds.weighted_val_le_of_slice_bounds _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : RatRestricts (coordinateSubmodule (fun _ a => a) T n τ) (cut2 T wt n b) := by
    refine rat_restricts_of_masked_comap (fun v a => HasMultiplicity a (τ v)) (fun _ a => a) (fun z hz =>
        ?_) fun z hz => (of_multiplicity_slice_ne_zero hz).1
    rw [multiplicity_slice_apply, ite_eq_left hz, cut2, ite_eq_left fun v => (hz v).sum_weights_eq (wt v)]
  have hResTau := hres.ne_zero_of_ne_zero hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := equivariant_coordinate_value_gain F ρ' (cut2 T wt n b) hResTau (fun g x => by simp [cut2, scale2, ρ', hT, hw]) S
    (fun v hWitness x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (ofFlat F.toTensorValuation y).val_add_weight_le_tensor_pow ((restricts_copy_common_label
      (singleton_nonempty u) (hCoordAux T c) q).ne_zero_of_ne_zero h0)
      (fun v a => wt v a.1)
      ((restricts_copy_common_label (c := c') (singleton_nonempty u) (hCoordAux _ c') q).ne_zero_of_ne_zero hResTau)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [tensor_pow_copy_common_label]
        simp only [copyColorToTag, cut2, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.upper_companion hres y
    have h4 : frequencyWeight wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [ofFlat_val] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' hWitness]
      · rw [Function.update_of_ne h]
    have hTUpdateEq (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v hWitness (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [cut2, scale2, hwt, hTUpdateEq]

variable (F : Flat) (a : WeightedTensor) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → EuclideanPlane)

open Classical in
def partialCopyTensor (D : Finset Q) (z : ∀ v, (a.diagonalColorTensor v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def extendedSupport (S : Finset a.V) (D : Finset Q) : Finset (a.diagonalColorTensor v₀ c q).V := S.disjSum D

theorem upper_stack_attach_copies (z : ∀ v, (a.diagonalColorTensor v₀ c q).X v) :
    (a.diagonalColorTensor v₀ c q).UpperStack z = a.UpperStack fun v => z (.inl v) := by
  have : (a.diagonalColorTensor v₀ c q).UpperStack z = ∑ v : a.V ⊕ Q, (a.diagonalColorTensor v₀ c q).wt v (z v) + a.w0 := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.w0) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem partialCopyTensor_univ : partialCopyTensor a v₀ c q univ = (a.diagonalColorTensor v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem partialCopyTensor_insert (D : Finset Q) (p : Q) (z : ∀ v, (a.diagonalColorTensor v₀ c q).X v) :
    partialCopyTensor a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then partialCopyTensor a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem extendedSupport_insert (S : Finset a.V) (D : Finset Q) (p : Q) :
    extendedSupport a v₀ c q S (insert p D) = insert (.inr p) (extendedSupport a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem integral_extendedSupport_empty (S : Finset a.V) :
    (halfSupportIntegral fun v : extendedSupport a v₀ c q S ∅ => (a.diagonalColorTensor v₀ c q).y v) =
        halfSupportIntegral fun v : S => a.y v := by
  refine halfSupport_congr_range _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, hWitness⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 hWitness⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 hWitness) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem integral_extendedSupport_univ (S : Finset a.V) :
    (halfSupportIntegral fun v : extendedSupport a v₀ c q S univ => (a.diagonalColorTensor v₀ c q).y v) =
        halfSupportIntegral (Sum.elim (fun v : S => a.y v) q) := by
  refine halfSupport_congr_range _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, hWitness⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 hWitness⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem step_to_partialCopy (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.ForwardStep ((a.diagonalColorTensor v₀ c q).withTensor2 (partialCopyTensor a v₀ c q D)) := by
  classical
  refine ForwardStep.of_unique_match ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (upper_stack_attach_copies a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem partialCopyTensor_ne_zero (h0 : a.T ≠ 0) (D : Finset Q) : partialCopyTensor a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  ForwardStep.ne_zero_of_ne_zero (step_to_partialCopy a v₀ c q D fun _ _ => c (x v₀)) h0

theorem step_to_copyExtension : a.ForwardStep (a.diagonalColorTensor v₀ c q) := by
  have := step_to_partialCopy a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [partialCopyTensor_univ] at this

theorem partialCopy_empty_step : ((a.diagonalColorTensor v₀ c q).withTensor2 (partialCopyTensor a v₀ c q ∅)).ForwardStep a :=
  ForwardStep.of_predicate_reindex (a := (a.diagonalColorTensor v₀ c q).withTensor2 (partialCopyTensor a v₀ c
      q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (upper_stack_attach_copies a v₀ c q z).le

def partialCopyValue (D : Finset Q) : ℝ := ((a.diagonalColorTensor v₀ c q).withTensor2 (partialCopyTensor a v₀ c q D)).eval3 F

theorem partialCopyValue_empty (h0 : a.T ≠ 0) : partialCopyValue F a v₀ c q ∅ = a.eval3 F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (ForwardStep.value_le F (partialCopy_empty_step a v₀ c q) (partialCopyTensor_ne_zero a v₀ c q h0 ∅))
    (ForwardStep.value_le F (step_to_partialCopy a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem partialCopyValue_univ : partialCopyValue F a v₀ c q univ = (a.diagonalColorTensor v₀ c q).eval3 F := by
  rw [partialCopyValue, partialCopyTensor_univ]
  rfl

variable (c : ∀ v, a.X v → M)

def copyColoring : ∀ v, (a.diagonalColorTensor v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem partialCopyValue_insert_le (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : partialCopyValue F a v₀ (c v₀) q (insert p D) ≤ partialCopyValue F a v₀ (c v₀) q D +
      ((halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q S (insert p D) => (a.diagonalColorTensor v₀ (c v₀) q).y v) -
        halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q S D => (a.diagonalColorTensor v₀ (c v₀) q).y v) *
            Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ extendedSupport a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have hValueEqAtBase (z) (hz : partialCopyTensor a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ extendedSupport a v₀ (c v₀) q S D, copyColoring a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := weighted_val_copy_color_le F.toTensorValuation (partialCopyTensor_ne_zero a v₀ (c v₀) q h0 D)
      (a.diagonalColorTensor v₀ (c v₀) q).y (a.diagonalColorTensor v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (copyColoring a v₀ q c) (fun z hz u hu v hWitness => (hValueEqAtBase z hz u hu).trans
        (hValueEqAtBase z hz v hWitness).symm) (.inr p)
  have h2 := (ofFlat F.toTensorValuation (a.diagonalColorTensor v₀ (c v₀) q).y).weighted_le_of_pullback
    (T := copyColorToTag (extendedSupport a v₀ (c v₀) q S D) (.inr p) (copyColoring a v₀ q c) (partialCopyTensor a v₀ (c v₀) q D))
    (fun v x => (x, copyColoring a v₀ q c v x)) (fun z => ?_) (partialCopyTensor_ne_zero a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.diagonalColorTensor v₀ (c v₀) q).wt) (wt := fun v x => (a.diagonalColorTensor v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [g_eq_half_support_integral, g_eq_half_support_integral, ← extendedSupport_insert] at h1
    exact (add_le_add_left (h2.trans h1) a.w0).trans_eq (add_right_comm ..)
  · rw [partialCopyTensor_insert]
    by_cases hz : partialCopyTensor a v₀ (c v₀) q D z = 0
    · simp only [copyColorToTag, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (hValueEqAtBase z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem copyExtension_value_le (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.diagonalColorTensor v₀ (c v₀) q).eval3 F ≤ a.eval3 F +
      (halfSupportIntegral (Sum.elim (fun v : S => a.y v) q) - halfSupportIntegral fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : partialCopyValue F a v₀ (c v₀) q D ≤ a.eval3 F +
      ((halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q S D => (a.diagonalColorTensor v₀ (c v₀) q).y v) -
          halfSupportIntegral fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [partialCopyValue_empty F a v₀ _ q h0, integral_extendedSupport_empty, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [partialCopyValue_insert_le F a v₀ q c h0 S hc h₀ D p]
  simpa only [partialCopyValue_univ, integral_extendedSupport_univ] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem partialCopyValue_insert_ge (D : Finset Q) {p : Q} (hp : p ∉ D) : partialCopyValue F a v₀ (c v₀) q D +
    ((halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q univ (insert p D) => (a.diagonalColorTensor v₀ (c v₀) q).y v) -
      halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q univ D => (a.diagonalColorTensor v₀ (c v₀) q).y v) *
          Real.log (Fintype.card M) ≤
    partialCopyValue F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ extendedSupport a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) hWitness
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) hWitness
    · exact ⟨v, fun h => hWitness (inr_mem_disjSum.2 h), rfl⟩
  have hD := partialCopyTensor_ne_zero a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.diagonalColorTensor v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := value_increment_le_of_symmetry F ρ' hD (fun g z => ?_) (wt := (a.diagonalColorTensor v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (extendedSupport a v₀ (c v₀) q univ D) (fun v hWitness z m => ?_) (fun v hWitness m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (copyColoring a v₀ q c) hc (a.diagonalColorTensor v₀ (c v₀) q).y (.inr p)
  · have h2 := (ofFlat F.toTensorValuation (a.diagonalColorTensor v₀ (c v₀) q).y).weighted_le_of_pullback (X :=
      fun v => (a.diagonalColorTensor v₀ (c v₀) q).X v × M)
      (S := copyColorToTag {.inl v₀} (.inr p) (copyColoring a v₀ q c) (partialCopyTensor a v₀ (c v₀) q D))
      (T := partialCopyTensor a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((restricts_copy_common_label (singleton_nonempty _) (fun x _ v hWitness v' hv' => by
        rw [mem_singleton.1 hWitness, mem_singleton.1 hv']) _).ne_zero_of_ne_zero hD)
      (ws := fun v x => (a.diagonalColorTensor v₀ (c v₀) q).wt v x.1) (wt := (a.diagonalColorTensor v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← extendedSupport_insert] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.w0)
    · rw [partialCopyTensor_insert]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v hWitness
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v hWitness
    rfl

theorem copyExtension_value_ge : a.eval3 F + (halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) *
    Real.log (Fintype.card M) ≤
    (a.diagonalColorTensor v₀ (c v₀) q).eval3 F := by
  have e₀ : (halfSupportIntegral fun v : (univ : Finset a.V) => a.y v) = halfSupportIntegral a.y :=
    halfSupport_congr_range _ _ (by ext; simp)
  have e₁ : halfSupportIntegral (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = halfSupportIntegral (Sum.elim a.y q) :=
    halfSupport_congr_range _ _ (by ext; simp)
  have key (D : Finset Q) : a.eval3 F +
      ((halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q univ D => (a.diagonalColorTensor v₀ (c v₀) q).y v) -
          halfSupportIntegral a.y) *
        Real.log (Fintype.card M) ≤ partialCopyValue F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [partialCopyValue_empty F a v₀ _ q h0, integral_extendedSupport_empty, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [partialCopyValue_insert_ge F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [partialCopyValue_univ, integral_extendedSupport_univ, e₁] using key univ
end

end AuxiliaryTheory.PlanarValuation.StackedPowers
