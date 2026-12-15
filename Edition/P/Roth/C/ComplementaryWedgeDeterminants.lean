/- Reading edition
Constructs complementary wedges from stacked determinants, identifies their coordinates
with signed complementary minors, and proves linear independence of wedges formed from
basis vectors.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix Function

namespace ComplementaryWedges

variable {K : Type} [Field K] {n k m : ℕ}

def finSumEquiv (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def appendFamily {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((finSumEquiv h).symm i)

theorem append_family_inl {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    appendFamily h f g (finSumEquiv h (Sum.inl a)) = f a := by
  simp [appendFamily]

theorem append_family_inr {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    appendFamily h f g (finSumEquiv h (Sum.inr a)) = g a := by
  simp [appendFamily]

theorem append_family_update_right {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    appendFamily h f (update g j x) = update (appendFamily h f g) (finSumEquiv h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (finSumEquiv h).surjective i
  rcases t with a | a
  · rw [append_family_inl, update_of_ne (by simp), append_family_inl]
  · rw [append_family_inr]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), append_family_inr]

theorem append_family_injective_of_disjoint {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (appendFamily h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (finSumEquiv h).surjective i
  obtain ⟨y, rfl⟩ := (finSumEquiv h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [append_family_inl, append_family_inr] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem append_family_not_injective_of_eq {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (appendFamily h f g) := fun hinj =>
  Sum.inl_ne_inr ((finSumEquiv h).injective (hinj (by rw [append_family_inl, append_family_inr, hab])))

theorem det_comp_eq_zero_of_not_injective (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, hNonzero⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq hNonzero (by funext l; simp [hij])

theorem det_comp_ne_zero_of_injective {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def appendDet (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (appendFamily h w v)).det

theorem append_det_update_right [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    appendDet h w (update v j x) =
      (updateRow (Matrix.of (appendFamily h w v)) (finSumEquiv h (Sum.inr j)) x).det := by
  rw [appendDet, append_family_update_right]
  rfl

def stackedDetAlternating2 (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := appendDet h w v
  map_update_add' v j x y := by
    rw [append_det_update_right, append_det_update_right, append_det_update_right, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [append_det_update_right, append_det_update_right, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j hWitness hij := by
    refine det_zero_of_row_eq (i := finSumEquiv h (Sum.inr i)) (j := finSumEquiv h (Sum.inr j))
      (by simpa using hij) ?_
    show appendFamily h w v _ = appendFamily h w v _
    rw [append_family_inr, append_family_inr, hWitness]

theorem append_det_comp_eq_det_comp_append (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    appendDet h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ appendFamily h α β)).det := by
  unfold appendDet
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (finSumEquiv h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, append_family_inl, append_family_inr]

theorem append_det_eq_zero_of_common_index (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    appendDet h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [append_det_comp_eq_det_comp_append]
  exact det_comp_eq_zero_of_not_injective u (append_family_not_injective_of_eq h a b hab)

theorem append_det_ne_zero_of_disjoint_indices (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : appendDet h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [append_det_comp_eq_det_comp_append]
  exact det_comp_ne_zero_of_injective hu (append_family_injective_of_disjoint h hα hβ hαβ)

theorem constant_family_injective3 {s : ℕ} (I : Fin (n.choose s)) : Injective (fixedCardSubsetEnumeration n s I) := by
  unfold fixedCardSubsetEnumeration
  exact (Finset.orderEmbOfFin _ _).injective

theorem range_constant_family2 {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (fixedCardSubsetEnumeration n s I) = ↑((subsetEquivFin n s).symm I).1 := by
  unfold fixedCardSubsetEnumeration
  exact Finset.range_orderEmbOfFin _ _

theorem eq_of_constant_family_range_inclusion {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, fixedCardSubsetEnumeration n s I c ∈ Set.range (fixedCardSubsetEnumeration n s J)) : I = J := by
  have hsub : ((subsetEquivFin n s).symm I).1 ⊆ ((subsetEquivFin n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (fixedCardSubsetEnumeration n s I) := by
      rw [range_constant_family2]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [range_constant_family2] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((subsetEquivFin n s).symm I).2, ((subsetEquivFin n s).symm J).2])
  exact (subsetEquivFin n s).symm.injective (Subtype.ext heq)

theorem exists_perm_constant_family_of_injective {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = fixedCardSubsetEnumeration n m I (σ c) := by
  classical
  let S : SubsetIndex n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (fixedCardSubsetEnumeration n m (subsetEquivFin n m S)) = Set.range b := by
    rw [range_constant_family2, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, fixedCardSubsetEnumeration n m (subsetEquivFin n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (fixedCardSubsetEnumeration n m (subsetEquivFin n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ hSection5 using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← hSection5 c, ← hSection5 c', hcc])
  exact ⟨subsetEquivFin n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (hSection5 c).symm⟩

theorem wedge_single_eq_single (I : Fin (n.choose m)) :
    wedge2 (fun c => (Pi.single (fixedCardSubsetEnumeration n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases hIndexJ : J = I
  · subst hIndexJ
    have h1 : (Matrix.of fun a b => (Pi.single (fixedCardSubsetEnumeration n m J b) (1 : K) : Fin n → K)
        (fixedCardSubsetEnumeration n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (constant_family_injective3 J).eq_iff, hab, Ne.symm hab]
    simp only [wedge2, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hIndexJ]
    obtain ⟨c, hc⟩ : ∃ c, fixedCardSubsetEnumeration n m I c ∉ Set.range (fixedCardSubsetEnumeration n m J) := by
      by_contra hcon
      push Not at hcon
      exact hIndexJ (eq_of_constant_family_range_inclusion hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def complementaryWedge (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => appendDet h w fun a => Pi.single (fixedCardSubsetEnumeration n m J a) 1

def wedgeCoordinateAlternating (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (fixedCardSubsetEnumeration n m I))

theorem wedge_coordinate_alternating_apply (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    wedgeCoordinateAlternating I v = wedge2 v I := by
  rw [wedge2, ← det_transpose]
  rfl

theorem sum_alternating_map_apply {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem complementary_wedge_dot_wedge_eq_append_det (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    complementaryWedge h w ⬝ᵥ wedge2 v = appendDet h w v := by
  classical
  have key : (∑ I, complementaryWedge h w I • wedgeCoordinateAlternating I) = stackedDetAlternating2 h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := exists_perm_constant_family_of_injective hb
    have hWitness : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (fixedCardSubsetEnumeration n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [hWitness, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [sum_alternating_map_apply]
    simp only [AlternatingMap.smul_apply, wedge_coordinate_alternating_apply, wedge_single_eq_single, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hWitness := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [sum_alternating_map_apply, AlternatingMap.smul_apply, wedge_coordinate_alternating_apply, smul_eq_mul] at hWitness
  exact hWitness

def fixedCardSubsetsComplEquiv (h : k + m = n) : SubsetIndex n m ≃ SubsetIndex n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def complementIndexEquiv (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (subsetEquivFin n m).symm.trans ((fixedCardSubsetsComplEquiv h).trans (subsetEquivFin n k))

theorem range_constant_family_compl_index (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (fixedCardSubsetEnumeration n k (complementIndexEquiv h J)) = (Set.range (fixedCardSubsetEnumeration n m J))ᶜ := by
  rw [range_constant_family2, range_constant_family2]
  simp [complementIndexEquiv, fixedCardSubsetsComplEquiv]

theorem complementary_wedge_eq_sign_mul_wedge (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ complementaryWedge h w J = ε * wedge2 w (complementIndexEquiv h J) := by
  classical
  have hdisj : ∀ a b, fixedCardSubsetEnumeration n k (complementIndexEquiv h J) a ≠ fixedCardSubsetEnumeration n m J b := by
    intro a b hab
    have h1 : fixedCardSubsetEnumeration n k (complementIndexEquiv h J) a ∈ (Set.range (fixedCardSubsetEnumeration n m J))ᶜ := by
      rw [← range_constant_family_compl_index h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (appendFamily h (fixedCardSubsetEnumeration n k (complementIndexEquiv h J)) (fixedCardSubsetEnumeration n m J)) :=
    append_family_injective_of_disjoint h (constant_family_injective3 _) (constant_family_injective3 _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (appendFamily h w fun a => Pi.single (fixedCardSubsetEnumeration n m J a) 1)
  have hSubmatrixEq : (M.submatrix id τ).submatrix (finSumEquiv h) (finSumEquiv h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (fixedCardSubsetEnumeration n k (complementIndexEquiv h J) b))
        (Matrix.of fun a b => w a (fixedCardSubsetEnumeration n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, append_family_inl]
    · simp [M, τ, append_family_inl, append_family_inr]
    · simp [M, τ, append_family_inl, append_family_inr, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, append_family_inr]
      · simp [M, τ, append_family_inr, Pi.single_apply, (constant_family_injective3 J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have hSignMulDet : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = wedge2 w (complementIndexEquiv h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (finSumEquiv h), hSubmatrixEq, det_fromBlocks_zero₂₁,
      det_one, mul_one, wedge2, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← hSignMulDet, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem affine_height_signed_reindex {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    affineHeight2 (fun i => ε i * x (c i)) = affineHeight2 x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, infiniteNorm2 w (fun i => ε i * x (c i)) = infiniteNorm2 w x := by
    intro w
    unfold infiniteNorm2
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finiteNorm2 v (fun i => ε i * x (c i)) = finiteNorm2 v x := by
    intro v
    unfold finiteNorm2
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [affineHeight2, relativeLogHeight2, h1, h2]

end Height

theorem card_filter_fin_ge (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have hFilterMapEq : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, hFilterMapEq, Nat.card_Ico]

theorem linear_independent_wedges_of_subsets (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : SubsetIndex n m => wedge2 fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => complementaryWedge h (fun a => u ((fixedCardSubsetsComplEquiv h S).1.orderEmbOfFin
    (fixedCardSubsetsComplEquiv h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, complementary_wedge_dot_wedge_eq_append_det,
    smul_eq_mul] at hφ
  have hMemComplIff : ∀ x, x ∈ (fixedCardSubsetsComplEquiv h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (append_det_ne_zero_of_disjoint_indices h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (hMemComplIff _).mp
      (Finset.orderEmbOfFin_mem (fixedCardSubsetsComplEquiv h S).1 (fixedCardSubsetsComplEquiv h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have hTMemComplRange : t ∈ Set.range ((fixedCardSubsetsComplEquiv h S).1.orderEmbOfFin (fixedCardSubsetsComplEquiv h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((hMemComplIff t).mpr htS)
    have hTMemRange : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := hTMemComplRange
    obtain ⟨b, hb⟩ := hTMemRange
    rw [append_det_eq_zero_of_common_index h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end ComplementaryWedges

open ComplementaryWedges in
theorem complementary_wedge_normal : ComplementaryWedgeNormal := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : SubsetIndex n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, card_filter_fin_ge n k⟩, rfl⟩
  let P : Finset (SubsetIndex n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ hIndexJ
      rw [hIndexJ, hJ₀, Finset.mem_filter] at hi
      omega
    · intro hNonzero
      by_contra hcon
      push Not at hcon
      refine hNonzero (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have hExistsIndexLtK : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨complementaryWedge h (initialRows u k hk.le),
    fun c => wedge2 fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have hNonzero := append_det_ne_zero_of_disjoint_indices h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply hNonzero
    have hd := complementary_wedge_dot_wedge_eq_append_det h (initialRows u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using complementary_wedge_eq_sign_mul_wedge h (initialRows u k hk.le)
    rw [show complementaryWedge h (initialRows u k hk.le) =
      fun J => ε J * wedge2 (initialRows u k hk.le) (complementIndexEquiv h J) from funext hξ]
    exact affine_height_signed_reindex (complementIndexEquiv h) ε hε _
  ·
    exact (linear_independent_wedges_of_subsets h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (complementary_wedge_dot_wedge_eq_append_det h _ _).trans ?_
    obtain ⟨i, hIMem, hik⟩ := hExistsIndexLtK c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hIMem
    obtain ⟨b, hb⟩ := hi
    exact append_det_eq_zero_of_common_index h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, hExistsIndexLtK c, rfl⟩

end ArithmeticCore.Roth2.Subspace2
