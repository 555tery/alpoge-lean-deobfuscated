/- Reading edition
Defines submodules presented by generator constraints, a kernel matrix and a projection
matrix, and shows they are closed under images, preimages, sums and intersections, so they
form a submodule system.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Auxiliary.U.UniversalLevelSubmoduleSolutions

@[expose] public section

open Matrix
noncomputable section
namespace AuxiliaryTheory.RankRealization2

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def presentedSubmodule (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (act2 W k)).map (act2 W p)

variable {U}

theorem mem_presented_submodule_iff {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ presentedSubmodule U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ act2 W k y = 0 ∧ act2 W p y = x := by
  simp only [presentedSubmodule, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    true_implies, LinearMap.mem_ker, and_assoc]

private theorem sum_elim_eq_zero_iff {α β M : Type*} [Zero M] {f : α → M} {g : β → M} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => hf ▸ hg ▸ Sum.elim_zero_zero⟩

theorem from_rows_action_eq_zero_iff {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    act2 W (fromRows k k') y = 0 ↔ act2 W k y = 0 ∧ act2 W k' y = 0 := by
  rw [arithmeticAction_fromRows]
  exact sum_elim_eq_zero_iff

theorem block_diag_action_eq_zero_iff {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    act2 W (fromBlocks k 0 0 k') y = 0 ↔
      act2 W k (fun j => y (.inl j)) = 0 ∧ act2 W k' (fun j => y (.inr j)) = 0 := by
  rw [arithmeticAction_fromBlocks]
  simp only [arithmeticAction_zero_apply, add_zero, zero_add]
  exact sum_elim_eq_zero_iff

theorem mem_presented_sum_iff {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R}
    {x : ι → W} :
    x ∈ presentedSubmodule U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      act2 W k (Sum.elim y z) = 0 ∧ act2 W p (Sum.elim y z) = x := by
  rw [mem_presented_submodule_iff]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    have e : Sum.elim (fun j => y (.inl j)) (fun j => y (.inr j)) = y := Sum.elim_comp_inl_inr y
    exact ⟨_, _, fun j => hy (.inl j), fun j => hy (.inr j), e ▸ hk, e ▸ hp⟩
  · rintro ⟨y, z, hy, hz, hk, hp⟩
    exact ⟨Sum.elim y z, fun | .inl j => hy j | .inr j => hz j, hk, hp⟩

theorem presented_zero_eq_bot (a : ν → T) (k : Matrix μ ν R) : presentedSubmodule U a k (0 : Matrix ι ν R) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, -, -, rfl⟩ := mem_presented_submodule_iff.1 hx
  exact (Submodule.mem_bot R).2 (arithmeticAction_zero_apply y)

theorem map_presented_submodule [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    (presentedSubmodule U a k p).map (act2 W t) = presentedSubmodule U a k (t * p) := by
  rw [presentedSubmodule, presentedSubmodule, arithmeticAction_mul, Submodule.map_comp]

theorem presented_inf_comap_bot [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    presentedSubmodule U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (act2 W t) = presentedSubmodule U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, mem_presented_submodule_iff,
    from_rows_action_eq_zero_iff, arithmeticAction_mul_apply]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, ht⟩
    exact ⟨y, hy, ⟨hk, ht⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, ht⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, ht⟩

theorem sup_presented_submodules (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) :
    presentedSubmodule U a k p ⊔ presentedSubmodule U a' k' p' =
      presentedSubmodule U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  rw [Submodule.mem_sup, mem_presented_sum_iff]
  simp only [block_diag_action_eq_zero_iff, arithmeticAction_fromCols, Sum.elim_inl, Sum.elim_inr, mem_presented_submodule_iff]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩

theorem inf_presented_submodules (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) : presentedSubmodule U a k p ⊓ presentedSubmodule U a' k' p' =
      presentedSubmodule U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  rw [Submodule.mem_inf, mem_presented_sum_iff, mem_presented_submodule_iff, mem_presented_submodule_iff]
  simp only [from_rows_action_eq_zero_iff, block_diag_action_eq_zero_iff, arithmeticAction_fromCols, arithmeticAction_neg_apply, arithmeticAction_zero_apply, add_zero,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', hz'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, hz'.symm⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, he⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', he.symm⟩

theorem comap_presented_submodule [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T)
    (k : Matrix μ ν R) (p : Matrix κ ν R) (t : Matrix κ ι R) : (presentedSubmodule U a k p).comap (act2 W t) =
      presentedSubmodule U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t)))
        (fromCols 0 1) := by
  ext x
  rw [Submodule.mem_comap, mem_presented_submodule_iff, mem_presented_sum_iff]
  simp only [from_rows_action_eq_zero_iff, arithmeticAction_fromCols, arithmeticAction_neg_apply, arithmeticAction_zero_apply, arithmeticAction_one_apply, add_zero, zero_add,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr, h₀, Submodule.mem_top, implies_true, true_and]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    exact ⟨y, x, hy, ⟨hk, hp⟩, rfl⟩
  · rintro ⟨y, z, hy, ⟨hk, hp⟩, rfl⟩
    exact ⟨y, hy, hk, hp⟩

structure RankPresentation (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [fintypeNu : Fintype ν]
  [fintypeMu : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] RankPresentation.fintypeNu RankPresentation.fintypeMu

variable (U) in
def RankPresentation.val (w : RankPresentation R T ι) : Submodule R (ι → W) := presentedSubmodule U w.a w.k w.p

theorem submodule_system_of_range_of_eq_top {t₀ : T} (h₀ : U t₀ = ⊤) :
    IsSubmoduleSystem R W fun ι => Set.range (RankPresentation.val U : RankPresentation R T ι → _) := by
  classical
  refine ⟨fun ι _ => ⟨RankPresentation.mk (Empty.elim : Empty → T) (0 : Matrix Empty Empty R) 0, presented_zero_eq_bot _ _⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨RankPresentation.mk (Sum.elim w.a v.a) (fromRows (fromBlocks w.k 0 0 v.k) (fromCols w.p (-v.p)))
      (fromCols w.p 0), (inf_presented_submodules _ _ _ _ _ _).symm⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨RankPresentation.mk (Sum.elim w.a v.a) (fromBlocks w.k 0 0 v.k) (fromCols w.p v.p),
      (sup_presented_submodules _ _ _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨RankPresentation.mk w.a w.k (t * w.p), (map_presented_submodule _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨RankPresentation.mk (Sum.elim w.a fun _ : ι => t₀) (fromRows (fromCols w.k 0) (fromCols w.p (-t)))
      (fromCols 0 1), (comap_presented_submodule h₀ _ _ _ _).symm⟩

theorem presented_empty_rows_eq_iSup (a : ν → T) (t : Matrix κ ν R) : presentedSubmodule U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  have hk : LinearMap.ker (act2 W (0 : Matrix Empty ν R)) = ⊤ := by
    rw [arithmeticAction_zero, LinearMap.ker_zero]
  rw [presentedSubmodule, hk, inf_top_eq, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun j => ?_
  simp [arithmeticAction_apply, Pi.single_apply]

end AuxiliaryTheory.RankRealization2
