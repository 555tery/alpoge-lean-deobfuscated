/- Reading edition
Defines submodules as matrix images of constrained tuples and proves closure under joins,
meets, images, and preimages when the family contains the top submodule.
-/

module

public import P.Auxiliary.S.SubmoduleLatticesAndMatrixActions
public import P.Auxiliary.U.UniversalFilteredMatrixSolutions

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
  simp only [presentedSubmodule, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem from_rows_action_eq_zero_iff {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    act2 W (fromRows k k') y = 0 ↔ act2 W k y = 0 ∧ act2 W k' y = 0 := by
  simp only [arithmeticAction_fromRows, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem block_diag_action_eq_zero_iff {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    act2 W (fromBlocks k 0 0 k') y = 0 ↔ act2 W k (fun j => y (.inl j)) = 0 ∧ act2 W k' (fun j => y (.inr j)) = 0 := by
  simp only [arithmeticAction_fromBlocks, arithmeticAction_zero_apply, add_zero, zero_add, funext_iff, Sum.forall,
      Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem mem_presented_sum_iff {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ presentedSubmodule U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      act2 W k (Sum.elim y z) = 0 ∧ act2 W p (Sum.elim y z) = x := by
  rw [mem_presented_submodule_iff]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem presented_zero_eq_bot (a : ν → T) (k : Matrix μ ν R) : presentedSubmodule U a k (0 : Matrix ι ν R) =
    ⊥ := by simp [presentedSubmodule]

theorem map_presented_submodule [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (presentedSubmodule U a k p).map (act2 W t) = presentedSubmodule U a k (t * p) := by
  rw [presentedSubmodule, presentedSubmodule, arithmeticAction_mul, Submodule.map_comp]

theorem presented_inf_comap_bot [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    presentedSubmodule U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (act2 W t) = presentedSubmodule U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, mem_presented_submodule_iff,
      from_rows_action_eq_zero_iff, arithmeticAction_mul_apply]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem sup_presented_submodules (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    presentedSubmodule U a k p ⊔ presentedSubmodule U a' k' p' = presentedSubmodule U (Sum.elim a a')
        (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, mem_presented_sum_iff, block_diag_action_eq_zero_iff, arithmeticAction_fromCols,
      Sum.elim_inl, Sum.elim_inr]
  simp only [mem_presented_submodule_iff]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem inf_presented_submodules (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : presentedSubmodule U a k p ⊓ presentedSubmodule U a' k' p' =
      presentedSubmodule U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, mem_presented_sum_iff, from_rows_action_eq_zero_iff, block_diag_action_eq_zero_iff,
      arithmeticAction_fromCols, Sum.elim_inl,
    Sum.elim_inr, arithmeticAction_neg_apply, arithmeticAction_zero_apply, add_zero, add_neg_eq_zero]
  simp only [mem_presented_submodule_iff]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem comap_presented_submodule [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (presentedSubmodule U a k p).comap (act2 W t) =
      presentedSubmodule U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, mem_presented_sum_iff, from_rows_action_eq_zero_iff, arithmeticAction_fromCols, Sum.elim_inl,
    Sum.elim_inr, arithmeticAction_neg_apply, arithmeticAction_zero_apply, arithmeticAction_one_apply, add_zero,
        zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [mem_presented_submodule_iff]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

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

theorem presentations_form_submodule_system {t₀ : T} (h₀ : U t₀ = ⊤) : IsSubmoduleSystem R W fun ι =>
    Set.range (RankPresentation.val U : RankPresentation R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, presented_zero_eq_bot _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (inf_presented_submodules w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (sup_presented_submodules w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (map_presented_submodule w.a w.k w.p t).symm⟩
  closedUnderReindexing := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (comap_presented_submodule h₀ w.a w.k w.p t).symm⟩

theorem presented_empty_rows_eq_iSup (a : ν → T) (t : Matrix κ ν R) : presentedSubmodule U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := mem_presented_submodule_iff.1 hx
    have : act2 W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [arithmeticAction_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine mem_presented_submodule_iff.2 ⟨Pi.single i u, fun j => ?_, arithmeticAction_zero_apply _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [arithmeticAction_apply, Pi.single_apply]

end AuxiliaryTheory.RankRealization2
