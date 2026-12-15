/- Reading edition
Develops matrix image and preimage identities, constructs submodules from coordinate
blocks, and proves that their dimensions add across the blocks.
-/

module

public import P.Auxiliary.G.GradedSubspaceFamiliesSaturation
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialTruncation
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_iInf_iff {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact mem_finset_inf.trans (by simp)

theorem map_iSup2 {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    SubmoduleModel.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (gc_map_comap2 t)

theorem eq_of_le_of_dim_le2 {A B : M.Sub ι} (h : A ≤ B) (h' : size2 B ≤ size2 A) : A = B :=
  ValuedLattice.eq_of_le_of_val_le (L := M.Sub ι) h h'

theorem map_add_le_sup (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_sup2.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arithmeticAction_add_apply s t x).symm⟩

theorem map_sum_le2 {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (map_add_le_sup _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem dim_map_of_comap_bot {t : Matrix κ ι K} (ht : comap2 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    size2 (M := M) (A.map t) = size2 A := by
  rw [dim_eq_map_add_ker t A, ht, inf_bot_eq, dim_bot, add_zero]

theorem comap_bot_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : comap2 t (⊥ : M.Sub ι) = ⊥ :=
  comap_bot_of_leftInverse (Matrix.nonsing_inv_mul t ht.isUnit)

theorem comap_map_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).comap2 t = A := by
  rw [comap_map_eq2, comap_bot_of_det_ne_zero ht, sup_bot_eq]

theorem comap_eq_map_inv_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.comap2 t = A.map t⁻¹ :=
  (map_eq_comap_of_inverse (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem map_comap_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.comap2 t).map t = A := by
  rw [comap_eq_map_inv_of_det_ne_zero ht, map_map2, Matrix.mul_nonsing_inv t ht.isUnit, SubmoduleModel.Sub.map_one2]

theorem dim_eq_map_add_comap_of_exact {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : comap2 t (⊥ : M.Sub κ) = ⊥) (hIndexJ : comap2 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    size2 B = size2 (M := M) (B.map J) + size2 (M := M) (B.comap2 t) := by
  rw [dim_eq_map_add_ker J B, hIndexJ, inf_comm, ← map_comap_eq2, dim_map_of_comap_bot ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def blockProduct (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).comap2 (selectionMatrix K (f j))

theorem mem_blockProduct {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (blockProduct f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [blockProduct, mem_iInf_iff, mem_comap_reindex]

theorem blockProduct_inf_blockProduct (A B : ∀ j, M.Sub (τ j)) :
    blockProduct f A ⊓ blockProduct f B = blockProduct f fun j => A j ⊓ B j :=
  ext2 fun x => by simp only [mem_inf2, mem_blockProduct, forall_and]

theorem map_le_blockProduct {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ blockProduct f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_blockProduct f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem arithmeticAction_eq_sum_blocks (t : Matrix κ ι K) (x : ι → M.W) :
    act2 M.W t x = ∑ j, act2 M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, arithmeticAction_apply, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem map_blockProduct_le {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (blockProduct f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_eq_sum_blocks hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (mem_blockProduct f).1 hx j, rfl⟩

open Classical in
private theorem dim_blockProduct_insert (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    size2 (blockProduct f fun i => if i ∈ insert j s then A i else ⊥) =
      size2 (A j) + size2 (blockProduct f fun i => if i ∈ s then A i else ⊥) := by
  rw [dim_eq_map_add_ker (selectionMatrix K (f j))]
  congr 2
  · refine le_antisymm (map_le_iff_le_comap2.2 fun x hx => mem_comap_reindex.2 ?_) fun y hy => ?_
    · simpa using (mem_blockProduct f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine mem_map_reindex.2 ⟨x, (mem_blockProduct f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine ext2 fun x => ?_
    simp only [mem_inf2, mem_blockProduct, mem_comap_reindex]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem dim_blockProduct_eq_sum (A : ∀ j, M.Sub (τ j)) : size2 (blockProduct f A) = ∑ j, size2 (A j) := by
  classical
  have h : ∀ s : Finset J, size2 (blockProduct f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, size2 (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (blockProduct f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => mem_bot2.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (mem_bot2.1 ((mem_blockProduct f).1 hx p.1)) p.2
      simp [this, dim_bot]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert dim_blockProduct_insert hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, size2 (M := N) (φ.app Unit A) = size2 A)
include hφ

theorem dim_app_eq (A : M.Sub ι) : size2 (M := N) (φ.app ι A) = size2 A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → size2 (M := N) (φ.app ι A) = size2 A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => mem_bot2.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.app_bot, dim_bot, dim_bot]
    | insert j s _ ih =>
      intro A hA
      rw [dim_eq_map_add_ker (selectionMatrix K fun _ : Unit => j) A, dim_eq_map_add_ker (selectionMatrix K fun _ :
          Unit => j) (φ.app ι A), ← φ.mapComm, hφ,
        ← ih (A ⊓ _), φ.app_inf, φ.comapComm, φ.app_bot]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (mem_bot2.1 (mem_comap_reindex.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem app_iSup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := CompleteValuedLattice.map_iSup_directed (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [val_eq_dim, dim_app_eq φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end PolynomialTruncation
end LocalModels
end AuxiliaryTheory
