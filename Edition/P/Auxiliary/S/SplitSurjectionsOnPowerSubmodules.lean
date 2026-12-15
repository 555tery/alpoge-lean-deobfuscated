/- Reading edition
Introduces split data for a matrix with a section and a one-dimensional kernel vector, and
shows such splittings transport power subobjects, comaps and relative measures, preserving
dimension when sizes differ by one.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SplitMatrixActions
universe u

section GroupAction2
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem arithmeticAction_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : act2 W t x k = ∑ i, t k i • x i := rfl

theorem arithmeticAction_mul_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    act2 W (s * t) x = act2 W s (act2 W t x) := by
  funext m
  simp only [arithmeticAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem arithmeticAction_one_apply [Fintype ι] [DecidableEq ι] (x : ι → W) : act2 W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [arithmeticAction_apply, Matrix.one_apply]

theorem arithmeticAction_add_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : act2 W (s + t) x = act2 W s x + act2 W t x := by
  funext k
  simp [arithmeticAction_apply, add_smul, Finset.sum_add_distrib]

theorem arithmeticAction_zero_apply [Fintype ι] (x : ι → W) : act2 W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [arithmeticAction_apply]

end GroupAction2

def colMatrix {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem mul_colMatrix {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * colMatrix v = colMatrix (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem mem_sup2 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem mem_comap2 {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.comap2 t).1 ↔ act2 M.W t x ∈ B.1 := Iff.rfl
theorem mem_step_iff_fixed {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [SubmoduleModel.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem top_pow2 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => mem_step_iff_fixed.2 fun _ => trivial

theorem map_map2 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine sub_ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, arithmeticAction_mul_apply s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (arithmeticAction_mul_apply s t x).symm⟩

theorem map_one2 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine sub_ext fun z => ⟨?_, fun hz => ⟨z, hz, arithmeticAction_one_apply z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [arithmeticAction_one_apply]

theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap2 (1 : Matrix ι ι R) = A :=
  sub_ext fun z => by rw [mem_comap2, arithmeticAction_one_apply]

theorem comap_top2 (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap2 t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem action_mem_pow {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    act2 M.W t x ∈ (U.pow κ).1 := by
  refine mem_step_iff_fixed.2 fun k => ?_
  have : (fun _ : Unit => act2 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [arithmeticAction_apply]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_step_iff_fixed.1 hx i)

theorem mem_pow_unit {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  mem_step_iff_fixed.trans ⟨fun h => h (), fun h _ => h⟩

theorem colMatrix_action_mem_pow {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    act2 M.W (colMatrix v) x ∈ (U.pow ι).1 := action_mem_pow _ (mem_pow_unit.2 hx)

end Sub

structure Split2 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  indexedComponent : s * r = 1
  mapColumn : s * colMatrix c = 0
  proveFueterPolyaFromIntegerStatement : r * s + colMatrix c * d = 1

namespace Split2
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem splitting_map {R' : Type} [CommRing R'] (f : R →+* R') (h : Split2 s r c d) :
    Split2 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  indexedComponent := by rw [← Matrix.map_mul, h.indexedComponent, Matrix.map_one _ f.map_zero f.map_one]
  mapColumn := by
    have : colMatrix (fun i => f (c i)) = (colMatrix c).map f := rfl
    rw [this, ← Matrix.map_mul, h.mapColumn, Matrix.map_zero _ f.map_zero]
  proveFueterPolyaFromIntegerStatement := by
    have : colMatrix (fun i => f (c i)) = (colMatrix c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.proveFueterPolyaFromIntegerStatement,
      Matrix.map_one _ f.map_zero f.map_one]

theorem action_section_cancel (h : Split2 s r c d) (y : κ → M.W) : act2 M.W s (act2 M.W r y) = y := by
  rw [← arithmeticAction_mul_apply, h.indexedComponent, arithmeticAction_one_apply]

theorem action_kernel_vector_zero (h : Split2 s r c d) (z : Unit → M.W) : act2 M.W s (act2 M.W (colMatrix c) z) = 0 := by
  rw [← arithmeticAction_mul_apply, h.mapColumn, arithmeticAction_zero_apply]

theorem reconstruct_of_action_zero (h : Split2 s r c d) {x : ι → M.W} (hx : act2 M.W s x = 0) :
    act2 M.W (colMatrix c) (act2 M.W d x) = x := by
  have := arithmeticAction_add_apply (r * s) (colMatrix c * d) x
  rw [h.proveFueterPolyaFromIntegerStatement, arithmeticAction_one_apply, arithmeticAction_mul_apply,
      arithmeticAction_mul_apply, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem map_comap_eq2 (h : Split2 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.comap2 s).map s = Y := by
  refine sub_ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨act2 M.W r y, ⟨action_mem_pow r (hY hy), ?_⟩, h.action_section_cancel y⟩
    exact mem_comap2.2 ((h.action_section_cancel y).symm ▸ hy)

theorem pow_inf_comap_sup_vector (h : Split2 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.mapVector u).comap2 s = (U.pow ι ⊓ B.comap2 s) ⊔ U.mapVector (r.mulVec u) := by
  have hs : ∀ z, act2 M.W s (act2 M.W (colMatrix (r.mulVec u)) z) = act2 M.W (colMatrix u) z := fun z => by
    rw [← mul_colMatrix, arithmeticAction_mul_apply, h.action_section_cancel]
  refine sub_ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := mem_sup2.1 (mem_comap2.1 hx')
    refine mem_sup2.2 ⟨x - act2 M.W (colMatrix (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (colMatrix_action_mem_pow _ hz)
    · change act2 M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_sup2.1 hx
    refine ⟨Submodule.add_mem _ hy (colMatrix_action_mem_pow _ hz), ?_⟩
    change act2 M.W s _ ∈ (B ⊔ U.mapVector u).1
    rw [map_add]
    exact mem_sup2.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem comap_map_eq2 (h : Split2 s r c d) {Z : M.Sub ι} (hDataZ : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).comap2 s = Z ⊔ U.mapVector c := by
  refine sub_ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, hMapEq⟩
    have hKernelEq : act2 M.W s (x - z) = 0 := by rw [map_sub, hMapEq, sub_self]
    have hd : act2 M.W d (x - z) ∈ U.1 := mem_pow_unit.1 (action_mem_pow d (Submodule.sub_mem _ hx (hDataZ hz)))
    exact mem_sup2.2 ⟨z, hz, x - z, ⟨_, hd, h.reconstruct_of_action_zero hKernelEq⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := mem_sup2.1 hx
    refine ⟨Submodule.add_mem _ (hDataZ hz) (colMatrix_action_mem_pow _ hw), z, hz, ?_⟩
    have := h.action_kernel_vector_zero (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end Split2

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem rel_sup_right (M : MeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [map_one2, comap_one] at this

theorem Split2.rel_pow_inf_comap (h : Split2 s r c d) (M : MeasuredSystem.{u} R) (U : M.toSubmoduleModel.Sub Unit)
    {Y : M.toSubmoduleModel.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (U.pow ι ⊓ Y.comap2 s) (U.pow ι ⊓ B.comap2 s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.comap2 s) B
  rw [h.map_comap_eq2 U hY, rel_sup_right] at h1
  rw [h1, ← M.rel_refl, ← M.rel_refl _ (B.comap2 s), ← inf_inf_distrib_left, inf_assoc]

theorem Split2.dim_comap_of_card_succ (h : Split2 s r c d) (M : FiniteRankModel.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : FiniteRankModel.size2 (M := M) (T.comap2 s) = FiniteRankModel.size2 T + M.mass2 := by
  have key : ∀ T : M.Sub κ, FiniteRankModel.size2 (M := M) (T.comap2 s) =
      FiniteRankModel.size2 T + FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.comap2 s (⊥ : M.Sub κ)) := fun T => by
    have hTopEstimate := h.map_comap_eq2 (⊤ : M.Sub Unit) (Y := T) (le_top.trans top_pow2.ge)
    rw [top_pow2, top_inf_eq] at hTopEstimate
    have hKernelEq : T.comap2 s ⊓ SubmoduleModel.Sub.comap2 s ⊥ = SubmoduleModel.Sub.comap2 s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [FiniteRankModel.dim_eq_map_add_ker s (T.comap2 s), hTopEstimate, hKernelEq]
  have htop := key ⊤
  rw [comap_top2, FiniteRankModel.dim_top, FiniteRankModel.dim_top, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end SplitMatrixActions
end AuxiliaryTheory
