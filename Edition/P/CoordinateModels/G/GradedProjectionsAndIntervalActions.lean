/- Reading edition
Develops finite orthogonal gradings, proves dimension additivity for graded subspaces,
computes dimensions of vector-generated families, and descends stabilizing endomorphisms
to lattice intervals.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
import P.CoordinateModels.T.TensorSpansFromCoordinateSubspaces
import P.CoordinateModels.E.EndomorphismsDescendingToQuotients

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure respectsWeights (M : FiniteRankModel.{0} K) (ι : Type) where
  π : ι →₀ M.toSubmoduleModel.endomorphismAlgebra
  idem : ∀ i, π i * π i = π i
  trace_zero_on_real_span : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace respectsWeights
variable {ι : Type} (G : respectsWeights M ι)
open Classical in
def prob (s : Set ι) : M.toSubmoduleModel.endomorphismAlgebra := G.π.sum fun i f => if i ∈ s then f else 0
def sub2 (s : Set ι) : M.Sub Unit := Sub.mapEnd (G.prob s) ⊤
def weightedCoeffBound (S : M.Sub Unit) : Prop := ∀ i, S.mapEnd (G.π i) ≤ S

open Classical in
private theorem projection_eq_sum (s : Set ι) : G.prob s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem projection_mul_pi (s : Set ι) (i : ι) : G.prob s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [projection_eq_sum, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.trace_zero_on_real_span j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
theorem setProj_singleton (i : ι) : G.prob {i} = G.π i := by
  rw [projection_eq_sum, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
theorem setProj_mul_setProj (s s' : Set ι) : G.prob s * G.prob s' = G.prob (s ∩ s') := by
  rw [G.projection_eq_sum s', projection_eq_sum G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> by_cases h' : i ∈ s' <;> simp [h, h', projection_mul_pi]
theorem setProj_univ : G.prob Set.univ = 1 := by
  simpa [prob] using G.total
theorem setProj_union_of_disjoint {s s' : Set ι} (h : Disjoint s s') : G.prob (s ∪ s') = G.prob s + G.prob s' := by
  rw [projection_eq_sum, projection_eq_sum, projection_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ s' <;> simp [hi, hi']
private theorem setProj_apply_setProj (s s' : Set ι) (w : M.toSubmoduleModel.W) : (G.prob s).1 ((G.prob s').1 w) =
    (G.prob (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.setProj_mul_setProj s s')) w
private theorem mem_iff_projection_eq_self {s : Set ι} {x : Unit → M.toSubmoduleModel.W} : x ∈ (G.sub2 s).1 ↔
    (G.prob s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.setProj_apply_setProj s s _).trans (by rw [Set.inter_self]; rfl)
private theorem map_setProj_le_of_proj_le {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.mapEnd (G.π i) ≤ S) :
    A.mapEnd (G.prob s) ≤ S := by
  classical
  rw [projection_eq_sum]
  refine Finset.sum_induction _ (fun f => A.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g A).trans (sup_le hf hg)) ((Sub.mapEnd_zero A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.mapEnd_zero A).trans_le bot_le
private theorem sub_singleton_eq_map_top (i : ι) : G.sub2 {i} = Sub.mapEnd (G.π i) ⊤ := by rw [sub2, setProj_singleton]
private theorem map_setProj_mul_le_sub (s : Set ι) (f : M.toSubmoduleModel.endomorphismAlgebra) (A : M.Sub Unit) :
    A.mapEnd (G.prob s * f) ≤ G.sub2 s := (Sub.mapEnd_mul _ _ A).trans_le ((Sub.gc_mapEnd_comapEnd _).monotone_l le_top)
theorem sub_mono_on_support {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.sub2 s ≤ G.sub2 s' := by
  refine G.map_setProj_le_of_proj_le fun i hi => ?_
  by_cases h₀ : G.π i = 0
  · rw [h₀, Sub.mapEnd_zero]
    exact bot_le
  · have := G.map_setProj_mul_le_sub s' (G.π i) ⊤
    rwa [projection_mul_pi, ite_eq_left (h i hi h₀)] at this
theorem sub_univ : G.sub2 Set.univ = ⊤ := by rw [sub2, setProj_univ, Sub.mapEnd_one]
theorem sub_empty : G.sub2 ∅ = ⊥ := bot_unique (G.map_setProj_le_of_proj_le fun _ hi => hi.elim)
theorem sub_inter (s s' : Set ι) : G.sub2 (s ∩ s') = G.sub2 s ⊓ G.sub2 s' := by
  refine le_antisymm (le_inf (G.sub_mono_on_support fun _ hi _ => hi.1) (G.sub_mono_on_support fun _ hi _ => hi.2)) fun x hx => ?_
  rw [mem_iff_projection_eq_self, ← setProj_apply_setProj, G.mem_iff_projection_eq_self.1 hx.2, G.mem_iff_projection_eq_self.1 hx.1]
theorem scheme_sub_le_sum_pair {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.sub2 {i} ≤ S) : G.sub2 s ≤ S :=
  G.map_setProj_le_of_proj_le fun i hi => G.sub_singleton_eq_map_top i ▸ h i hi
theorem endoMap_sub_le_sup {s : Set ι} {S : M.Sub Unit} {f : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ i ∈ s,
    (G.sub2 {i}).mapEnd f ≤ S) :
    (G.sub2 s).mapEnd f ≤ S :=
  (Sub.gc_mapEnd_comapEnd f _ _).2 (G.scheme_sub_le_sum_pair fun i hi => (Sub.gc_mapEnd_comapEnd f _ _).1 (h i hi))
theorem map_sub_le_image_of_proj_shift {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : ι → ι} (h : ∀ i,
    f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.sub2 s).mapEnd f ≤ G.sub2 (φ '' s) := by
  refine G.endoMap_sub_le_sup fun i hi => ?_
  rw [sub_singleton_eq_map_top, ← Sub.mapEnd_mul, h i, mul_assoc, ← G.setProj_singleton (φ i)]
  exact (G.map_setProj_mul_le_sub _ _ ⊤).trans (G.sub_mono_on_support fun _ e _ => ⟨i, hi, e.symm⟩)
theorem kernel_graded_of_intertwining {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.weightedCoeffBound (Sub.comapEnd f ⊥) := fun i => by
  rw [← Sub.gc_mapEnd_comapEnd f, ← Sub.mapEnd_mul, h i, Sub.mapEnd_mul]
  exact ((Sub.gc_mapEnd_comapEnd _).monotone_l ((Sub.gc_mapEnd_comapEnd f).l_u_le ⊥)).trans (Sub.gc_mapEnd_comapEnd _).l_bot.le
private theorem weightedCoeffBound.inf_sub_disjoint_union {G : respectsWeights M ι} {S : M.Sub Unit} (h :
    G.weightedCoeffBound S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.sub2 (s ∪ s') = S ⊓ G.sub2 s ⊔ S ⊓ G.sub2 s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.sub_mono_on_support fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.sub_mono_on_support fun _ hi _ => .inr hi)))
  have part : ∀ u, (fun k => (G.prob u).1 (x k)) ∈ (S ⊓ G.sub2 u).1 := fun u =>
    ⟨G.map_setProj_le_of_proj_le (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.mem_iff_projection_eq_self.1 hx.2
  rw [G.setProj_union_of_disjoint hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
private theorem weightedCoeffBound.dim_inf_sub_disjoint_union {G : respectsWeights M ι} {S : M.Sub Unit} (h :
    G.weightedCoeffBound S) {s s' : Set ι}
    (hs : Disjoint s s') : size2 (S ⊓ G.sub2 (s ∪ s')) = size2 (S ⊓ G.sub2 s) + size2 (S ⊓ G.sub2 s') := by
  rw [← dim_sup_add_dim_inf, ← h.inf_sub_disjoint_union hs, ← inf_inf_distrib_left, ← sub_inter, hs.inter_eq, sub_empty, inf_bot_eq,
    dim_bot, add_zero]
theorem weightedCoeffBound.dim_inf_sub_finset_iUnion {G : respectsWeights M ι} {S : M.Sub Unit} (h :
    G.weightedCoeffBound S) {κ : Type} (t : Finset κ) (s : κ → Set ι)
    (hs : (t : Set κ).PairwiseDisjoint s) : size2 (S ⊓ G.sub2 (⋃ k ∈ t, s k)) = ∑ k ∈ t, size2 (S ⊓ G.sub2 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [sub_empty, dim_bot]
  | insert k t hk ih =>
    have hDisjointUnion : Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.dim_inf_sub_disjoint_union hDisjointUnion, Finset.sum_insert hk, ih (hs.subset (by simp))]
end respectsWeights

section FiniteIndices
variable {ι : Type} [Fintype ι]
theorem exists_tensor_span (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSubmoduleModel.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := QuotientDescent.exists_section_pair b
  ⟨_, h.map_pow_eq_tensor_span U⟩
def tensorSpan2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (exists_tensor_span b U).choose
private theorem vectorTimesRow_val (b : Submodule K (ι → K)) (U : M.Sub Unit) : (tensorSpan2 b U).1 = QuotientDescent.tensorSpan b U :=
  (exists_tensor_span b U).choose_spec
theorem vectorTimesRow_le_iff {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    tensorSpan2 b U ≤ S ↔ ∀ v ∈ b, U.mapVector v ≤ S := by
  rw [Sub.le_iff_pointwise, vectorTimesRow_val, Submodule.span_le]
  exact ⟨fun h v hWitness x hx => h ⟨v, hWitness, Sub.mem_vectorImage.1 hx⟩, fun h x ⟨v, hWitness, hx⟩ =>
      h v hWitness (Sub.mem_vectorImage.2 hx)⟩
theorem vectorTimesRow_sup (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : tensorSpan2 (b ⊔ b') U =
    tensorSpan2 b U ⊔ tensorSpan2 b' U := by
  refine le_antisymm (vectorTimesRow_le_iff.2 fun v hWitness x hx => ?_) (sup_le
    (vectorTimesRow_le_iff.2 fun v hWitness => vectorTimesRow_le_iff.1 le_rfl v (Submodule.mem_sup_left hWitness))
    (vectorTimesRow_le_iff.2 fun v hWitness => vectorTimesRow_le_iff.1 le_rfl v (Submodule.mem_sup_right hWitness)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hWitness
  obtain ⟨w, hw, rfl⟩ := Sub.mem_vectorImage.1 hx
  exact Submodule.mem_sup.2 ⟨_, vectorTimesRow_le_iff.1 le_rfl c hc (Sub.mem_vectorImage.2 ⟨w, hw, rfl⟩),
    _, vectorTimesRow_le_iff.1 le_rfl c' hc' (Sub.mem_vectorImage.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem vectorTimesRow_inf (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : tensorSpan2 (b ⊓ b') U = tensorSpan2 b U ⊓ tensorSpan2 b' U :=
  Sub.ext fun x => by
    simp only [Sub.val_inf, Submodule.mem_inf, vectorTimesRow_val, QuotientDescent.mem_tensor_span_iff, forall_and]
    exact and_and_left
theorem dim_tensor_span (b : Submodule K (ι → K)) (U : M.Sub Unit) : size2 (tensorSpan2 b U) = Module.finrank K b * size2 U := by
  obtain ⟨t, s, h⟩ := QuotientDescent.exists_section_pair b
  rw [← h.dim_map_pow_eq U]
  exact congrArg size2 (Subtype.ext ((vectorTimesRow_val b U).trans (h.map_pow_eq_tensor_span U).symm))
end FiniteIndices

section SubmoduleSequence
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem exists_induced_quotient_matrix_map (hBA : B ≤ A) (t : Matrix κ κ M.toSubmoduleModel.endomorphismAlgebra)
    (hA : A.mapEndMatrix t ≤ A) (hB : B.mapEndMatrix t ≤ B) :
    ∃ g : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA
        (rel_ne_top _ _)).toSubmoduleModel.endomorphismAlgebra, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨endMatrixAction t x.1, hA ⟨x.1, x.2, rfl⟩⟩ :=
  QuotientDescent.exists_induced_quotient_matrix_map hBA t hA hB
def intervalStabilizer (b a : M.Sub Unit) : Subalgebra K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | a.mapEnd f ≤ a ∧ b.mapEnd f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.mapEnd_mul f g a).trans_le (((Sub.gc_mapEnd_comapEnd f).monotone_l hg.1).trans hf.1),
    (Sub.mapEnd_mul f g b).trans_le (((Sub.gc_mapEnd_comapEnd f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.mapEnd_add_le f g a).trans (sup_le hf.1 hg.1),
    (Sub.mapEnd_add_le f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem exists_interval_action_hom {b a : M.Sub Unit} (h : b ≤ a) : ∃ ψ : intervalStabilizer b a →ₐ[K]
    (M.interval b a h).toSubmoduleModel.endomorphismAlgebra,
    (∀ f (S : M.Sub Unit), S ≤ a → (intervalMap h Unit S).mapEnd (ψ f) = intervalMap h Unit (S.mapEnd f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.mapEnd f.1 ≤ b := by
  choose g hg using fun f : intervalStabilizer b a => QuotientDescent.exists_descends h f.1 f.2.1 f.2.2
  have scalar : ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).unique2 (QuotientDescent.descends_algebra_map h r) (algebraMap K (intervalStabilizer b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).unique2 ((hg f).mul (hg f') f'.2.1) (f * f').2.1
           map_add' f f' := (hg _).unique2 ((hg f).add (hg f') f.2.1 f'.2.1) (f + f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).interval_map_map_of_descends f.2.1 hS, fun f => (hg f).descends_eq_zero_iff f.2.1⟩
end SubmoduleSequence

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
