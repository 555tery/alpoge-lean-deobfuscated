/- Reading edition
Constructs ultralimits of complete valued lattices with eventually bounded masses and
characterizes order through convergence of relative values to zero.
-/

module

public import P.Auxiliary.V.ValuedModularLatticesAndCompleteness
public import P.Auxiliary.U.UltrafilterLimitsAndDiagonalSelection
import P.Auxiliary.U.UltraproductOfValuedLattices

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure CompleteValuedLattice.UltraLimit {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i,
    CompleteValuedLattice (L i)] (N : Type u) [CompleteValuedLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  regularity2 : ∀ a, val (cls a) = exists_ultrafilter_limit 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), mass2 (L i) ≤ C
theorem CompleteValuedLattice.exists_ultraproduct_of_eventually_bdd {I : Type} (𝒰 : Ultrafilter I) (L : I →
    Type u) [∀ i, CompleteValuedLattice (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), mass2 (L i) ≤ C) :
    ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraLimit 𝒰 L N) :=
  letI := UltraproductLattice.Ultraproduct.completeValuedLattice h
  ⟨UltraproductLattice.Ultraproduct 𝒰 L, this, ⟨⟨UltraproductLattice.Ultraproduct.weightLevelSet 𝒰 L,
      UltraproductLattice.Ultraproduct.mk_surjective3, fun _ => rfl, C, h⟩⟩⟩
theorem CompleteValuedLattice.exists_ultraproduct_of_bdd {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i,
    CompleteValuedLattice (L i)] (C : ℝ)
    (h : ∀ i, mass2 (L i) ≤ C) : ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraLimit 𝒰 L N) :=
  CompleteValuedLattice.exists_ultraproduct_of_eventually_bdd 𝒰 L C (.of_forall h)
namespace CompleteValuedLattice.UltraLimit
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraLimit 𝒰 L N)
theorem tendsto_val_of_dist_tendsto_zero (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.regularity2 a ▸ UltraproductLattice.tendsto_val_ultrafilterLimit hC a
theorem tendsto_rel (a b : ∀ i, L i) :
    Tendsto (fun i => ValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 (ValuedLattice.rel (U.cls a) (U.cls b))) := by
  rw [ValuedLattice.rel, ← InfHomClass.map_inf]
  exact (U.tendsto_val_of_dist_tendsto_zero a).sub (U.tendsto_val_of_dist_tendsto_zero (a ⊓ b))
theorem tendsto_dist (a b : ∀ i, L i) :
    Tendsto (fun i => ValuedLattice.dist2 (a i) (b i)) 𝒰 (𝓝 (ValuedLattice.dist2 (U.cls a) (U.cls b))) := by
  simpa only [ValuedLattice.valDist_eq_rel_add_rel] using (U.tendsto_rel a b).add (U.tendsto_rel b a)
theorem class_le_iff_tendsto_rel_zero {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => ValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => ValuedLattice.rel_eq_zero_of_le h ▸ U.tendsto_rel a b,
    fun h => ValuedLattice.le_of_rel_nonpos (tendsto_nhds_unique (U.tendsto_rel a b) h).le⟩
theorem class_eq_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  ValuedLattice.eq_of_valDist_eq_zero (tendsto_nhds_unique (U.tendsto_dist a b) (UltraproductLattice.ControlledApprox.of_eventually_eq h))
theorem class_top : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem class_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem tendsto_mass : Tendsto (fun i => mass2 (L i)) 𝒰 (𝓝 (mass2 N)) := by
  have h := U.tendsto_val_of_dist_tendsto_zero ⊤
  rwa [U.class_top] at h
theorem exists_hom_of_kernel_preserving {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u}
    [CompleteValuedLattice N'] (U' : CompleteValuedLattice.UltraLimit 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.class_le_iff_tendsto_rel_zero.2 (squeeze_zero' (.of_forall fun _ => ValuedLattice.rel_nonneg ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.class_le_iff_tendsto_rel_zero.1 hab).const_mul C))
    exact (sub_le_sub_left (ValuedLattice.val_mono (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendsto_val_of_dist_tendsto_zero _).sub (U'.tendsto_val_of_dist_tendsto_zero _))
    (((U.tendsto_val_of_dist_tendsto_zero a).sub (U.tendsto_val_of_dist_tendsto_zero (a ⊓ b))).const_mul C)
        (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end CompleteValuedLattice.UltraLimit

end AuxiliaryTheory
