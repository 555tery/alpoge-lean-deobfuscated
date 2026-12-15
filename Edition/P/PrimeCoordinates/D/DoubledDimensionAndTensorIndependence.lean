/- Reading edition
Represents endomorphism-invariant submodules by split matrix images and computes tensor
dimensions to prove independence of the dimension-preserving doubling map from invariant
submodules.
-/

module

public import P.Auxiliary.I.IndependentSupportFiltrationAdditivity
public import P.Auxiliary.F.FinitePowersOfMeasuredSystems
public import P.Auxiliary.E.EndomorphismStabilityAndCellSplitting
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
open LocalModels SubmoduleModel FiniteRankModel
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem exists_split_matrix_of_invariant {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (act2 W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨act2 W s x, trivial, funext fun i => ?_⟩
    rw [arithmeticAction_comp_apply, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [arithmeticAction_apply, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show act2 W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [arithmeticAction_apply, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem mem_vectorTimesRow_iff {M : SubmoduleModel.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.mem_pi2 (Sub.mem_comap2.trans ?_)
  rw [arithmeticAction_of_selection_entries Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.mem_pi2

variable {M : FiniteRankModel.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def blockDiagonalLift (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem blockDiagonalLift_apply_slice (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => act2 M.W (blockDiagonalLift ι t) z ((i, q.1), q.2)) = act2 M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [arithmeticAction_apply, blockDiagonalLift, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem arithmeticAction_mem_of_terms {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem flat_tensor_eq_blockDiagonal_map (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubmoduleModel.power2 κ).Sub μ}
    (hT : flat T = Sub.map t ⊤) :
    flat ((replicateSub κ A).vectorTimesRow T) = (Sub.stack fun _ : ρ => A).map (blockDiagonalLift ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, act2 M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, mem_flat_symm, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => mem_flat.trans (mem_vectorTimesRow_iff.trans ⟨fun ⟨col, hCol⟩ => ?_, ?_⟩)
  · refine ⟨fun q => act2 M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.mem_pi2.2 fun j => ?_, funext fun q => ?_⟩
    · exact arithmeticAction_mem_of_terms (s j) fun m => mem_replicate_sub.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (hCol q.1.1)
      refine (congrFun (blockDiagonalLift_apply_slice t _ q.1.1) (q.1.2, q.2)).trans ?_
      change act2 M.W t (act2 M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, arithmeticAction_comp_apply s, h, arithmeticAction_one_apply, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => mem_replicate_sub.2 fun k => ?_, fun i => (row _).2 ⟨_, (blockDiagonalLift_apply_slice t z i).symm⟩⟩
    rw [show (fun i => act2 M.W (blockDiagonalLift ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (blockDiagonalLift_apply_slice t z i) (m, k)]
    exact arithmeticAction_mem_of_terms _ (Sub.mem_pi2.1 hz)

theorem dim_stack_const (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    size2 (M := M) (Sub.stack fun _ : ρ => A) = Fintype.card ρ * size2 A := by
  simp [dim_prod]

theorem dim_map_of_injective (t : Matrix μ ι K) (h : ∀ x, act2 M.W t x = 0 → x = 0) (A : M.Sub ι) :
    size2 (M := M) (A.map t) = size2 A := by
  have ker : A ⊓ Sub.comap2 t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [dim_eq_map_add_ker t A, ker, dim_bot, add_zero]

theorem dim_flat_tensor_of_split_image (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubmoduleModel.power2 κ).Sub μ}
    (hT : flat T = Sub.map t ⊤) :
    size2 (M := M) (flat ((replicateSub κ A).vectorTimesRow T)) = Fintype.card ρ * size2 A := by
  rw [flat_tensor_eq_blockDiagonal_map h A hT, dim_map_of_injective, dim_stack_const]
  refine fun z hz => funext fun q => ?_
  have e : act2 M.W t (fun j => z (q.1, j)) = 0 := by rw [← blockDiagonalLift_apply_slice, hz]; rfl
  have := congrArg (act2 M.W s) e
  rw [arithmeticAction_comp_apply, h, arithmeticAction_one_apply, map_zero] at this
  exact congrFun this q.2

theorem dim_map_top_of_left_inverse (h : s * t = 1) : size2 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.mass2 := by
  rw [dim_map_of_injective, dim_top]
  intro x hx
  rw [← arithmeticAction_one_apply (R := K) x, ← h, arithmeticAction_mul_apply, hx, map_zero]

def importedPlaneHeightTheorem (M : FiniteRankModel.{0} K) : FiniteRankModel.{0} K := (M.power2 (Fin 2)).rescale2 (1 / 2) (by norm_num)

theorem dim_doubled_eq_half_flat (A : (M.toSubmoduleModel.power2 (Fin 2)).Sub ι) : size2 (M :=
    importedPlaneHeightTheorem M) A = size2 (M := M) (flat A) / 2 := by
  refine (dimension_rescale (M.power2 (Fin 2)) _ _ A).trans ?_
  rw [dimension_power_eq_flat]
  push_cast
  ring

def doublingHom (M : FiniteRankModel.{0} K) : M.toSubmoduleModel.Hom (importedPlaneHeightTheorem M).toSubmoduleModel :=
    powerHom M.toSubmoduleModel (Fin 2)

theorem dim_doublingHom (A : M.Sub ι) : size2 (M := importedPlaneHeightTheorem M) ((doublingHom M).app ι A) = size2 A := by
  refine (dim_doubled_eq_half_flat (replicateSub (Fin 2) A)).trans ?_
  rw [flat_replicate_sub, dim_stack_const]
  simp

theorem indep_doublingHom_of_invariant (hM : M.mass2 = 1) {𝒰 : Set ((importedPlaneHeightTheorem M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.BoundedTensorSublattice (f.compLeft (Fin 2))) :
    Indep (Set.range ((doublingHom M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := exists_generated_preimage2 (𝒱 := Set.univ) (doublingHom M) (fun U hU => hU.imp fun _ e => ⟨trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := exists_split_matrix_of_invariant (flat (M := M.toSubmoduleModel) (κ := Fin 2) T).1
    fun f x hx => hT.bounded_images_form_sublattice (h f) _ hx
  have e' : flat (M := M.toSubmoduleModel) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [dim_doublingHom, dim_doubled_eq_half_flat T, e', dim_map_top_of_left_inverse hst, hM]
  refine (dim_doubled_eq_half_flat ((replicateSub (Fin 2) A).vectorTimesRow T)).trans ?_
  rw [dim_flat_tensor_of_split_image hst A e']
  ring
end AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
