/- Reading edition
Constructs ultraproducts of dimension theories of mass one, proves convergence and
compatibility laws for uniformly truncatable filtrations, and lifts group actions and
dimension-preserving maps.
-/

module

public import P.PrimeCoordinates.S.SwapSymmetricMeansAndAsymptoticMaps
public import P.PrimeCoordinates.F.FinitaryLinearActionsAndDuality
import P.Auxiliary.U.UniformFiltrationTruncation
import P.Auxiliary.O.OppositeFiltrationsAndStepDistances
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {G : Type} [Group G]
def IsFlatAt {I : Type} (𝒰 : Ultrafilter I) {N : I → FiniteRankModel.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε
structure DimensionUltraproduct {I : Type} (𝒰 : Ultrafilter I) (N : I → FiniteRankModel.{0} K) (Ω : FiniteRankModel.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  class_inf : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  class_sup : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  class_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  class_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).comap2 t) = (cls κ S).comap2 t
  class_top : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  measure_class_eq_ultralimit : ∀ ι [Fintype ι] S, FiniteRankModel.size2 (cls ι S) = exists_ultrafilter_limit 𝒰 fun i => FiniteRankModel.size2 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  ultraproduct_step : ∀ x, IsFlatAt 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → FiniteRankModel.{0} K} {M Ω Ω' : FiniteRankModel.{0} K}
private theorem isFlatAt_smul {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : IsFlatAt 𝒰 x) : IsFlatAt 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact FiltrationUltraproduct.uniformlyApproximableAlong.of_bounded (.of_forall fun i => by rw [MetricCone.zero_smul']; exact Filtration2.zero_bounded)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [Filtration2.truncate_smul ht, MetricCone.dist_smul_smul, ← le_div_iff₀' pos]
private theorem exists_extension {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem exists_dimension_ultraproduct (𝒰 : Ultrafilter I) (N : I → FiniteRankModel.{0} K) (h : ∀ i, (N i).mass2 = 1) :
    ∃ Ω, Nonempty (DimensionUltraproduct 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := FiniteRankModel.exists_ultraproduct_of_bdd 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.weightLevelSet
    surj _ _ := V.quotient_map_surjective
    class_inf _ _ := V.class_inf
    class_sup _ _ := V.class_sup
    class_map := V.class_map
    class_comap := V.class_comap
    class_top _ _ := V.class_top
    measure_class_eq_ultralimit _ _ := V.measure_class_eq_ultralimit
    lim := V.ultralimitFiltration
    ultraproduct_step _ hx := (V.latticeUltraproduct Unit).ultraproduct_step hx }⟩⟩
namespace DimensionUltraproduct
variable (U : DimensionUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).mass2 = 1)
theorem class_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (by simp only [FiniteRankModel.val_eq_dim, U.measure_class_eq_ultralimit, FiniteRankModel.dim_bot, ultrafilterLimit_const, le_refl])
private theorem exists_class_hom : ∃ φ : (SubmoduleModel.stack fun i => (N i).toSubmoduleModel).Hom Ω.toSubmoduleModel,
    ∀ ι [Fintype ι] S, φ.app ι (SubmoduleModel.piSub S) = U.cls ι S := by
  choose π hπ using fun i => SubmoduleModel.exists_projection_hom (N := fun i => (N i).toSubmoduleModel) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).app_sup A B)).trans (U.class_sup ι _ _)
  · exact (congrArg _ (funext fun i => (π i).app_inf A B)).trans (U.class_inf ι _ _)
  · exact (congrArg _ (funext fun i => (π i).app_top)).trans (U.class_top ι)
  · exact (congrArg _ (funext fun i => (π i).app_bot)).trans (U.class_bot ι)
  · exact (congrArg _ (funext fun i => (π i).mapComm t A)).trans (U.class_map t _)
  · exact (congrArg _ (funext fun i => (π i).comapComm t A)).trans (U.class_comap t _)
include h in
theorem exists_compatible_ultralimit : ∃ V : FiniteRankModel.UltraLimit 𝒰 N Ω, (∀ ι [Fintype ι] S, V.weightLevelSet S = U.cls ι S) ∧
    ∀ x, IsFlatAt 𝒰 x → V.ultralimitFiltration x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.exists_class_hom
  let V : FiniteRankModel.UltraLimit 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨SubmoduleModel.piSub S, (hφ ι S).trans hS⟩
      hDimPreserved ι _ S A hA := by
        rw [show A = SubmoduleModel.piSub S from SubmoduleModel.Sub.ext fun x => (hA x).trans SubmoduleModel.mem_piSub.symm, hφ, U.measure_class_eq_ultralimit]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => Filtration2.ext (funext fun t => ?_)⟩
  rw [U.ultraproduct_step x hx, (V.latticeUltraproduct Unit).ultraproduct_step hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem mass2 : Ω.mass2 = 1 := by
  obtain ⟨V, -⟩ := U.exists_compatible_ultralimit h
  exact tendsto_nhds_unique V.tendsto_mass (tendsto_const_nhds.congr fun i => (h i).symm)
theorem tendsto_scaled_inner {x y} (hx : IsFlatAt 𝒰 x) (hy : IsFlatAt 𝒰 y) :
    Tendsto (fun i => pairing2 (x i) (y i)) 𝒰 (𝓝 (pairing2 (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.exists_compatible_ultralimit h
  rw [← lim x hx, ← lim y hy]
  exact (V.latticeUltraproduct Unit).tendsto_scaled_inner hx hy
theorem tendsto_dist_ultraproduct {x y} (hx : IsFlatAt 𝒰 x) (hy : IsFlatAt 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.exists_compatible_ultralimit h
  rw [← lim x hx, ← lim y hy]
  exact (V.latticeUltraproduct Unit).tendsto_dist_ultraproduct hx hy
theorem tendsto_degree_ultraproduct {x} (hx : IsFlatAt 𝒰 x) : Tendsto (fun i => (x i).mean2) 𝒰 (𝓝 (U.lim x).mean2) := by
  obtain ⟨V, -, lim⟩ := U.exists_compatible_ultralimit h
  rw [← lim x hx]
  exact (V.latticeUltraproduct Unit).tendsto_degree_ultraproduct hx
theorem ultraproduct_boxplus {x y} (hx : IsFlatAt 𝒰 x) (hy : IsFlatAt 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.exists_compatible_ultralimit h
  obtain ⟨hFlat8, e⟩ := (V.latticeUltraproduct Unit).ultraproduct_boxplus hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ hFlat8]
theorem ultraproduct_smul (t : ℝ≥0) {x} (hx : IsFlatAt 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.exists_compatible_ultralimit h
  obtain ⟨hFlat8, e⟩ := (V.latticeUltraproduct Unit).ultraproduct_smul hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ hFlat8]
theorem ultraproduct_truncate (A : ℝ≥0) {x} (hx : IsFlatAt 𝒰 x) : U.lim (fun i => (x i).truncate2 A) = (U.lim x).truncate2 A := by
  obtain ⟨V, -, lim⟩ := U.exists_compatible_ultralimit h
  rw [← lim x hx, ← lim _ (FiltrationUltraproduct.uniformlyApproximableAlong.of_bounded (.of_forall fun i => Filtration2.truncate_supportedIn (x i) A))]
  exact (V.latticeUltraproduct Unit).ultraproduct_truncate hx A
private theorem flat_and_lim_running_mean {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, IsFlatAt 𝒰 (x n)) (n : ℕ) :
    IsFlatAt 𝒰 (fun i => runningMean (fun k => x k i) n) ∧
      U.lim (fun i => runningMean (fun k => x k i) n) = runningMean (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [runningMean, geodesic_eq_smul_box _ _ ht]
    refine ⟨FiltrationUltraproduct.uniformlyApproximableAlong.box (isFlatAt_smul _ ih.1) (isFlatAt_smul _ (hx _)), ?_⟩
    rw [U.ultraproduct_boxplus h (isFlatAt_smul _ ih.1) (isFlatAt_smul _ (hx _)), U.ultraproduct_smul h _ ih.1, U.ultraproduct_smul h _ (hx _), ih.2]
theorem flat_and_lim_exchangeable_mean {x : ℕ → ∀ i, (N i).F} (hx : IsFlatAt 𝒰 (x 0)) (he : ∀ i, IsSwapSymmetric fun n => x n i)
    (hl : ∀ n i, (x n i).extendedGroupLaw = (x 0 i).extendedGroupLaw) (hOneLeE4 : IsSwapSymmetric fun n => U.lim (x n)) :
    IsFlatAt 𝒰 (fun i => vertexProduct fun n => x n i) ∧ U.lim (fun i => vertexProduct fun n => x n i) = vertexProduct fun n => U.lim (x n) := by
  have mean := U.flat_and_lim_running_mean h fun n => Filtration2.uniformlyApproximableAlong.of_eventually_measure_eq hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.exists_compatible_ultralimit h
  obtain ⟨B, hB⟩ := (((V.latticeUltraproduct Unit).tendsto_scaled_norm hx).pow 2).isBoundedUnder_le
  have hEventuallyDistLe : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (runningMean (fun k => x k i) n) (vertexProduct fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).dist_inductive_mean_sq_le n).trans ?_)
    gcongr
    linarith [(he i).dist_limit_sq_eq_norm_sq_sub 0, sq_nonneg (norm2 (vertexProduct fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have hFlat8 : IsFlatAt 𝒰 fun i => vertexProduct fun n => x n i := Filtration2.uniformlyApproximableAlong.of_uniform_approx fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (hEventuallyDistLe n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨hFlat8, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) hOneLeE4.tendsto_average⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.tendsto_dist_ultraproduct h (mean n).1 hFlat8) (hEventuallyDistLe n)
theorem exists_lifted_group_action (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, GroupAction2 (Γ i) (N i)) :
    ∃ a : GroupAction2 G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.exists_compatible_ultralimit h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.exists_lifted_group_action (G := fun i => Γ i) fun i => ⟨(b i).toGroupAction2, (b i).size2⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.quotient_map_surjective S
    rw [hB, hB]
    exact V.class_eq_of_eventually_eq (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.size2 (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.class_eq_of_eventually_eq ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem exists_pushforward (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, FiniteRankModel.DimensionPreservingMap M (N i)) :
    ∃ D : FiniteRankModel.DimensionPreservingMap M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).inducedMap ι S) → D.inducedMap ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).toFiltration3 x) →
        IsFlatAt 𝒰 y ∧ D.toFiltration3 x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.exists_compatible_ultralimit h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.weightLevelSet S ≤ V.weightLevelSet T := fun e =>
    inf_eq_left.1 ((V.class_inf _ _).symm.trans (V.class_eq_of_eventually_eq (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.weightLevelSet S = V.weightLevelSet T := fun e =>
    V.class_eq_of_eventually_eq (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => exists_extension s fun i hi => (d i hi).inducedMap ι A
  let D : FiniteRankModel.DimensionPreservingMap M Ω :=
    { inducedMap ι _ := ⟨fun A => V.weightLevelSet (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).inducedMap ι).mono hAB⟩
      rank_split_eq ι _ A := (V.measure_class_eq_ultralimit _).trans ((ultrafilterLimit_congr (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).rank_split_eq])).trans (ultrafilterLimit_const _))
      split_top ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).split_top ι)).trans V.class_top
      map_le t A := (V.class_map t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.class_comap t _).le
      split_sum A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).split_sum]).trans (V.class_block_sum _ _) }
  have inducedMap : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).inducedMap ι S) →
      D.inducedMap ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, inducedMap, fun x y e => ?_⟩
  have hFlat8 : IsFlatAt 𝒰 y := Filtration2.uniformlyApproximableAlong.of_eventually_const_measure (μ := x.extendedGroupLaw) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, law_toFiltration])
  refine ⟨hFlat8, Filtration2.ext (funext fun t => ?_)⟩
  rw [U.ultraproduct_step y hFlat8, (D.toFiltration3 x).left]
  exact biInf_congr fun r _ => inducedMap Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem exists_complex_curve_evaluation (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubmoduleModel.Hom (N i).toSubmoduleModel)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := N i) ((φ i hi).app ι S) = FiniteRankModel.size2 S) :
    ∃ Φ : M.toSubmoduleModel.Hom Ω.toSubmoduleModel, ∀ ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := Ω) (Φ.app ι S) = FiniteRankModel.size2 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.exists_compatible_ultralimit h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.weightLevelSet S = V.weightLevelSet T := fun e =>
    V.class_eq_of_eventually_eq (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => exists_extension (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.weightLevelSet (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, SubmoduleModel.Hom.app_sup]).trans (V.class_sup _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, SubmoduleModel.Hom.app_inf]).trans (V.class_inf _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).app_top).trans V.class_top
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).app_bot).trans V.class_bot
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).mapComm]).trans (V.class_map t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).comapComm]).trans (V.class_comap t _)
  · exact (V.measure_class_eq_ultralimit _).trans ((ultrafilterLimit_congr (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (ultrafilterLimit_const _))
private theorem map_ultralimitFiltration (U' : DimensionUltraproduct 𝒰 N' Ω') (d : ∀ i, FiniteRankModel.DimensionPreservingMap (N i) (N' i)) (D : FiniteRankModel.DimensionPreservingMap Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.inducedMap ι (U.cls ι S) = U'.cls ι fun i => (d i).inducedMap ι (S i)) {x} (hx : IsFlatAt 𝒰 x) :
    D.toFiltration3 (U.lim x) = U'.lim fun i => (d i).toFiltration3 (x i) := by
  obtain ⟨V, cls, lim⟩ := U.exists_compatible_ultralimit h
  obtain ⟨V', cls', lim'⟩ := U'.exists_compatible_ultralimit fun i => (mass_eq_of_dimensionMap (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (Filtration2.uniformlyApproximableAlong.of_eventually_measure_eq hx (.of_forall fun i => law_toFiltration (d i) (x i)))]
  exact V.map_ultralimitFiltration V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem exists_induced_dimension_map (U' : DimensionUltraproduct 𝒰 N' Ω') (d : ∀ i, FiniteRankModel.DimensionPreservingMap (N i) (N' i)) :
    ∃ D : FiniteRankModel.DimensionPreservingMap Ω Ω', (∀ ι [Fintype ι] S, D.inducedMap ι (U.cls ι S) = U'.cls ι fun i => (d i).inducedMap ι (S i)) ∧
      ∀ x, IsFlatAt 𝒰 x → D.toFiltration3 (U.lim x) = U'.lim fun i => (d i).toFiltration3 (x i) := by
  obtain ⟨V, cls, -⟩ := U.exists_compatible_ultralimit h
  obtain ⟨V', cls', -⟩ := U'.exists_compatible_ultralimit fun i => (mass_eq_of_dimensionMap (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.exists_pushforward V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.map_ultralimitFiltration h U' d D hD hx⟩
end DimensionUltraproduct
theorem IsFlatAt.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).mass2 = 1) (hx : IsFlatAt 𝒰 x) (hy : IsFlatAt 𝒰 y) :
    IsFlatAt 𝒰 fun i => x i ⊞₂ y i := FiltrationUltraproduct.uniformlyApproximableAlong.box hx hy
theorem IsFlatAt.const (x : M.F) : IsFlatAt 𝒰 (N := fun _ => M) fun _ => x :=
  Filtration2.uniformlyApproximableAlong.of_eventually_const_measure (.of_forall fun _ => rfl)
theorem IsFlatAt.of_eventually_measure_eq {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : IsFlatAt 𝒰 x) (h : ∀ i, (y i).extendedGroupLaw = (x i).extendedGroupLaw) :
    IsFlatAt 𝒰 y := Filtration2.uniformlyApproximableAlong.of_eventually_measure_eq hx (.of_forall h)

structure UltrapowerExtension (𝒰 : Ultrafilter I) (S T : admissibleDefect K G) extends Ext S T where
  U : DimensionUltraproduct 𝒰 (fun _ => S.src.M) T.src.M
  U' : DimensionUltraproduct 𝒰 (fun _ => S.tgt.M) T.tgt.M
  i_eq_const : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  iPrime_eq_const : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  inducedMap : ∀ ι [Fintype ι] A, T.d.inducedMap ι (U.cls ι A) = U'.cls ι fun n => S.d.inducedMap ι (A n)
private theorem diagonal_eq_lim_const {O : AdmissibleData K G} {b : GroupAction2 G Ω} (U : DimensionUltraproduct 𝒰 (fun _ => O.M) Ω) (i : EquivariantEmbedding O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.toFiltration3 x = U.lim fun _ => x := by
  refine Filtration2.ext (funext fun t => ?_)
  rw [U.ultraproduct_step _ (IsFlatAt.const x), (i.toFiltration3 x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem exists_equivariant_ultrapower (𝒰 : Ultrafilter I) (O : AdmissibleData K G) :
    ∃ (P : AdmissibleData K G) (U : DimensionUltraproduct 𝒰 (fun _ => O.M) P.M) (i : EquivariantEmbedding O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.mass2 = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_dimension_ultraproduct 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.exists_lifted_group_action one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.exists_complex_curve_evaluation one Set.univ univ_mem (fun _ _ => SubmoduleModel.Hom.id2 _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.mass2 one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem exists_ultrapower_extension (𝒰 : Ultrafilter I) (S : admissibleDefect K G) : ∃ T, Nonempty (UltrapowerExtension 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := exists_equivariant_ultrapower 𝒰 S.src
  obtain ⟨P', U', i', hDiagPrime, act'⟩ := exists_equivariant_ultrapower 𝒰 S.tgt
  obtain ⟨D, inducedMap, toFiltration3⟩ := U.exists_induced_dimension_map (fun _ => S.src.one) U' fun _ => S.d.toDimensionPreservingMap
  have hEquivariant : ∀ g ι [Fintype ι] A, D.inducedMap ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.inducedMap ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', inducedMap, S.d.hEquivariant]
  refine ⟨⟨P, P', ⟨D, hEquivariant⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, hDiagPrime, act, act', inducedMap⟩⟩⟩
  rw [diagonal_eq_lim_const U i diag, diagonal_eq_lim_const U' i' hDiagPrime]
  exact toFiltration3 _ (IsFlatAt.const x)
namespace UltrapowerExtension
variable {S T : admissibleDefect K G} (E : UltrapowerExtension 𝒰 S T)
theorem source_embedding_eq_lim_const (x) : E.i.toFiltration3 x = E.U.lim fun _ => x := diagonal_eq_lim_const E.U E.i E.i_eq_const x
theorem target_embedding_eq_lim_const (x) : E.i'.toFiltration3 x = E.U'.lim fun _ => x := diagonal_eq_lim_const E.U' E.i' E.iPrime_eq_const x
theorem action_ultralimitFiltration (g) {x} (hx : IsFlatAt 𝒰 x) : T.src.a.toFiltration3 g (E.U.lim x) = E.U.lim fun n => S.src.a.toFiltration3 g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.exists_compatible_ultralimit fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.toFiltration3 g (x n)) (hx.of_eventually_measure_eq fun n => FiniteRankModel.isoTransfer_preserves_total _ _ (x n))]
  exact V.action_ultralimitFiltration (b := ⟨T.src.a.toGroupAction2, T.src.a.size2⟩) (fun _ => S.src.a.size2 g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem dimension_map_lim {x} (hx : IsFlatAt 𝒰 x) : T.d.toFiltration3 (E.U.lim x) = E.U'.lim fun n => S.d.toFiltration3 (x n) :=
  E.U.map_ultralimitFiltration (fun _ => S.src.one) E.U' (fun _ => S.d.toDimensionPreservingMap) T.d.toDimensionPreservingMap E.inducedMap hx
end UltrapowerExtension

end AuxiliaryTheory.PrimeCoordinates
