/- Reading edition
Shows a finite measure on [1,p) with total mass log p that is invariant under
multiplication by √2 reduced modulo powers of p must equal the canonical measure, using
norms of coordinate box sums.
-/

module

public import P.PrimeCoordinates.E.EquivariantWeightedSupportSystems
public import P.PrimeCoordinates.N.NormalizedScalingAndProfileIntegrability
import P.PrimeCoordinates.L.LogCircleRigidityOfNormalizedScaling
import P.PrimeCoordinates.W.WeightedCoordinatePairsAndCommonModels
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

omit [W.IsDense] in
private theorem exists_shear_matching (D : WeightedSupportSystem W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : RenamingGroup, ∀ γ, isAdmissibleWeight p γ → ∀ α, g • D.fibre_interp_indicator_eq_box_add γ (coord2 p (n α)) =
        D.fibre_interp_indicator_eq_box_add γ (E α) := by
  have names := nondegenerate_coord_family (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((nondegenerate_family_iff.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem WeightedSupportSystem.power2 (D : WeightedSupportSystem W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → SampleDomain → ZMod p} {E' : (Σ α, Fin (q α)) → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
    (hRenamed : Uniform2 fun ω a => E' a ω) : ∃ (M₀ : FiniteRankModel.{0} (PrimeFieldClosure p)) (φ ψ :
        M₀.toSubmoduleModel.Hom W.M.toSubmoduleModel)
      (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (φ.app Unit S) = FiniteRankModel.size2 S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (ψ.app Unit S) = FiniteRankModel.size2 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // isAdmissibleWeight p γ} → M₀.F), Filtration2.CompatibleOppositePairs x x' ∧ ∀ α γ,
        FiniteRankModel.mapFiltration φ hφ (x (α, γ)) = D.fibre_interp_indicator_eq_box_add γ.1 (E α) ∧
            FiniteRankModel.mapFiltration ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun l => D.fibre_interp_indicator_eq_box_add (γ.1 ∘
              fractionalScale p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := NormalizedScaling.exists_disjoint_embeddings σ
  obtain ⟨t, ht⟩ := NormalizedScaling.exists_disjoint_embeddings (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := NormalizedScaling.exists_weighted_common_source hq hs ht D
  obtain ⟨g, hg⟩ := exists_shear_matching D hE hs.app_injective2
  obtain ⟨g', hg'⟩ := exists_shear_matching D hRenamed ht.app_injective2
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.hActDim g Unit _).trans (hφ S),
    fun S => (W.hActDim g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', smul_finset_box_sum, hg' _ (NormalizedScaling.profile_comp_normalized_scaling γ.2 pos)]
theorem measure_eq_of_scaling_invariant (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (fractionalScale p √2) = m) : m = logMeasure p :=
  NormalizedScaling.eq_logMeasure_of_sqrt_two_invariant hp m h0 h1 h

private theorem coord_nondegenerate (n : ℕ) : Uniform2 (coord2 p n) :=
  (nondegenerate_family_iff.1 (nondegenerate_coord_family (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem nondegenerate_coord_pair2 : Uniform2 fun ω (l : Fin 2) => coord2 p l ω :=
  nondegenerate_coord_family (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem norm_sq_boxSum_two_coords (D : WeightedSupportSystem W) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) :
    norm2 (coneSum Finset.univ fun l : Fin 2 => D.fibre_interp_indicator_eq_box_add γ (coord2 p l)) ^ 2 =
        2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat nondegenerate_coord_pair2
  have hInnerZero : pairing2 (D.fibre_interp_indicator_eq_box_add γ (coord2 p 0)) (D.fibre_interp_indicator_eq_box_add γ
      (coord2 p 1)) = 0 := by
    have := (D.B NormalizedScaling.all).gram_F_F_indep hγ hγ (NormalizedScaling.linearIndependent_first_two zero_ne_one)
    rwa [D.link _ _ _ hγ (e_ne_zero2 _), D.link _ _ _ hγ (e_ne_zero2 _), e, e, linear_form_single_one, linear_form_single_one] at this
  have hEraseEmpty : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.finsetBoxSum_split_pair zero_ne_one fun l => mem γ l hγ, hEraseEmpty, finsetBoxSum_empty, box_zero,
      normOf_box_sq, ← inner_self, ← inner_self,
    D.inner_eq_integral_mul hγ hγ (coord_nondegenerate _), D.inner_eq_integral_mul hγ hγ (coord_nondegenerate _)]
  exact (congrArg (_ + 2 * ·) hInnerZero).trans (by ring)

private theorem integral_sq_scaling_invariant (D : WeightedSupportSystem W) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (fractionalScale p √2 μ) * γ (fractionalScale p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.power2 (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => coord2 p 0)
    (E' := fun a => coord2 p a.2) ((coord_nondegenerate 0).comp (uniform_fibers_equiv (Equiv.funUnique Unit _).symm))
    (nondegenerate_coord_pair2.comp (uniform_fibers_equiv ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((norm_mapFiltration φ hφ (x ((), ⟨γ, hγ⟩))).trans (norm_mapFiltration ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← inner_self, D.inner_eq_integral_mul hγ hγ (coord_nondegenerate 0), normOf_smul, mul_pow,
      norm_sq_boxSum_two_coords D (NormalizedScaling.profile_comp_normalized_scaling hγ (by positivity))] at e
  simpa using e

theorem WeightedSupportSystem.measure_eq_canonical (D : WeightedSupportSystem W) (hp : 3 ≤ p) : D.m = logMeasure p := by
  obtain ⟨fin, supp, mass⟩ := D.measure_finite_support_mass
  refine measure_eq_of_scaling_invariant hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integral_sq_scaling_invariant D ((isAdmissibleWeight.const 1).indicator3 hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (NormalizedScaling.measurable_normalized_scaling _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (NormalizedScaling.measurable_normalized_scaling _ hA)]
  rfl

end AuxiliaryTheory.PrimeCoordinates
