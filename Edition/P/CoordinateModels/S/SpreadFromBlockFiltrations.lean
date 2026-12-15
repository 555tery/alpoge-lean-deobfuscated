/- Reading edition
Combines block filtration realizations, orthogonality across disjoint coordinates and
compatibility with level reduction to establish the spread conditions for weighted
generator combinations.
-/

module
public import P.CoordinateModels.E.EquivariantRealizationAndFramePushforward
public import P.CoordinateModels.F.FlatSplitConesAndDimensionInvariance
public import P.CoordinateModels.S.ShearedPlaneNormBoundsAndEvaluations
import P.CoordinateModels.N.NondegeneratePairedCoordinateModels

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ admissibleWindow p) {lam : ℝ≥0} (ok : withinBounds p (indicatorWeight U) lam)
namespace Scheme2
include hU hI ok

theorem blockFiltration_laws (m : ℕ) (ι : ℕ ↪ ℕ) : IsGaussianEmbedding m (logInner p (indicatorWeight U)
    (indicatorWeight U)) (S.extendedRep (indicatorWeight U) lam ι) where
  toIsModularEmbedding := S.extendedRep_valid ok
  flat := S.flatSubcone_split_blocks ok
  normal := S.matchedGenerated_of_mem_split_cone ok
  base g := (S.base_proof hU hI ok g).1
  fibre_property g := (S.base_proof hU hI ok g).2

theorem exists_equivariant_realization (m : ℕ) (ι : ℕ ↪ ℕ) : ∃ (Ω : FiniteRankModel.{0} (PrimeFieldClosure p))
    (X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ),
      ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N :=
  CoordinateModels.exists_equivariant_realization (S.blockFiltration_laws hU hI ok m ι)
      (S.matrixDimInvariant_lifted_tags ok) fun l _ hj => S.exists_opposite_orthogonal_on ok l hj

omit hU hI in
private theorem rename_linePoint_filtration {m : ℕ} (ι : ℕ ↪ ℕ) (g : RenamingGroup) {a : LevelVector p m} (ha :
    IsPrimitive2 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.extendedRep (indicatorWeight U) lam ι (linearCombo a i) = S.G (indicatorWeight U) (m + 1) i (rename2 g (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi,
      (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

omit hU hI in
private theorem gram_eq_zero_of_disjoint_embeddings {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N :
    Condition p m} {N' : Condition p m'}
    (hN : isTame N) (hN' : isTame N') : pairing2 (S.extendedRep (indicatorWeight U) lam ι N) (S.extendedRep
        (indicatorWeight U) lam ι' N') = 0 :=
  let ⟨n, _, on⟩ := S.extendedRep_polar_supported ok hN
  let ⟨_, _, hOnOther⟩ := S.extendedRep_polar_supported ok hN'
  gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet_of_avoids h _ _ _ _) n on hOnOther

variable [NeZero p]

omit hU hI in
private theorem reduced_generator_eq_single_comb {m n : ℕ} (hm : m < n) {L : SampleDomain → ZMod (p ^ n)} (hL :
    Uniform2 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (indicatorWeight U) (m + 1) (i + 1) (reduce2 p (m + 1) ∘ L) =
      S.trivial_of_quartic_vanish (indicatorWeight U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.weightedGeneratorSum_single ok.pf hL, ← S.generator_up (Nat.succ_le_succ hi) hm]

theorem flattenFinEquiv {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n))
    (hj : ∀ β, j β < n) (hE : Uniform2 fun ω α => E α ω) :
    Nonempty (BlockData (S.trivial_of_quartic_vanish (indicatorWeight U) n) (logInner p (indicatorWeight U)
        (indicatorWeight U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := exists_injective_variable_code hj hE
  choose Ω X φ hφ e using fun β => S.exists_equivariant_realization hU hI ok (j β) (ι β)
  have hCompProperty : ∀ β, FiniteRankModel.PreservesDim ((W.act.hom g).comp (φ β)) := fun β => (hφ β).comp (W.hActDim g)
  have val : ∀ β N, isTame N → FiniteRankModel.mapFiltration _ (hCompProperty β Unit) ((X β).ζ N) =
      g • S.extendedRep (indicatorWeight U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  refine ⟨⟨Ω, X, _, hCompProperty, fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [val β N hN, val β' N' hN', inner_smul_smul2]
    exact S.gram_eq_zero_of_disjoint_embeddings ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
  · rw [val β _ (.inl (linePoint_fg _ _)), S.rename_linePoint_filtration ok _ g (basis_image_zero_add_smul_one _) (Nat.succ_le_succ hi),
      ← S.reduced_generator_eq_single_comb ok (hj β) (nondegenerate_sheared_pair_first hE β y) hi]
    congr 1
    funext ω
    have Z := congrFun (hg β false) ω
    have X := congrFun (hg β true) ω
    simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
    simp only [coordForm, linear_form_add, linear_form_smul, linear_form_single_one, Function.comp_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      reduce_add (hj β), reduce_mul (hj β), Z, X]
  · rw [val β _ (.inl (linePoint_fg _ _)), S.rename_linePoint_filtration ok _ g basis_image_one_vector (Nat.succ_le_succ hi),
      ← S.reduced_generator_eq_single_comb ok (hj β) (nondegenerate_pair_second hE β) hi, coordForm,
          linear_form_single_one, ← hg β true, Bool.toNat_true]

theorem exact (n : ℕ) : IsAdmissibleZeta (S.trivial_of_quartic_vanish (indicatorWeight U) n) (logInner p
    (indicatorWeight U) (indicatorWeight U)) where
  pos := ok.pos
  zeta := ⟨_, _, S.scheme_tensor_admissible ok.pf ok.le⟩
  normal _ a hE := S.comb_matchedGenerated ok.pf hE a
  blocks := S.flattenFinEquiv hU hI ok

end Scheme2
end AuxiliaryTheory.CoordinateModels
