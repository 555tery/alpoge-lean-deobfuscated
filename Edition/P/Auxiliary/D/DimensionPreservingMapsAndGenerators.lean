/- Reading edition
Shows that dimension-preserving homomorphisms are injective isometries, transports
filtration properties, and characterizes approximate generation through the inclusion of a
generated subsystem.
-/

module

public import P.Auxiliary.S.SubsystemGeneratedByClosure
public import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.FiniteRankModel
open MetricCone
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : FiniteRankModel.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) {ι : Type} [Fintype ι]

theorem dist_app_of_preserves_dim (h : ∀ A : M.Sub ι, size2 (M := N) (φ.app ι A) = size2 A) (A B : M.Sub ι) :
    ValuedLattice.dist2 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValuedLattice.dist2 A B := by
  change size2 (M := N) (φ.app ι A ⊔ φ.app ι B) - size2 (M := N) (φ.app ι A ⊓ φ.app ι B) = size2 (A ⊔ B) - size2 (A ⊓ B)
  rw [← φ.app_sup, ← φ.app_inf, h, h]

theorem injective_app_of_preserves_dim (h : ∀ A : M.Sub ι, size2 (M := N) (φ.app ι A) = size2 A) : Function.Injective (φ.app ι) :=
  fun A B e => ValuedLattice.eq_of_valDist_eq_zero (L := M.Sub ι) (by rw [← dist_app_of_preserves_dim φ h, e, ValuedLattice.valDist_self])

theorem app_iSup_finite {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.app_finset_sup _ A

theorem app_eq_of_approxClosure_eq_univ {ψ : M.toSubmoduleModel.Hom N.toSubmoduleModel} {𝒰 : Set (M.Sub Unit)}
    (hgen : M.approxClosure 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, size2 (M := N) (φ.app ι A) = size2 A) (hψ : ∀ A : M.Sub ι, size2 (M := N) (ψ.app ι A) = size2 A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine ValuedLattice.eq_of_valDist_eq_zero (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε =>
      ?_) (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have hLift := ValuedLattice.valDist_triangle (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [dist_app_of_preserves_dim φ hφ, φ.app_eq_of_eq_on_generators h hB, dist_app_of_preserves_dim ψ hψ,
      ValuedLattice.valDist_comm B] at hLift
  linarith

variable (h : ∀ A : M.Sub Unit, size2 (M := N) (φ.app Unit A) = size2 A)
theorem gram_mapFiltration (x y : M.F) : pairing2 (mapFiltration φ h x) (mapFiltration φ h y) = pairing2 x y :=
    inner_isometry_of_map_zero (isometry_isoTransfer φ h) (isoTransfer_zero φ h) x y
theorem firstMoment_mapFiltration (x : M.F) : (mapFiltration φ h x).mean2 = x.mean2 := Filtration2.degree_map2 _ _ _ x
theorem isOpposite_mapFiltration_iff {x y : M.F} : Filtration2.IsOpposite (mapFiltration φ h x) (mapFiltration φ h y) ↔
    Filtration2.IsOpposite x y := by
  rw [Filtration2.IsOpposite, Filtration2.IsOpposite, ← isoTransfer_add, ← isoTransfer_zero φ h,
      (isometry_isoTransfer φ h).injective.eq_iff]
theorem mapFiltration_cancelsOnSteps_iff {n n' x : M.F} (o : Filtration2.IsOpposite n n') (k : Filtration2.CancelsOnSteps n n' x) :
    Filtration2.CancelsOnSteps (mapFiltration φ h n) (mapFiltration φ h n') (mapFiltration φ h x) := by
  rw [((isOpposite_mapFiltration_iff φ h).2 o).compatible_iff_inner_add_eq_zero, gram_mapFiltration, gram_mapFiltration]
  exact (o.compatible_iff_inner_add_eq_zero x).1 k

theorem exists_mapFiltration_of_steps_in_range {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F,
    mapFiltration φ h x = y := by
  choose s hs using hy
  have inj := injective_app_of_preserves_dim φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.app_inf, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have hLipschitz : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [val_eq_dim, h, one_mul, le_refl]
  have hValStep : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, val_eq_dim, val_eq_dim, h]
  have hMassEq : AuxiliaryTheory.mass2 (M.Sub Unit) = AuxiliaryTheory.mass2 (N.Sub Unit) := by
    rw [AuxiliaryTheory.mass2, AuxiliaryTheory.mass2, val_eq_dim, val_eq_dim, ← h, φ.app_top]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, Filtration2.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteValuedLattice.map_iInf_directed (L' := N.Sub Unit) mono hLipschitz dir]
    simp only [hs]
  · rw [CompleteValuedLattice.map_iSup_directed (L' := N.Sub Unit) mono hLipschitz anti.directed_le, φ.app_top]
    simp only [hs]
    exact y.top
  · rw [CompleteValuedLattice.map_iInf_directed (L' := N.Sub Unit) mono hLipschitz anti.directed_ge, φ.app_bot]
    simp only [hs]
    exact y.bot
  · simpa only [hValStep] using y.lowerIntegrable
  · simpa only [hValStep, hMassEq] using y.upperIntegrable
end Isometric

section Gen
variable (M : FiniteRankModel.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem dim_closureInclusion (A : (M.gen 𝒰).Sub ι) : size2 (M := M) ((M.closureInclusion 𝒰).app ι A) = size2 A := rfl
theorem mem_range_closureInclusion_iff {A : M.Sub ι} : A ∈ Set.range ((M.closureInclusion 𝒰).app ι) ↔ A ∈ M.approxClosure 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem generated_mem_approxClosure2 {A : M.Sub ι} (h : SubmoduleModel.Generated 𝒰 ι A) : A ∈ M.approxClosure 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [ValuedLattice.valDist_self]⟩

variable {M 𝒰}
theorem exists_generated_preimage2 {N : FiniteRankModel.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : SubmoduleModel.Generated 𝒰 ι B) :
    ∃ A, SubmoduleModel.Generated 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.app_bot⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.app_inf A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.app_sup A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.mapComm t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.comapComm t A⟩

theorem approxClosure_eq_univ_of_lifts {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.closureInclusion 𝒰).app Unit V = U) :
    (M.gen 𝒰).approxClosure 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.mem_range_closureInclusion_iff 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := exists_generated_preimage2 (M.closureInclusion 𝒰) h hB
  exact ⟨B', hB', by rwa [dist_app_of_preserves_dim _ (M.dim_closureInclusion 𝒰)] at d⟩
end Gen

end AuxiliaryTheory.FiniteRankModel
