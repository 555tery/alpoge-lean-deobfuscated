/- Reading edition
Develops independence under coordinate renaming and constructs triples of variables whose
independence and nondegeneracy persist under triangular additive shifts.
-/

module

public import P.PrimeCoordinates.I.IndependentFiltrationsAndPolarCones

@[expose] public section

open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence
open MetricCone CompleteCATZeroSpace
variable {Γ Δ Θ : Type}

theorem factors_through_self (Z : SampleDomain → Γ) : determinedBy Z Z := fun _ _ e => e
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') :=
    fun _ _ e => congrArg Prod.fst e
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') :=
    fun _ _ e => congrArg Prod.snd e
theorem determined_comp (f : Γ → Δ) (Z : SampleDomain → Γ) : determinedBy (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem indep_fst_of_indep_pair {Z : SampleDomain → Γ} {Y : SampleDomain → Δ} {Y' : SampleDomain →
    Θ} (h : Indep Z (pair2 Y Y')) : Indep Z Y :=
  h.mono (factors_through_self Z) (fst_factors_through_pair Y Y')
theorem indep_snd_of_indep_pair {Z : SampleDomain → Γ} {Y : SampleDomain → Δ} {Y' : SampleDomain →
    Θ} (h : Indep Z (pair2 Y Y')) : Indep Z Y' :=
  h.mono (factors_through_self Z) (snd_factors_through_pair Y Y')

theorem exists_injective_variable_code {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') : ∃ (g :
    RenamingGroup) (I I' : Finset CoordSlot),
    Disjoint I I' ∧ DependsOn (rename2 g Z) (I : Set CoordSlot) ∧ DependsOn (rename2 g Z') (I' : Set CoordSlot) := by
  obtain ⟨B, hB, hB'⟩ := h.exists_representative_of_blocks
  have back : ∀ {Θ : Type} {Y : CoordIndex CoordSlot} {V : SampleDomain → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (rename2 B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← CoordIndex.move_le_move_iff B.g.1, ker_rename, ← CoordIndex.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.rename2 B.g⁻¹).exists_on
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, dependsOn_iff_kerOn.2 (back hB),
    dependsOn_iff_kerOn.2 ((agree_on_sdiff A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem dependsOn_of_determinedBy {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {I : Set CoordSlot} (h :
    DependsOn Z I) (h' : determinedBy Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem determinedBy_rename {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z' Z) (g :
    RenamingGroup) : determinedBy (rename2 g Z') (rename2 g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem exists_renaming_of_fiberCount_eq {E E' : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E)
    (hRenamed : Uniform2 E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : RenamingGroup, rename2 g E = E' ∧ rename2 g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.pair2 h.2.1) (hRenamed.1.pair2 h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, hRenamed.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem norm_eq_of_equivariant_nondegenerate {K : Type} [Field K] {W : EquivariantModel K} {x : (SampleDomain →
    Γ) → W.M.F} (hx : Eqv x) {E E' : SampleDomain → Γ}
    (hE : Uniform2 E) (hRenamed : Uniform2 E') : norm2 (x E) = norm2 (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hRenamed.1 fun c => by rw [hE.2, hRenamed.2]
  rw [← hx g E hE, norm2, norm2, ← dist_smul g, action_zero]

variable [AddCommGroup Γ]
theorem shift {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z) (κ : Δ → Γ) :
    Uniform2 (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.shearMatrix hE fun z => Equiv.addRight (κ z)

structure GridBoundary (A D : SampleDomain → Γ) (Z : SampleDomain → Δ) : Prop where
  nondegA : Uniform2 A
  nondegD : Uniform2 D
  indA : Indep A (pair2 D Z)
  indepDZ : Indep D Z

theorem exists_gridBoundary {A : SampleDomain → Γ} {Z : SampleDomain → Δ} (hA : Uniform2 A) (h : Indep A Z) : ∃ D,
    GridBoundary A D Z := by
  obtain ⟨D, hD, ind⟩ := exists_nondegenerate_indep Γ (hA.1.pair2 h.2.1)
  exact ⟨D, hA, hD, (ind.box_assoc2 h).2, indep_snd_of_indep_pair ind⟩

namespace GridBoundary
variable {A D : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : GridBoundary A D Z)
include h
omit [AddCommGroup Γ] in
theorem indep_right_pair : Indep D (pair2 A Z) := (h.indA.box_assoc2 h.indepDZ).2
omit [AddCommGroup Γ] in
theorem indep_left_base : Indep A Z := indep_snd_of_indep_pair h.indA
omit [AddCommGroup Γ] in
theorem exists_uniform_multiplier_of_lifts : Uniform2 (pair2 A D) := nondegenerate_pair_iff.2 ⟨h.nondegA,
    h.nondegD, indep_fst_of_indep_pair h.indA⟩
theorem left (κ : Γ × Δ → Γ) : GridBoundary (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.nondegA h.indA κ).1, h.nondegD, (shift h.nondegA h.indA κ).2, h.indepDZ⟩
theorem right (κ : Δ → Γ) : GridBoundary A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.nondegA, (shift h.nondegD h.indepDZ κ).1,
    h.indA.mono (factors_through_self A) (determined_comp (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (pair2 D Z)),
    (shift h.nondegD h.indepDZ κ).2⟩
end GridBoundary

end AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence
