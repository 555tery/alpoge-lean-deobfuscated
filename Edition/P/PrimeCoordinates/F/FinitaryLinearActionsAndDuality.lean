/- Reading edition
Constructs finitary linear automorphisms of countably supported coordinates over a prime
field, their dual action, coordinate embeddings, and an involution exchanging vectors with
covectors.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
import P.PrimeCoordinates.E.ExtendingEndomorphismsAndDualFrames
import P.PrimeCoordinates.T.TripleTransitivityOnProjectiveLine

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable (p : ℕ) [Fact p.Prime]
abbrev CoordSpace := ℕ →₀ ZMod p
abbrev CoordDual := Module.Dual (ZMod p) (CoordSpace p)
def e (n : ℕ) : CoordSpace p := Finsupp.single n 1
def coordForm2 (n : ℕ) : CoordDual p := Finsupp.lapply n
theorem eventually_fix_basis_mul {g h : CoordSpace p ≃ₗ[ZMod p] CoordSpace p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem eventually_fix_basis_inv {g : CoordSpace p ≃ₗ[ZMod p] CoordSpace p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
def finitaryGL : Subgroup (CoordSpace p ≃ₗ[ZMod p] CoordSpace p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := eventually_fix_basis_mul p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := eventually_fix_basis_inv p
def IsAdmissibleForm (φ : CoordDual p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev dualAction (g : finitaryGL p) (φ : CoordDual p) : CoordDual p := φ ∘ₗ g.1.symm.toLinearMap
def projectiveVector : OnePoint (ZMod p) → CoordSpace p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def projectiveForm2 : OnePoint (ZMod p) → CoordDual p
  | OnePoint.infty => coordForm2 p 0
  | (s : ZMod p) => s • coordForm2 p 0 - coordForm2 p 1

private theorem ext_basis2 {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : CoordSpace p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem finitaryGL.eq_of_agree_on_coordinate_basis {g h : finitaryGL p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (AuxiliaryTheory.PrimeCoordinates.ext_basis2 H))

private theorem coordForm_apply (n : ℕ) (v : CoordSpace p) : coordForm2 p n v = v n := rfl

private theorem dualAction_apply (g : finitaryGL p) (φ : CoordDual p) (v : CoordSpace p) : dualAction g φ v = φ (g.1.symm v) := rfl

private theorem dualAction_eq_iff {g : finitaryGL p} {φ ψ : CoordDual p} : dualAction g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [dualAction_apply, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [dualAction_apply, ← h, LinearEquiv.apply_symm_apply]

private theorem dualAction_eq_of_basis {g : finitaryGL p} {φ ψ : CoordDual p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    dualAction g φ = ψ :=
  dualAction_eq_iff.2 (LinearMap.congr_fun (ext_basis2 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem dualAction_mul (g h : finitaryGL p) (φ : CoordDual p) : dualAction (g * h) φ = dualAction g (dualAction h φ) := rfl

private theorem eventually_coord_eq_zero (v : CoordSpace p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem e_ne_zero2 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem coordForm_e (i j : ℕ) : coordForm2 p i (e p j) = if i = j then 1 else 0 := by
  simp [coordForm2, e, Finsupp.single_apply, eq_comm]
theorem admissible_coordForm (n : ℕ) : IsAdmissibleForm p (coordForm2 p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem IsAdmissibleForm.dualAction {φ : CoordDual p} (h : IsAdmissibleForm p φ) (g : finitaryGL p) :
    IsAdmissibleForm p (dualAction g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (dualAction_eq_iff.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, eventually_fix_basis_inv p g.2] with n h₁ h₂
  rw [dualAction_apply, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem IsAdmissibleForm.smul {φ : CoordDual p} (h : IsAdmissibleForm p φ) {c : ZMod p} (hc : c ≠ 0) : IsAdmissibleForm p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def planeInclusion : (Fin 2 → ZMod p) →ₗ[ZMod p] CoordSpace p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def planeProjection : CoordSpace p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![coordForm2 p 1, coordForm2 p 0]

private theorem planeInclusion_apply (x : Fin 2 → ZMod p) : planeInclusion x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem planeProjection_inclusion (x : Fin 2 → ZMod p) : planeProjection (planeInclusion x) = x := by
  ext i
  fin_cases i <;> simp [planeProjection, planeInclusion_apply]

private theorem planeProjection_e_of_two_le {n : ℕ} (hn : 2 ≤ n) : planeProjection (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [planeProjection] <;> omega

private theorem coordForm_inclusion_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : coordForm2 p n (planeInclusion x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [planeInclusion_apply, h₀, h₁]

private theorem projectiveVector_eq_inclusion_rep (s : OnePoint (ZMod p)) : projectiveVector s =
    planeInclusion (ProjectiveLineAction.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [planeInclusion_apply]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [planeInclusion_apply]

private theorem projectiveForm_eq_wedge (s : OnePoint (ZMod p)) (v : CoordSpace p) :
    projectiveForm2 s v = ProjectiveLineAction.wedge2 (ProjectiveLineAction.rep s) (planeProjection v) := by
  induction s using OnePoint.rec
  · change coordForm2 p 0 v = _
    simp [planeProjection, ProjectiveLineAction.wedge2]
  · rename_i s
    change (s • coordForm2 p 0 - coordForm2 p 1) v = _
    simp [planeProjection, ProjectiveLineAction.wedge2]

private theorem projective_incidence_aux {s t : OnePoint (ZMod p)} : projectiveForm2 s (projectiveVector t) = 0 ↔ s = t := by
  rw [projectiveForm_eq_wedge, projectiveVector_eq_inclusion_rep, planeProjection_inclusion, ProjectiveLineAction.cross_rep_eq_zero_iff]

private theorem exists_other_projective_point (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem projectiveVector_ne_zero (s : OnePoint (ZMod p)) : projectiveVector s ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_other_projective_point s
  exact fun h => ht (projective_incidence_aux.1 (by rw [h, map_zero]))
theorem admissible_projectiveForm (s : OnePoint (ZMod p)) : IsAdmissibleForm p (projectiveForm2 s) := by
  obtain ⟨t, ht⟩ := exists_other_projective_point s
  refine ⟨fun h => ht (projective_incidence_aux.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [projectiveForm_eq_wedge, planeProjection_e_of_two_le hn, ProjectiveLineAction.wedge2]
theorem projectiveForm_vector_eq_zero_iff {s t : OnePoint (ZMod p)} : projectiveForm2 s (projectiveVector t) = 0 ↔
    s = t := projective_incidence_aux
theorem finitaryGL.eventually_fix_coordForm (g : finitaryGL p) : ∀ᶠ n in atTop, dualAction g (coordForm2 p n) = coordForm2 p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => eventually_coord_eq_zero _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn hSizeCeilingEq
  refine dualAction_eq_of_basis fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [coordForm_apply, hn i (Finset.mem_range.2 hi), coordForm_e, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem finitaryGL.exists_finitary_swap_of_dual_families {n : ℕ} (v w : Fin n → CoordSpace p) (φ ψ : Fin n → CoordDual p)
    (hφ : ∀ i, IsAdmissibleForm p (φ i)) (hψ : ∀ i, IsAdmissibleForm p (ψ i))
    (hPhiDual : ∀ i j, φ i (v j) = if i = j then 1 else 0) (hPsiDual : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (hPsiV : ∀ i j, ψ i (v j) = 0) :
    ∃ g : finitaryGL p, ∀ i, g.1 (v i) = w i ∧ AuxiliaryTheory.PrimeCoordinates.dualAction g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := ProjectiveLineAction.exists_linear_equiv_swap_dual_families v w φ ψ hPhiDual hPsiDual hφw hPsiV
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem finitaryGL.exists_partition_chain_coordinates {n : ℕ} (v : Fin n → CoordSpace p) (φ : Fin n →
    CoordDual p) (hφ : ∀ i, IsAdmissibleForm p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : finitaryGL p, ∀ i : Fin n, g.1 (e p i) = v i ∧ dualAction g (coordForm2 p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => eventually_coord_eq_zero (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have hKronecker : ∀ i j : Fin n, coordForm2 p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := finitaryGL.exists_finitary_swap_of_dual_families (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => coordForm2 p i) (fun i => coordForm2 p (N + i)) (fun i => admissible_coordForm _) (fun i => admissible_coordForm _)
    (fun i j => by simp [Fin.ext_iff]) hKronecker
    (fun i j => by rw [coordForm_e, ite_eq_right (by omega)]) (fun i j => by rw [coordForm_e, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := finitaryGL.exists_finitary_swap_of_dual_families (fun i : Fin n => e p (N + i)) v (fun i => coordForm2 p (N + i)) φ
    (fun i => admissible_coordForm _) hφ hKronecker h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [dualAction_mul, (hg₁ i).2, (hg₂ i).2]

private theorem exists_finite_support_dual (φ : CoordDual p) (N : ℕ) : ∃ ψ : CoordDual p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : CoordSpace p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v hWitness => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := ext_basis2 fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (hWitness n h)), ← hφ]

theorem exists_admissible_dual_forms {n : ℕ} (v : Fin n → CoordSpace p) (hWitness : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → CoordDual p, (∀ i, IsAdmissibleForm p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := ProjectiveLineAction.exists_dual_of_linearIndependent v hWitness
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_coord_eq_zero (v i))
  choose ψ hfin hψ using fun i => exists_finite_support_dual (φ i) N
  have hPsiDual2 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using hPsiDual2 i i, hfin i⟩, hPsiDual2⟩
theorem exists_dual_vectors {n : ℕ} (φ : Fin n → CoordDual p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → CoordSpace p, ∀ i j, φ i (v j) = if i = j then 1 else 0 :=
        ProjectiveLineAction.exists_vectors_dual_of_linearIndependent φ hφ
theorem finitaryGL.exists_lift_projective_triple {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : finitaryGL p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ dualAction g (coordForm2 p n) = coordForm2 p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (projectiveVector c) = r • projectiveVector (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ dualAction g (projectiveForm2 c) = r • projectiveForm2 (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := ProjectiveLineAction.exists_gl_map_three_points h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := ProjectiveLineAction.exists_extension_hom (planeProjection_inclusion (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + planeInclusion (γ.val.mulVec (planeProjection v) - planeProjection v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, planeProjection_e_of_two_le hn]
  have hpr : ∀ v, planeProjection (ρ A v) = γ.val.mulVec (planeProjection v) := fun v => by
    rw [hA, map_add, planeProjection_inclusion, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, dualAction_eq_iff.2 fun v => ?_⟩, fun c => ?_⟩
  · change coordForm2 p n (ρ A v) = _
    rw [hA, map_add, coordForm_inclusion_of_two_le hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := ProjectiveLineAction.exists_mulVec_rep_eq_smul γ c
  have hDetNeZero : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr hDetNeZero, dualAction_eq_iff.2 fun v => ?_⟩
  · change ρ A (projectiveVector c) = r • projectiveVector (γ • c)
    rw [hA, projectiveVector_eq_inclusion_rep, projectiveVector_eq_inclusion_rep, planeProjection_inclusion,
        map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * projectiveForm2 (γ • c) (ρ A v) = _
    have := ProjectiveLineAction.cross_mulVec γ.val (ProjectiveLineAction.rep c) (planeProjection v)
    rw [hγ, ProjectiveLineAction.cross_smul_left] at this
    rw [projectiveForm_eq_wedge, projectiveForm_eq_wedge, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ hDetNeZero]

theorem domLCongr_mem_finitaryGL (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ finitaryGL p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def ofFinitaryPerm (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : finitaryGL p := ⟨_, domLCongr_mem_finitaryGL σ h⟩
theorem eventually_swap_eq_self2 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def swapCoords (p : ℕ) [Fact p.Prime] (i j : ℕ) : finitaryGL p := ofFinitaryPerm (Equiv.swap i j) (eventually_swap_eq_self2 i j)
@[simp] theorem ofFinitaryPerm_e (σ h n) : (ofFinitaryPerm (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [ofFinitaryPerm, e]
@[simp] theorem dualAction_ofFinitaryPerm_coordForm (σ h n) : dualAction (ofFinitaryPerm (p :=
    p) σ h) (coordForm2 p n) = coordForm2 p (σ n) :=
  dualAction_eq_of_basis fun m => by simp

def embedVector (ι : ℕ ↪ ℕ) : CoordSpace p →ₗ[ZMod p] CoordSpace p := Finsupp.lmapDomain _ _ ι
def embedForm (ι : ℕ ↪ ℕ) (φ : CoordDual p) : CoordDual p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem succEmbedding_apply (n : ℕ) : succEmbedding n = n + 1 := rfl
private def restrictVector (ι : ℕ ↪ ℕ) : CoordSpace p →ₗ[ZMod p] CoordSpace p := Finsupp.lcomapDomain ι ι.injective

private theorem restrictVector_apply (ι : ℕ ↪ ℕ) (v : CoordSpace p) (n : ℕ) : restrictVector ι v n = v (ι n) := rfl

private theorem restrictVector_embedVector (ι : ℕ ↪ ℕ) (v : CoordSpace p) : restrictVector ι (embedVector ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem restrictVector_e_of_notMem_range (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : restrictVector ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem embedForm_apply (ι : ℕ ↪ ℕ) (φ : CoordDual p) (v : CoordSpace p) : embedForm ι φ v = φ (restrictVector ι v) := rfl

private theorem embedForm_e_of_notMem_range (ι : ℕ ↪ ℕ) (φ : CoordDual p) {n : ℕ} (h : n ∉ Set.range ι) : embedForm ι φ (e p n) = 0 := by
  rw [embedForm_apply, restrictVector_e_of_notMem_range ι h, map_zero]

private theorem embedVector_coord_of_notMem_range (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : CoordSpace p) :
    coordForm2 p n (embedVector ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem eventually_of_range_and_complement (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem embedVector_e (ι : ℕ ↪ ℕ) (n) : embedVector ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem embedForm_coordForm (ι : ℕ ↪ ℕ) (n) : embedForm ι (coordForm2 p n) = coordForm2 p (ι n) :=
  LinearMap.ext fun v => restrictVector_apply ι v n
@[simp] theorem embedForm_embedVector (ι : ℕ ↪ ℕ) (φ : CoordDual p) (v) : embedForm ι φ (embedVector ι v) = φ v := by
  rw [embedForm_apply, restrictVector_embedVector]
theorem map_injective2 (ι : ℕ ↪ ℕ) : Function.Injective (embedVector (p := p) ι) :=
  Function.LeftInverse.injective (restrictVector_embedVector ι)
theorem IsAdmissibleForm.embedForm {φ : CoordDual p} (h : IsAdmissibleForm p φ) (ι : ℕ ↪ ℕ) : IsAdmissibleForm p (embedForm ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), eventually_of_range_and_complement ι ?_ fun n hn =>
      embedForm_e_of_notMem_range ι φ hn⟩
  · rw [← embedForm_embedVector ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← embedVector_e, embedForm_embedVector, hn]
theorem exists_reindex_hom (ι : ℕ ↪ ℕ) : ∃ ρ : finitaryGL p →* finitaryGL p, ∀ g,
    (∀ v, (ρ g).1 (embedVector ι v) = embedVector ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := ProjectiveLineAction.exists_extension_hom (restrictVector_embedVector (p := p) ι)
  have hEquivariant : ∀ g v, ρ g (embedVector ι v) = embedVector ι (g v) := fun g v => by
    rw [hρ, restrictVector_embedVector, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, restrictVector_e_of_notMem_range ι hn]
  have hmem : ∀ g : finitaryGL p, ρ g.1 ∈ finitaryGL p := fun g => by
    refine eventually_of_range_and_complement ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← embedVector_e, hEquivariant, hn]
  exact ⟨(ρ.comp (finitaryGL p).subtype).codRestrict _ hmem, fun g => ⟨hEquivariant g.1, hout g.1⟩⟩
def reindexHom (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : finitaryGL p →* finitaryGL p := (exists_reindex_hom ι).choose
theorem reindexHom_embedVector (ι : ℕ ↪ ℕ) (g : finitaryGL p) (v) : (reindexHom p ι g).1 (embedVector ι v) = embedVector ι (g.1 v) :=
  ((exists_reindex_hom ι).choose_spec g).1 v
theorem reindexHom_e_of_notMem_range (ι : ℕ ↪ ℕ) (g : finitaryGL p) {n} (h : n ∉ Set.range ι) : (reindexHom p ι g).1 (e p n) = e p n :=
  ((exists_reindex_hom ι).choose_spec g).2 n h
theorem dualAction_reindexHom_embedForm (ι : ℕ ↪ ℕ) (g : finitaryGL p) (φ) : dualAction (reindexHom p ι g)
    (embedForm ι φ) = embedForm ι (dualAction g φ) := by
  refine dualAction_eq_of_basis fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← embedVector_e, reindexHom_embedVector, embedForm_embedVector, embedForm_embedVector, dualAction_apply,
        LinearEquiv.symm_apply_apply]
  · rw [reindexHom_e_of_notMem_range ι g h, embedForm_e_of_notMem_range ι _ h, embedForm_e_of_notMem_range ι _ h]
theorem reindexHom_fix_coordForm_off_range (ι : ℕ ↪ ℕ) (g : finitaryGL p) {n} (h : n ∉ Set.range ι) :
    dualAction (reindexHom p ι g) (coordForm2 p n) = coordForm2 p n := by
  refine dualAction_eq_of_basis fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← embedVector_e, reindexHom_embedVector, embedVector_coord_of_notMem_range ι h, embedVector_coord_of_notMem_range ι h]
  · rw [reindexHom_e_of_notMem_range ι g hm]
private theorem reindexHom_eq_of_basis {ι : ℕ ↪ ℕ} {g h : finitaryGL p} (h₁ : ∀ n, h.1 (e p (ι n)) = embedVector ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : reindexHom p ι g = h := by
  refine finitaryGL.eq_of_agree_on_coordinate_basis fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← embedVector_e, reindexHom_embedVector]
  · rw [h₂ n hn, reindexHom_e_of_notMem_range ι g hn]
theorem reindexHom_swapCoords (ι : ℕ ↪ ℕ) (i j) : reindexHom p ι (swapCoords p i j) = swapCoords p (ι i) (ι j) := by
  refine reindexHom_eq_of_basis (fun n => ?_) fun n hn => ?_
  · rw [swapCoords, swapCoords, ofFinitaryPerm_e, ofFinitaryPerm_e, embedVector_e, ι.injective.swap_apply]
  · rw [swapCoords, ofFinitaryPerm_e, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem notMem_range_succEmbedding {n : ℕ} : n ∉ Set.range succEmbedding ↔ n = 0 := by
  cases n <;> simp

private theorem embed_restrict_succ_of_coord_zero {v : CoordSpace p} (h : coordForm2 p 0 v =
    0) : embedVector succEmbedding (restrictVector succEmbedding v) = v := by
  ext n
  cases n with
  | zero => exact (embedVector_coord_of_notMem_range succEmbedding (notMem_range_succEmbedding.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (restrictVector_embedVector succEmbedding (restrictVector succEmbedding v)) n

theorem exists_reindex_succ_of_fix_first (g : finitaryGL p) (h : g.1 (e p 0) = e p 0) (h' :
    dualAction g (coordForm2 p 0) = coordForm2 p 0) :
    ∃ g', reindexHom p succEmbedding g' = g := by
  have h0 : ∀ v, coordForm2 p 0 (embedVector succEmbedding v) = 0 := embedVector_coord_of_notMem_range succEmbedding
      (notMem_range_succEmbedding.2 rfl)
  have hg : ∀ v, embedVector succEmbedding (restrictVector succEmbedding (g.1 (embedVector succEmbedding v))) =
      g.1 (embedVector succEmbedding v) := fun v =>
    embed_restrict_succ_of_coord_zero ((dualAction_eq_iff.1 h' _).trans (h0 v))
  have hg' : ∀ v, embedVector succEmbedding (restrictVector succEmbedding (g.1.symm (embedVector succEmbedding v))) =
      g.1.symm (embedVector succEmbedding v) := fun v =>
    embed_restrict_succ_of_coord_zero ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : CoordSpace p ≃ₗ[ZMod p] CoordSpace p := LinearEquiv.ofLinearMap (restrictVector succEmbedding ∘ₗ
      g.1.toLinearMap ∘ₗ embedVector succEmbedding)
    (restrictVector succEmbedding ∘ₗ g.1.symm.toLinearMap ∘ₗ embedVector succEmbedding)
    (LinearMap.ext fun v => by simp [hg', restrictVector_embedVector]) (LinearMap.ext fun v => by simp [hg, restrictVector_embedVector])
  have hA : ∀ v, embedVector succEmbedding (A v) = g.1 (embedVector succEmbedding v) := hg
  refine ⟨⟨A, ?_⟩, reindexHom_eq_of_basis (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact map_injective2 succEmbedding (by rw [hA, embedVector_e, succEmbedding_apply, hn])
  · rw [← embedVector_e, ← hA]
  · rw [notMem_range_succEmbedding.1 hn, h]

private theorem exists_finite_perm_extension (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, eventually_swap_eq_self2 (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem perm_tail_outside_or_in_image_tail {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem perm_eq_embedVector_of_support_lt {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n,
    σ i = ι i) {v : CoordSpace p}
    (hWitness : ∀ m ≥ n, v m = 0) : (ofFinitaryPerm σ hfin).1 v = embedVector ι v := by
  have h : (ofFinitaryPerm (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    ext_basis2 fun m => (ofFinitaryPerm_e σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (hWitness m hnm)

theorem exists_eventually_reindex_sequence (ι : ℕ ↪ ℕ) : ∃ c : ℕ → finitaryGL p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = embedVector ι v) ∧
    (∀ φ, IsAdmissibleForm p φ → ∀ᶠ n in atTop, dualAction (c n) φ = embedForm ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = reindexHom p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ dualAction (c n) (coordForm2 p (f n)) = coordForm2 p m := by
  choose σ hfin hσ using exists_finite_perm_extension ι
  refine ⟨fun n => ofFinitaryPerm (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (eventually_coord_eq_zero v)] with n hn
    exact perm_eq_embedVector_of_support_lt (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine dualAction_eq_of_basis fun k => ?_
    rw [ofFinitaryPerm_e]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← embedVector_e, embedForm_embedVector]
    rcases perm_tail_outside_or_in_image_tail (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [embedForm_e_of_notMem_range ι φ h, hn k hk]
    · rw [h, ← embedVector_e, embedForm_embedVector, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (eventually_coord_eq_zero _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn hSizeCeilingEq
    rw [mul_inv_eq_iff_eq_mul]
    refine finitaryGL.eq_of_agree_on_coordinate_basis fun k => ?_
    change (ofFinitaryPerm (σ n) (hfin n)).1 (g.1 (e p k)) = (reindexHom p ι g).1 ((ofFinitaryPerm (σ n) (hfin n)).1 (e p k))
    rw [ofFinitaryPerm_e]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← embedVector_e, reindexHom_embedVector]
      rcases lt_or_ge k N with hk2 | hk2
      · exact perm_eq_embedVector_of_support_lt (hfin n) (hσ n) (hn k (Finset.mem_range.2 hk2))
      · rw [hN k hk2, ofFinitaryPerm_e, embedVector_e, hσ n k hk]
    rw [hN k (hSizeCeilingEq.trans hk), ofFinitaryPerm_e]
    rcases perm_tail_outside_or_in_image_tail (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [reindexHom_e_of_notMem_range ι g h]
    · rw [h, ← embedVector_e, reindexHom_embedVector, hN j (hSizeCeilingEq.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def vectorToForm (u : CoordSpace p) : CoordDual p := Finsupp.linearCombination (ZMod p) u

private theorem vectorToForm_e_apply (u : CoordSpace p) (n : ℕ) : vectorToForm u (e p n) = u n := by simp [vectorToForm, e]

private theorem vectorToForm_injective : Function.Injective (vectorToForm (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← vectorToForm_e_apply, h, vectorToForm_e_apply]

private theorem vectorToForm_zero : vectorToForm (0 : CoordSpace p) = 0 := ext_basis2 fun n => vectorToForm_e_apply 0 n

private theorem exists_vector_of_eventually_zero {φ : CoordDual p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, vectorToForm u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, ext_basis2 fun n => vectorToForm_e_apply _ n⟩

theorem exists_vector_if_admissible (φ : CoordDual p) : ∃ u : CoordSpace p, IsAdmissibleForm p φ → vectorToForm u = φ := by
  by_cases h : IsAdmissibleForm p φ
  · exact (exists_vector_of_eventually_zero h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def formToVector (φ : CoordDual p) : CoordSpace p := (exists_vector_if_admissible φ).choose
theorem vectorToForm_formToVector {φ : CoordDual p} (h : IsAdmissibleForm p φ) : vectorToForm (formToVector φ) = φ :=
    (exists_vector_if_admissible φ).choose_spec h
theorem admissible_vectorToForm {u : CoordSpace p} (h : u ≠ 0) : IsAdmissibleForm p (vectorToForm u) :=
  ⟨fun h₀ => h (vectorToForm_injective (h₀.trans vectorToForm_zero.symm)),
    (eventually_coord_eq_zero u).mono fun n hn => (vectorToForm_e_apply u n).trans hn⟩
theorem formToVector_vectorToForm {u : CoordSpace p} (h : u ≠ 0) : formToVector (vectorToForm u) = u :=
  vectorToForm_injective (vectorToForm_formToVector (admissible_vectorToForm h))
theorem formToVector_ne_zero {φ : CoordDual p} (h : IsAdmissibleForm p φ) : formToVector φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← vectorToForm_formToVector h, h₀, vectorToForm_zero])
theorem vectorToForm_add (u v : CoordSpace p) : vectorToForm (u + v) = vectorToForm u + vectorToForm v :=
  ext_basis2 fun n => by simp [vectorToForm_e_apply]
theorem vectorToForm_smul (c : ZMod p) (u : CoordSpace p) : vectorToForm (c • u) = c • vectorToForm u :=
  ext_basis2 fun n => by simp [vectorToForm_e_apply]
@[simp] theorem vectorToForm_e (n) : vectorToForm (e p n) = coordForm2 p n :=
  ext_basis2 fun m => by rw [vectorToForm_e_apply, ← coordForm_apply, coordForm_e, coordForm_e, if_congr eq_comm rfl rfl]

private def vectorToFormLinear : CoordSpace p →ₗ[ZMod p] CoordDual p where
  toFun := vectorToForm
  map_add' := vectorToForm_add
  map_smul' := vectorToForm_smul

theorem vectorToForm_symm (u v : CoordSpace p) : vectorToForm u v = vectorToForm v u := by
  have h : vectorToFormLinear.flip v = vectorToForm v := ext_basis2 fun n => by
    change vectorToForm (e p n) v = _
    rw [vectorToForm_e, vectorToForm_e_apply, coordForm_apply]
  exact LinearMap.congr_fun h u
@[simp] theorem formToVector_coordForm (n) : formToVector (coordForm2 p n) = e p n := by
  rw [← vectorToForm_e, formToVector_vectorToForm (e_ne_zero2 n)]
theorem vectorToForm_embedVector (ι : ℕ ↪ ℕ) (u : CoordSpace p) : vectorToForm (embedVector ι u) = embedForm ι (vectorToForm u) := by
  refine ext_basis2 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [vectorToForm_e_apply, ← restrictVector_apply, restrictVector_embedVector, ← embedVector_e,
        embedForm_embedVector, vectorToForm_e_apply]
  · rw [vectorToForm_e_apply, embedForm_e_of_notMem_range ι _ h, ← coordForm_apply, embedVector_coord_of_notMem_range ι h]

private theorem exists_linear_dual_action (g : finitaryGL p) :
    ∃ T : CoordSpace p →ₗ[ZMod p] CoordSpace p, ∀ v, vectorToForm (T v) = dualAction g (vectorToForm v) := by
  choose t ht using fun n => exists_vector_of_eventually_zero ((admissible_coordForm (p := p) n).dualAction g).2
  have h : vectorToFormLinear ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ vectorToFormLinear :=
    ext_basis2 fun n => by
      change vectorToForm (Finsupp.linearCombination (ZMod p) t (e p n)) = dualAction g (vectorToForm (e p n))
      rw [vectorToForm_e, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem exists_prime_weights_pairing_lower : ∃ τ : finitaryGL p →* finitaryGL p, ∀ g u, dualAction (τ g)
    (vectorToForm u) = vectorToForm (g.1 u) := by
  choose T hT using exists_linear_dual_action (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    vectorToForm_injective (by rw [hT, hT, hT, dualAction_mul])
  have hTOne : ∀ v, T 1 v = v := fun v => vectorToForm_injective (hT 1 v)
  let E : finitaryGL p → (CoordSpace p ≃ₗ[ZMod p] CoordSpace p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact hTOne v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact hTOne v))
  have hmem : ∀ g, E g ∈ finitaryGL p := fun g => by
    filter_upwards [finitaryGL.eventually_fix_coordForm g] with n hn
    exact vectorToForm_injective ((hT g _).trans (by rw [vectorToForm_e, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => dualAction_eq_iff.2 fun v => ?_⟩
  change vectorToForm (g.1 u) (T g v) = vectorToForm u v
  rw [vectorToForm_symm, hT, dualAction_apply, LinearEquiv.symm_apply_apply, vectorToForm_symm]
def tau2 (p : ℕ) [Fact p.Prime] : finitaryGL p →* finitaryGL p := exists_prime_weights_pairing_lower.choose
theorem dualAction_tau_vectorToForm (g : finitaryGL p) (u) : dualAction (tau2 p g) (vectorToForm u) =
    vectorToForm (g.1 u) := exists_prime_weights_pairing_lower.choose_spec g u

private theorem vectorToForm_tau_apply (g : finitaryGL p) (v : CoordSpace p) : vectorToForm ((tau2 p g).1 v) =
    dualAction g (vectorToForm v) := by
  refine (dualAction_eq_iff.2 fun u => ?_).symm
  rw [vectorToForm_symm, dualAction_eq_iff.1 (dualAction_tau_vectorToForm g u), vectorToForm_symm]

private theorem ext_of_basis {g h : finitaryGL p} (H : ∀ n, dualAction g (coordForm2 p n) = vectorToForm (h.1 (e p n))) : tau2 p g = h :=
  finitaryGL.eq_of_agree_on_coordinate_basis fun n => vectorToForm_injective (by rw [vectorToForm_tau_apply, vectorToForm_e, H])

theorem tau_tau (g : finitaryGL p) : tau2 p (tau2 p g) = g := ext_of_basis fun n => by rw [← vectorToForm_e, dualAction_tau_vectorToForm]
theorem tau_apply_formToVector (g : finitaryGL p) {φ} (h : IsAdmissibleForm p φ) : (tau2 p g).1 (formToVector φ) =
    formToVector (dualAction g φ) :=
  vectorToForm_injective (by rw [vectorToForm_tau_apply, vectorToForm_formToVector h, vectorToForm_formToVector (h.dualAction g)])
theorem tau_reindexHom (ι : ℕ ↪ ℕ) (g : finitaryGL p) : tau2 p (reindexHom p ι g) = reindexHom p ι (tau2 p g) := by
  refine ext_of_basis fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← embedVector_e, reindexHom_embedVector, vectorToForm_embedVector, vectorToForm_tau_apply, vectorToForm_e,
        ← dualAction_reindexHom_embedForm, embedForm_coordForm]
  · rw [reindexHom_fix_coordForm_off_range ι g h, reindexHom_e_of_notMem_range ι _ h, vectorToForm_e]

end AuxiliaryTheory.PrimeCoordinates
