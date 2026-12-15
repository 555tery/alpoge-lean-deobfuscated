/- Reading edition
Proves invariance under changes of spanning pairs and constructs admissible vector and
dual frames realized by finitary linear automorphisms over the prime field.
-/

module

public import P.PrimeCoordinates.F.FinitaryLinearActionsAndDuality

@[expose] public section

open Filter
namespace AuxiliaryTheory.PrimeCoordinates.FrameGeometry

section SpanningPairInvariance
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (shearMatrix : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale shearMatrix

theorem pair_eq_of_left_linear_combination {u v : V} (hu : u ∈ P) (hWitness : v ∈ P) (h : LinearIndependent k ![u,
    v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := shearMatrix _ (P.smul_mem a hu) _ (P.smul_mem b hWitness) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem pair_eq_of_invertible_change_ne_zero {u v : V} (hu : u ∈ P) (hWitness : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← pair_eq_of_left_linear_combination symm scale shearMatrix hu hWitness h ha b, symm _ v, symm, e]
  exact pair_eq_of_left_linear_combination symm scale shearMatrix hWitness (P.add_mem (P.smul_mem a hu) (P.smul_mem b hWitness)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem pair_eq_of_span_eq {u v u' v' : V} (hu : u ∈ P) (hWitness : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a' * a + b' * c) (t := a' * b + b' * d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c' * a + d' * c) (t := c' * b + d' * d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det : a * d ≠ b * c := fun e => one_ne_zero (α := k) (by
    linear_combination (a' * d' - b' * c') * e - (c' * b + d' * d) * h₁ - h₄ + (c' * a + d' * c) * h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb : b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      pair_eq_of_invertible_change_ne_zero symm scale shearMatrix hWitness hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [pair_eq_of_invertible_change_ne_zero symm scale shearMatrix hu hWitness h ha det]
end SpanningPairInvariance

variable {p : ℕ} [Fact p.Prime] {u v : CoordSpace p} {φ ψ : CoordDual p}

structure Frame2 (u v : CoordSpace p) (φ ψ : CoordDual p) : Prop where
  integrableShift : IsAdmissibleForm p φ
  integrablePt : IsAdmissibleForm p ψ
  hPhiUNeZero : φ u ≠ 0
  hPsiVNeZero : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem Frame2.symm (h : Frame2 u v φ ψ) : Frame2 v u ψ φ := ⟨h.integrablePt, h.integrableShift, h.hPsiVNeZero,
    h.hPhiUNeZero, h.eq₂, h.eq₁⟩

theorem frameMatrix_coord {i j : ℕ} (h : i ≠ j) : Frame2 (e p i) (e p j) (coordForm2 p i) (coordForm2 p j) :=
  ⟨admissible_coordForm i, admissible_coordForm j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem frameMatrix_projective {s t : OnePoint (ZMod p)} (h : s ≠ t) : Frame2 (projectiveVector s)
    (projectiveVector t) (projectiveForm2 t) (projectiveForm2 s) :=
  ⟨admissible_projectiveForm t, admissible_projectiveForm s, mt projectiveForm_vector_eq_zero_iff.1 h.symm,
      mt projectiveForm_vector_eq_zero_iff.1 h, projectiveForm_vector_eq_zero_iff.2 rfl,
    projectiveForm_vector_eq_zero_iff.2 rfl⟩

theorem span_pair_eq_add_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem span_projectiveVector_infty (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {projectiveVector c, projectiveVector OnePoint.infty} :=
  span_pair_eq_add_smul _ _ c

theorem span_projectiveForm_infty (c : ZMod p) :
    Submodule.span (ZMod p) {coordForm2 p 0, coordForm2 p 1} = Submodule.span (ZMod p) {projectiveForm2 OnePoint.infty,
        projectiveForm2 c} := by
  have e : projectiveForm2 c = -(coordForm2 p 1 + -c • coordForm2 p 0) := by
    change c • coordForm2 p 0 - coordForm2 p 1 = _
    module
  rw [Set.pair_comm, span_pair_eq_add_smul _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem Frame2.exists_finitaryGL_of_normalized (h : Frame2 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : finitaryGL p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ dualAction g (coordForm2 p 0) = φ ∧ dualAction g (coordForm2 p 1) = ψ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_partition_chain_coordinates ![u, v] ![φ, ψ] (Fin.forall_fin_two.2
      ⟨h.integrableShift, h.integrablePt⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem exists_normalized_frame_forms (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, Frame2 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := exists_admissible_dual_forms _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem exists_normalized_frame_vectors (hφ : IsAdmissibleForm p φ) (hψ : IsAdmissibleForm p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, Frame2 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := exists_dual_vectors _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem linearIndependent_of_separating_form {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem Frame2.linear_independent_of_cover (h : Frame2 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  linearIndependent_of_separating_form φ h.hPhiUNeZero (fun e => h.hPsiVNeZero (by simp [e])) h.eq₁

theorem Frame2.indep' (h : Frame2 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  linearIndependent_of_separating_form (LinearMap.applyₗ u) h.hPhiUNeZero h.integrablePt.1 h.eq₂

theorem exists_frame_second_form (hφ : IsAdmissibleForm p φ) (hu : φ u ≠ 0) (hWitness : v ≠ 0) (h : φ v = 0) : ∃ ψ, Frame2 u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := exists_normalized_frame_forms (linearIndependent_of_separating_form φ hu hWitness h)
  exact ⟨ψ, hφ, fr.integrablePt, hu, fr.hPsiVNeZero, h, fr.eq₂⟩

theorem exists_frame_second_vector (hφ : IsAdmissibleForm p φ) (hu : φ u ≠ 0) (hψ : IsAdmissibleForm p ψ) (h : ψ u = 0) :
    ∃ v, Frame2 u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := exists_normalized_frame_vectors hφ hψ (linearIndependent_of_separating_form (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.hPsiVNeZero, fr.eq₁, h⟩

theorem exists_frame_of_eval_ne_zero (hφ : IsAdmissibleForm p φ) (hu : φ u ≠ 0) : ∃ v ψ, Frame2 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_frame_second_form hφ hu (e_ne_zero2 n) hn⟩

theorem exists_eval_ne_zero_of_admissible (hφ : IsAdmissibleForm p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem exists_frame_of_vector_ne_zero (hu : u ≠ 0) : ∃ v φ ψ, Frame2 u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_frame_of_eval_ne_zero (u := u) (admissible_coordForm n) hn
  exact ⟨v, _, ψ, h⟩

theorem exists_frame_of_admissible_form (hφ : IsAdmissibleForm p φ) : ∃ u v ψ, Frame2 u v φ ψ :=
  (exists_eval_ne_zero_of_admissible hφ).imp fun _ hu => exists_frame_of_eval_ne_zero hφ hu

theorem exists_frame_of_mem_ker (hφ : IsAdmissibleForm p φ) (hWitness : v ≠ 0) (h : φ v = 0) : ∃ u ψ, Frame2 u v φ ψ :=
  (exists_eval_ne_zero_of_admissible hφ).imp fun _ hu => exists_frame_second_form hφ hu hWitness h

def finitelySupportedDual (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (CoordDual p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem exists_doubling_element {χ : CoordDual p} (hχ : χ = 0 ∨ IsAdmissibleForm p χ) (hψ : IsAdmissibleForm p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', IsAdmissibleForm p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn hWitness hNormPres
  have ne : (ψ + coordForm2 p n) v ≠ 0 := by rwa [LinearMap.add_apply, coordForm2, Finsupp.lapply_apply, hWitness, add_zero]
  exact ⟨hn, ψ + coordForm2 p n, ⟨fun e => ne (by simp [e]), (finitelySupportedDual p).add_mem hψ.2 (admissible_coordForm n).2⟩, ne,
    by simp [hNormPres]⟩

end AuxiliaryTheory.PrimeCoordinates.FrameGeometry
