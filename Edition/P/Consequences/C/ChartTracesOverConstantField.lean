/- Reading edition
Shows chart membership is preserved by algebra maps, that Galois-fixed elements of an
algebraic closure are rational, and that sums of a point over all embeddings descend to
the base field with matching log forms.
-/

module
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FormCombinationDescent
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem inChart_map {ω : importedLogForms ρ} {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (f : L →ₐ[k] L') {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.InChart2 o x) :
    ω.InChart2 o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [← comp_aeval_apply, h.2.2 i, map_zero]⟩

theorem mem_range_of_galois_fixed {C : Type} [Field C] [CharZero C] {z : AlgebraicClosure C}
    (h : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C, τ z = z) :
    z ∈ (algebraMap C (AlgebraicClosure C)).range := by
  haveI : IsGalois C (AlgebraicClosure C) := {}
  have := (InfiniteGalois.mem_bot_iff_fixed z).mpr h
  rwa [IntermediateField.mem_bot] at this

theorem exists_trace_point [CharZero k] (hρ : Homogeneous2 ρ) {ω : importedLogForms ρ} (G : ω.importedGroupLaw) {C C₁ : Type}
    [Field C] [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    (P : G.RationalPoint2 C₁) : ∃ Q : G.RationalPoint2 C, G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) Q =
      ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P := by
  classical
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  set S := ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P with hS
  have hfix : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C,
      G.map hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) S = S := fun τ => by
    let e : (C₁ →ₐ[C] AlgebraicClosure C) ≃ (C₁ →ₐ[C] AlgebraicClosure C) :=
      { toFun := fun σ => (τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        invFun := fun σ => (τ.symm : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        left_inv := fun σ => AlgHom.ext fun c => by simp
        right_inv := fun σ => AlgHom.ext fun c => by simp }
    rw [hS, map_sum]
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    rw [G.map_map2 hρ]
    rfl
  obtain ⟨o', z, hz, hSizeAux5⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ (S : ω.RationalPoint2 (AlgebraicClosure C))
  have hFixed37 : ∀ l (τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C), τ (z l) = z l := fun l τ => by
    have h1 := G.map_has_coords hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) hSizeAux5
    rw [hfix τ] at h1
    obtain ⟨u, -, hu⟩ := hSizeAux5.exists_finite_approx_smul h1
    have hu1 : u = 1 := by
      have := congrFun hu o'
      simp only [AlgHom.coe_restrictScalars', AlgEquiv.coe_algHom, Pi.smul_apply, smul_eq_mul, hz.2.1,
        map_one, mul_one] at this
      exact this.symm
    have := congrFun hu l
    simpa [hu1] using this
  have hmem : S ∈ (G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C))).range := by
    rw [G.mem_range_map_iff_coords_mem hρ _ hSizeAux5 hz.2.1]
    intro l
    obtain ⟨c, hc⟩ := mem_range_of_galois_fixed (hFixed37 l)
    exact ⟨c, hc⟩
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, hQ⟩

theorem exists_descended_point [CharZero k] (hρ : Homogeneous2 ρ) {ω : importedLogForms ρ} (G : ω.importedGroupLaw)
    {C C₁ : Type} [Field C]
    [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    {o : Fin (r + 1)} {x : Fin (r + 1) → C₁} (hx : ω.InChart2 o x) :
    ∃ (s : Finset (C₁ →ₐ[C] AlgebraicClosure C)) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < s.card ∧
      ω.InChart2 o' y ∧ ∀ (D : Derivation k (AlgebraicClosure C) (AlgebraicClosure C)) a,
        ω.value2 a o' (fun l => algebraMap C (AlgebraicClosure C) (y l)) D =
          ∑ σ ∈ s, ω.value2 a o (fun l => σ (x l)) D := by
  classical
  obtain ⟨P, hP⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hx.2.2 ⟨o,
      hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := exists_trace_point hρ G (C := C) (P : G.RationalPoint2 C₁)
  obtain ⟨o', y, hy, hQLe8⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ (Q : ω.RationalPoint2 C)
  haveI : Nonempty (C₁ →ₐ[C] AlgebraicClosure C) := ⟨IsAlgClosed.lift⟩
  refine ⟨Finset.univ, o', y, Finset.univ_nonempty.card_pos, hy, fun D a => ?_⟩
  have hQ' := G.map_has_coords hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) hQLe8
  refine (G.sum_term_eq_triple_form hρ a D hQ' (inChart_map _ hy)).symm.trans ?_
  rw [hQ, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact G.sum_term_eq_triple_form hρ a D (G.map_has_coords hρ (σ.restrictScalars k) hP) (inChart_map (σ.restrictScalars k) hx)

end ArithmeticResults.LogCotangent2.FormCombinationDescent
