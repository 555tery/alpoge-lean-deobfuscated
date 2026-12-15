/- Reading edition
Proves the generic minor reduction, combining the given polynomial and determinant
hypotheses with a p-derivation and chart data to establish the good-point statement.
-/

module
public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open DifferentialReductionData

theorem generic_minor_reduction : GenericMinorReduction := by
  intro hΨ hDet3 p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ 𝒟 μ ε δ₀ δ hDeltaMem2 ϖ y t e β
    ⟨ω, hω⟩ h₀ hs hε he hdiff
  obtain ⟨Ψ, hExact, hForms⟩ := hΨ p g n n' ι B S R K 𝒟
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin g → (L → A) →ₗ[A] A, ∀ b x, Λ b x = ∑ l, x l * e (Ψ b (ω l)) :=
    ⟨fun b =>
      { toFun := fun x => ∑ l, x l * e (Ψ b (ω l))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have hVal2 : ∀ b η, Λ b (μ.evalForm2 y η) = e (Ψ b η) := by
    intro b η
    conv_rhs => rw [hω η, map_sum, map_sum]
    simp [hΛ, FormData.evalForm2, Algebra.smul_def, he]
  have hu : ∀ a b, Λ b (μ.evalForm2 y (hDeltaMem2 a) + ∑ s, t s • μ.evalForm2 y (ϖ s a)) =
      if a = b then y ε else 0 := by
    intro a b
    simp [map_sum, hVal2, hForms _ _ _ h₀, hForms _ _ _ (hs _), he, apply_ite y]
  have hd : ∀ b j, Λ b (μ.evalForm2 y (𝒟.derivVector (μ.func (β j)))) = 0 := by
    intro b j
    rw [hVal2, hExact, map_zero]
  have hli : LinearIndependent A (Sum.elim
      (fun a => μ.evalForm2 y (hDeltaMem2 a) + ∑ s, t s • μ.evalForm2 y (ϖ s a))
      fun j => μ.evalForm2 y (𝒟.derivVector (μ.func (β j)))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hl : ∀ a, c (.inl a) = 0 := fun b => by
      have h := congrArg (Λ b) hc
      rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at h
      simp only [Sum.elim_inl, Sum.elim_inr, map_smul, hu, hd, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero,
        map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hε
    have hr := Fintype.linearIndependent_iff.mp hdiff (fun j => c (.inr j))
      (by simpa [Fintype.sum_sum_type, hl] using hc)
    rintro (a | j)
    exacts [hl a, hr j]
  obtain ⟨γ, hγ⟩ := hDet3 A (Fin g ⊕ Fin r) L _ hli
  exact ⟨γ, by rwa [FormData.eval_polynomial]⟩

end ArithmeticCore.AbelianHeights2.SlotRelation
