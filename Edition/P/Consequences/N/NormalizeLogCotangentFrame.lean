/- Reading edition
Constructs a derivation frame whose evaluations against selected logarithmic forms give
the identity matrix, using linearity of form evaluation.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace DeriveBoundedFrameExistence
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : importedLogForms ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem derivation_sum_apply {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem value_sum_smul_derivation {n : ℕ} (a : Fin ω.g) (c : Fin n → K) (D : Fin n → Derivation k K K) :
    ω.value2 a o ξ ⇑(∑ s, c s • D s) = ∑ s, c s * ω.value2 a o ξ ⇑(D s) := by
  simp only [importedLogForms.value2, derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring

theorem exists_normalized_frame (Φ₀ : ω.GenericFrame o ξ) :
    ∃ (Φ : ω.GenericFrame o ξ) (a : Fin Φ.n → Fin ω.g), ∀ i j, Φ.e i (a j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨m, e', σ, hmem, hKronecker, hrep⟩ := FieldDerivations.exists_coordinate_basis (Submodule.span k (Set.range Φ₀.e))
  choose β hβ using fun s => (Submodule.mem_span_range_iff_exists_fun k).mp (hmem s)
  have hγ : ∀ i j, ∑ s, Φ₀.e i (σ s) * β s j = if i = j then 1 else 0 := by
    intro i j
    have hi := hrep (Φ₀.e i) (Submodule.subset_span ⟨i, rfl⟩)
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp Φ₀.independent
      (fun j => ∑ s, Φ₀.e i (σ s) * β s j - if i = j then 1 else 0) ?_ j)
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_eq_zero]
    conv_rhs => rw [hi]
    simp only [← hβ, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  obtain ⟨D', hD'⟩ : ∃ D' : Fin m → Derivation k K K, ∀ s, D' s = ∑ i, algebraMap k K (β s i) • Φ₀.D i :=
    ⟨_, fun _ => rfl⟩
  have hVal2 : ∀ s a, ω.value2 a o ξ (D' s) = algebraMap k K (e' s a) := by
    intro s a
    have h1 : e' s a = ∑ i, β s i * Φ₀.e i a := by
      rw [← hβ s]
      simp [Finset.sum_apply]
    rw [hD', value_sum_smul_derivation, h1]
    simp [Φ₀.coeffEq]
  have hli : LinearIndependent K D' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have h := congrArg (fun D : Derivation k K K => ω.value2 (σ t) o ξ D) hc
    simp only [value_sum_smul_derivation, hVal2, hKronecker] at h
    simpa [importedLogForms.value2] using h
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span K (Set.range D') := by
    rw [← Φ₀.D.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : Φ₀.D i = ∑ s, algebraMap k K (Φ₀.e i (σ s)) • D' s := by
      simp only [hD', Finset.smul_sum, smul_smul, ← map_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← map_sum, hγ]
      simp [apply_ite (algebraMap k K), ite_smul]
    rw [h]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨⟨Φ₀.inChart, Φ₀.adjoin, m, Module.Basis.mk hli homogeneous_eq_span_variable_pow, e', ?_, ?_, ?_⟩, σ, hKronecker⟩
  · refine Fintype.linearIndependent_iff.mpr fun c hc t => ?_
    have h := congrFun hc (σ t)
    simpa [Finset.sum_apply, hKronecker] using h
  · intro s a
    simpa using hVal2 s a
  · intro b hb s l
    simp only [Module.Basis.mk_apply, hD', derivation_sum_apply, Derivation.smul_apply, smul_eq_mul]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Φ₀.regular b hb i l)

end DeriveBoundedFrameExistence
end ArithmeticResults.LogCotangent2
