/- Reading edition
Shows that finitely many logarithmic forms admit bounded representing forms together with
the Gaussian rank property, at some bound and basis.
-/

module
public import P.Arithmetic.R.RationalExpressionSizeBounds
public import P.Arithmetic.R.RelationBoundOverBasis
public import P.Arithmetic.P.PeriodRepresentationFromCover
public import P.Vojta.L.LogFormPeriodRepresentations

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

theorem exists_bounded_forms_with_gaussian_rank (P : Pair) (m k N : ℕ) (f : Fin N → P.K)
    (hf : ∀ i, P.IsLogForm2 m k (f i)) :
    ∃ g T, FormsBounded2 g P T m k f ∧ HasBoundedGaussianWitness g P m k f := by
  classical
  obtain ⟨𝒞⟩ := importedCharts.exists_period_representation P m k N f hf
  obtain ⟨T, hT⟩ := exists_transcendence_basis_subfamily P P.x P.auxProof
  let ι : Type :=
    (Fin 𝒞.hPair6 × Fin 𝒞.pairing_radical_bound × Fin m × Fin P.n) ⊕ (Fin (P.M + 1) × Fin (P.M + 1) × Bool)
  let v : ι → P.K := Sum.elim (fun q => 𝒞.u q.1 q.2.1 q.2.2.1 q.2.2.2)
    fun q => if q.2.2 then 1 + P.x q.1 / P.x q.2.1 else P.x q.1 / P.x q.2.1
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  have hPartitionAux : IsGaussianWitness P m k u f := representation_of_covering_family 𝒞 u
    (fun p a l i => ⟨e (.inl (p, a, l, i)), by simp [u, v]⟩)
    fun i b => ⟨⟨e (.inr (i, b, false)), by simp [u, v]⟩, ⟨e (.inr (i, b, true)), by simp [u, v]⟩⟩
  obtain ⟨g₁, hg₁⟩ := exists_uniform_rational_bound P u
  obtain ⟨g₂, hg₂⟩ := exists_uniform_rational_bound P fun i => f i / P.logJacobian2 (P.x ∘ T) ^ m
  choose g₃ hg₃ using exists_alg_of_size_of_transcendence_basis P hT
  choose g₄ hg₄ using fun j => exists_bounded3 (P.g j)
  have h₃ : ∀ b, g₃ b ≤ ∑ b, g₃ b := fun b =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h₄ : ∀ j, g₄ j ≤ ∑ j, g₄ j := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨G, hM, hN, ht, hG₁, hG₂, hOneLeG, hDegLe3⟩ : ∃ G, P.M + P.r ≤ G ∧ m + k + N ≤ G ∧
      Fintype.card ι ≤ G ∧ g₁ ≤ G ∧ g₂ ≤ G ∧ (∀ b, g₃ b ≤ G) ∧ ∀ j, g₄ j ≤ G :=
    ⟨P.M + P.r + (m + k + N) + Fintype.card ι + g₁ + g₂ + ∑ b, g₃ b + ∑ j, g₄ j,
      by omega, by omega, by omega, by omega, by omega,
      fun b => by have := h₃ b; omega, fun j => by have := h₄ j; omega⟩
  refine ⟨G, T, ⟨⟨hM, hT.1, fun b => alg_of_size_mono2 (hOneLeG b) (hg₃ b),
    fun j => bounded_mono157 (hDegLe3 j) (hg₄ j)⟩, hN, fun i => quot_of_size_mono hG₂ (hg₂ i)⟩, _, ht, u,
    fun l => quot_of_size_mono hG₁ (hg₁ l), hPartitionAux⟩

end ArithmeticCore.EffectiveHeights.LogFormBoundedPresentation
