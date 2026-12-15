/- Reading edition
Finds small natural number arguments where a nonzero integer polynomial does not vanish
and uses this to produce a constant field specialisation point with coordinates bounded by
iterated growth.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ProductCompatibility
open MvPolynomial ArithmeticCore.V.Vojta

variable (S : ProductCompatibility)

theorem exists_small_nat_nonvanishing {σ : Type} [Finite σ] {A : MvPolynomial σ ℤ} (hA : A ≠ 0) {N : ℕ}
    (hN : A.totalDegree ≤ N) : ∃ c : σ → ℕ, (∀ i, c i ≤ N) ∧ eval (fun i => (c i : ℤ)) A ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  refine hA (eq_zero_of_eval_zero_at_prod_finset A (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree A i).trans hN)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (c i : ℤ) := funext fun i => (hcx i).symm
    subst hx'
    exact h c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem DifferentialBasisData.exists_bounded_specialisation {G : ℕ → ℕ} (hG : Good G) (hInitialBound : BoundedSpecialisation2 G) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.DifferentialBasisData g θ P o ξ C) :
    ∃ (Q : S.G.RationalPoint2 C) (η : Fin (S.r + 1) → C), S.ω.InChart2 o η ∧ Q.Has2 η ∧
      (∀ l, AlgOfSize2 (G (G (2 * g))) Γ.u (η l)) ∧ SpecializesPolynomialRelations C ξ η := by
  classical
  have hcard : Fintype.card (Fin Γ.a) + Fintype.card Γ.T + Fintype.card (Fin (S.r + 1)) ≤ 2 * g := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨A, hNonneg, hADegree, hA⟩ := hInitialBound (2 * g) Ω C (Fin Γ.a) Γ.T (Fin (S.r + 1)) Γ.u (fun t : Γ.T => ξ t) ξ hcard
    Γ.basis.1 Γ.closure fun l => (Γ.size l).mono (by omega)
  obtain ⟨c, hc, hMemA⟩ := exists_small_nat_nonvanishing hNonneg hADegree
  obtain ⟨η, hEtaLe4, homogeneous_eq_span_variable_pow⟩ := hA _ c (hG.lowerTail _).le hc hMemA
  have hspec : SpecializesPolynomialRelations C ξ η := fun q hq => by
    simpa [aeval_rename] using homogeneous_eq_span_variable_pow (rename Sum.inr q) (by simpa [aeval_rename] using hq)
  obtain ⟨hΛ, hXiBase, hρ⟩ := Γ.inChart
  have hEtaO : η o = 1 := by
    have h := hspec (X o - 1) (by simp [hXiBase])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have hEtaRoot : ∀ i, aeval η (S.ρ i) = 0 := fun i => by
    have := hspec (map (algebraMap S.k C) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hρ i)
    rwa [aeval_map_algebraMap] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.RationalPoint2 C, Q.Has2 η :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hEtaRoot ⟨o, hΛ, by rw [hEtaO]; exact one_ne_zero⟩
  exact ⟨Q, η, ⟨hΛ, hEtaO, hEtaRoot⟩, hQ, hEtaLe4, hspec⟩

end ArithmeticResults.LogCotangent2.ProductCompatibility
