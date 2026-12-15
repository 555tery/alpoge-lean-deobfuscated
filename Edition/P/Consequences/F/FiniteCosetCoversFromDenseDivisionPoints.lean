/- Reading edition
Derives finite coset covers for subgroup points satisfying homogeneous equations using
prime ideals and a stabilizer criterion for dense division points.
-/

module
public import P.Consequences.L.LogCotangentIntermediateStatements
public import P.Consequences.F.FiniteCosetCoverByPrimeIdealReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial FiniteCosetCoverReduction Pointwise

namespace FiniteCosetsFromDivisionStatement
variable (S : ProductCompatibility)

theorem aeval_rep_eq_zero_iff_of_homogeneous3 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.RationalPoint2 L}
    {x : Fin (S.r + 1) → L} (h : P.Has2 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := h.isOn_iff_of_chart_coordinates (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩)
  simpa [importedLogForms.RationalPoint2.On2] using this

theorem coset_cover_of_generic_coordinates (hCAux7 : torsionCosetsDifferInStabilizer) (hPreserved : S.G.integralDivision) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : Homogeneous2 σ) {Γ Γ₀ : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hGammaZero3 : Γ₀.FG) (hDivEq2 : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)}
    (hEvalZero : ∀ q, (∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra S.E K] [Algebra S.k K] [IsScalarTower S.k S.E K] (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) :
    FiniteCosetCover Γ σ o I := by
  classical
  by_cases hNonzero : ∃ s₀, IsChartSolution Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (hNonzero ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := hNonzero
  have hmem : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, (∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (hEvalZero q h)
  have hXiBase : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have hXiRoot : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.satisfies_equations S.homogeneous i
  have hIn : S.ω.InChart2 o ξ := ⟨ho, hXiBase, hXiRoot⟩
  obtain ⟨P₀, hP₀⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hXiRoot ⟨o, ho, by rw [hXiBase]; exact one_ne_zero⟩
  have hspec : ∀ P, IsChartSolution Γ σ o I P → P ∈ S.specialisations P₀ := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval (E := S.E) hP₀ h3 hXiBase h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have hgen : S.Generates2 P₀ := ⟨o, ξ, hIn, hP₀, hadj⟩
  have hClosed4 : S.zariskiDominated {p ∈ S.specialisations P₀ | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P₀ := by
    intro q e hq h
    rw [aeval_rep_eq_zero_iff_of_homogeneous3 S hP₀ hq]
    refine hmem q fun P x h1 h2 h3 h4 h5 => ?_
    have hP := h P ⟨hspec P ⟨h1, h2, x, h3, h4, h5⟩, hDivEq2 P h1⟩
    rwa [aeval_rep_eq_zero_iff_of_homogeneous3 S h3 hq, MvPolynomial.aeval_def, Algebra.algebraMap_self] at hP
  have hCoset := hCAux7 S K P₀ hPreserved hgen Γ₀ hGammaZero3 hClosed4
  have hstab : ∀ b ∈ S.specialisationStabilizer P₀, ∀ p ∈ S.specialisations P₀, b + p ∈ S.specialisations P₀ := by
    intro b hb p hp
    have h := Set.vadd_mem_vadd_set (a := b) hp
    rwa [AddAction.mem_stabilizer_iff.1 hb, vadd_eq_add] at h
  have hSigma13 : importedLogForms.RationalPoint2.On2 P₀ σ := (hP₀.isOn_iff_of_chart_coordinates hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.isOn_iff_of_chart_coordinates hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have hPtNe := hspec s₀ hs₀
  let H : AddSubgroup (S.G.RationalPoint2 S.E) :=
    { carrier := {b | b ∈ Γ ∧ s₀ + b ∈ S.specialisations P₀}
      zero_mem' := ⟨Γ.zero_mem, by simpa using hPtNe⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := hstab _ (hCoset _ ha.2 _ hPtNe) _ hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := hstab _ (hCoset _ hPtNe _ ha.2) _ hPtNe
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have hBoxEq : ∀ P : S.G.RationalPoint2 S.E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [hBoxEq] at h2
    have h2' : P₀.Specialises2 S.E P := h2
    refine ⟨by simpa [hBoxEq] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2' (σ i) e he (hSigma13 i)
  · show s₀ + (P - s₀) ∈ S.specialisations P₀
    rw [hBoxEq]
    exact hspec P hP

theorem coset_cover_of_prime_vanishing_ideal (hCAux7 : torsionCosetsDifferInStabilizer) (hPreserved : S.G.integralDivision) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : Homogeneous2 σ) {Γ Γ₀ : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hGammaZero3 : Γ₀.FG) (hDivEq2 : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (hEvalZero : ∀ q, (∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    FiniteCosetCover Γ σ o I := by
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let ξ : Fin (S.r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A (FractionRing A)).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine coset_cover_of_generic_coordinates S hCAux7 hPreserved hσ hGammaZero3 hDivEq2 ho hEvalZero ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin S.E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end FiniteCosetsFromDivisionStatement

theorem finite_cosets_of_dense_division : FiniteCosetsFromDivisionStatement := by
  intro hCAux7 k _ _ r ι ι' ρ hρ ω G hS hKeyIneq hPreserved E _ _ _ σ hσ Γ Γ₀ hGammaZero3 hDivEq2
  classical
  let S : ProductCompatibility :=
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hS, closed := hKeyIneq, E := E }
  have hcov : ∀ o, ω.Λ o = ∅ → FiniteCosetCover Γ σ o ⊥ := fun o ho =>
    coset_cover_of_prime_cases (fun I _ hEvalZero => FiniteCosetsFromDivisionStatement.coset_cover_of_prime_vanishing_ideal S hCAux7 hPreserved hσ hGammaZero3 hDivEq2 ho I hEvalZero) ⊥
  let s : Finset (G.RationalPoint2 E × AddSubgroup (G.RationalPoint2 E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨hDvdGamma, hSigmaAction3⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ (P : ω.RationalPoint2 E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨hDvdGamma, hSigmaAction3, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end ArithmeticResults.LogCotangent2
