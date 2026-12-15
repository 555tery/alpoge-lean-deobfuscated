/- Reading edition
Constructs a bounded lift of a chart point satisfying polynomial equations, preserving
polynomial specialisation and nonvanishing of bounded integer polynomials involving the
distinguished parameter.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.E.EvaluationAfterParameterSpecialization
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CosetListReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem exists_algebra_map_eq_of_int_poly_root {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have hDataZ : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (hDataZ.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize2 g y a) : AlgOfSize2 g (y ∘ e) a := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hHNonneg ?_, hErrorBound.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem exists_bounded_chart_lift {G G' : ℕ → ℕ} (hG : Good G) (hGEstimate : BoundedGenericLift G G') (S :
    ProductCompatibility) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hSigmaAux5 : ∀ i, Sized2 g θ (σ i))
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → S.E} (hx : S.ω.InChart2 o x) (hSigmaX : ∀ i, aeval x (σ i) = 0) {g₀ : ℕ}
    (hg₀ : g ≤ g₀) :
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      g₀ ≤ m ∧ G^[50] m ≤ G' g₀ ∧ S.ω.InChart2 o ξ ∧ (∀ i, aeval ξ (σ i) = 0) ∧
      IsTranscendenceBasis S.E (fun t : T => ξ t) ∧ (∀ l, AlgOfSize2 m (fun t : T => ξ t) (ξ l)) ∧
      SpecializesPolynomialRelations S.E ξ x ∧ ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h →
        aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval (fun i => i.elim (algebraMap S.k S.E θ) x) h ≠ 0 := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hRhoSized : ∀ i, Sized2 g θ (S.ρ i) := hD.2.2.2.2.2.2.1
  have hLogEq : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, hSpan5, hRelBound4⟩ := hD.2.1
  have auxiliaryBlockCompatibility : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  let hGram : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x
  obtain ⟨m, Ω, instF, instC, algX, W, T, hgm, hMG, hspec, hbasis, hsize, hActionAux⟩ :=
    hGEstimate g₀ (Option (Fin (S.r + 1))) S.E hGram (by simp; omega)
  letI algW : Algebra S.k Ω := ((algebraMap S.E Ω).comp (algebraMap S.k S.E)).toAlgebra
  haveI instT : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 49 (G m))
  have hEvalZero : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval hGram h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun hNonzero => hActionAux h hh hNonzero hx
  have hgLe : g ≤ G^[50] m := (hg₀.trans hgm).trans (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 50 m)
  have hWNone : W none = algebraMap S.k Ω θ := by
    have hMuSpec11 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := hEvalZero (rename (fun _ => none) μ) ((hSpan5.rename _).mono hgLe) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k S.E).toIntAlgHom μ
        rw [hRelBound4, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := exists_algebra_map_eq_of_int_poly_root (E := S.E) hμ0 hMuSpec11
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
  let ξ : Fin (S.r + 1) → Ω := fun l => W (some l)
  have hWEq10 : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) = W := by
    funext i
    rcases i with _ | l
    · exact hWNone.symm
    · rfl
  have hTransfer26 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, Sized2 g θ p → aeval x p = 0 → aeval ξ p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hx0 : aeval hGram q = 0 := by
      rw [GeneratedCotangent2.aeval_eq_aeval_specialise θ q hGram rfl, hqp]
      exact hp
    have h := hEvalZero q (hq.mono hgLe) hx0
    rwa [GeneratedCotangent2.aeval_eq_aeval_specialise θ q W hWNone, hqp] at h
  have hXiBase : ξ o = 1 := by
    have h := hEvalZero (X (some o) - 1) (((bounded_X _).sub2 (bounded_one 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hx.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic S.E (W none)
    rw [hWNone, IsScalarTower.algebraMap_apply S.k S.E Ω]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hTransBasis6 : IsTranscendenceBasis S.E fun t : T₀ => ξ t := by
    refine ⟨hbasis.1.comp e e.injective, fun s hs hsub => ?_⟩
    have hr : Set.range (fun t : T₀ => ξ t) = Set.range fun t : T => W t :=
      EquivLike.range_comp (fun t : T => W t) e
    rw [hr] at hsub ⊢
    exact hbasis.2 s hs hsub
  have hRecover : S.ω.InChart2 o ξ := ⟨hx.1, hXiBase, fun i => hTransfer26 _ (hRhoSized i) (hx.2.2 i)⟩
  have hSigma13 : ∀ i, aeval ξ (σ i) = 0 := fun i => hTransfer26 _ (hSigmaAux5 i) (hSigmaX i)
  have hcomp : (fun t : T₀ => ξ t) = (fun t : T => W t) ∘ e := funext fun t => rfl
  have hAtomCount2 : ∀ l, AlgOfSize2 m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    rw [hcomp]
    exact alg_of_size_comp_equiv e (hsize (some l))
  have homogeneous_eq_span_variable_pow : SpecializesPolynomialRelations S.E ξ x := by
    intro q hq
    have h := hspec (rename some q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hBoundedEval4 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h →
      aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval hGram h ≠ 0 := by
    intro h hb hNonzero
    rw [hWEq10] at hNonzero
    exact hActionAux h hb hNonzero
  exact ⟨m, Ω, instF, instC, algW, algX, instT, ξ, T₀, hgm, hMG, hRecover, hSigma13, hTransBasis6, hAtomCount2,
      homogeneous_eq_span_variable_pow, hBoundedEval4⟩

end ArithmeticResults.LogCotangent2.CosetListReduction
