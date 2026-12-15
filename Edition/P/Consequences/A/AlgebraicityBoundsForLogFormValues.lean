/- Reading edition
Shows that logarithmic form values remain in an intermediate field and bounds their
algebraicity from coordinate and derivative bounds using two growth iterations.
-/

module
public import P.Consequences.D.DerivationAlgebraicSizeBounds
public import P.Consequences.B.BoundedChartArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialBasisReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem aeval_specialise (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] (θ : S.k)
    (ξ : Fin (S.r + 1) → K) (q : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval ξ (GeneratedCotangent2.specialise2 θ q) =
      aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k K θ) ξ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [GeneratedCotangent2.specialise2]
  | add p q hp hq => simp only [GeneratedCotangent2.specialise2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [GeneratedCotangent2.specialise2, map_mul] at hp ⊢
    rw [hp]
    cases i <;> simp

theorem log_form_value_mem_and_alg_of_size {G : ℕ → ℕ} (hG : Size2.BoxEstimates G) (hgGrowth : Good G) (S :
    ProductCompatibility) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {K : Type} [Field K] [CharZero K] [Algebra S.k K] {τ : Type} [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hgm : g ≤ m) (L : IntermediateField ℚ K)
    (hθ : algebraMap S.k K θ ∈ L) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ l, ξ l ∈ L ∧ AlgOfSize2 m y (ξ l)) (D : K → K) (hD : ∀ l, D (ξ l) ∈ L ∧ AlgOfSize2 m y (D (ξ l)))
    (a : Fin S.ω.g) : S.ω.value2 a o ξ D ∈ L ∧ AlgOfSize2 (G^[2] m) y (S.ω.value2 a o ξ D) := by
  obtain ⟨_, hData6, -⟩ := id hS
  choose q hq hqBound2 using fun l => hData6.2.2.2.2.2.2.2 a o l
  let w : Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1) → K :=
    Sum.elim (fun j => j.elim (algebraMap S.k K θ) ξ) fun l => D (ξ l)
  let Q : MvPolynomial (Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1)) ℤ :=
    ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
  have hQ : aeval w Q = S.ω.value2 a o ξ D := by
    simp only [Q, map_sum, map_mul, aeval_rename, aeval_X, importedLogForms.value2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hqBound2 l, aeval_specialise]
    rfl
  have hFieldL : ∀ j, w j ∈ L := by
    rintro ((_ | l) | l)
    · exact hθ
    · exact (hξ l).1
    · exact (hD l).1
  have hr : S.r + 1 ≤ g := hData6.2.2.2.1
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hgGrowth.2 m)
  have hQb : Bounded2 (G m) Q := by
    have h := Bounded2.sum2 Finset.univ (fun l => rename Sum.inl (q l) * X (Sum.inr l)) (g := g + 1)
      (fun l _ => ((hq l).rename _).mul (bounded_X _))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono (by nlinarith)
  have hm : m ≤ G m := (hgGrowth.lowerTail m).le
  refine ⟨hQ ▸ aeval_mem_intermediateField2 L w hFieldL Q, ?_⟩
  refine ((hG.2.1 : Size2.QuotientClosure G) { K := K, τ := τ, y := y, indep := hy } (G m) _).1 w _ (fun j => ?_)
    ⟨Q, 1, hQb, bounded_one _, by simp, by rw [map_one, one_mul, hQ]⟩
  rcases j with (_ | l) | l
  · exact (ProductCompatibility.algOfSize_theta S hS y).mono (hgm.trans hm)
  · exact (hξ l).2.mono hm
  · exact (hD l).2.mono hm

end ArithmeticResults.LogCotangent2.DifferentialBasisReduction
