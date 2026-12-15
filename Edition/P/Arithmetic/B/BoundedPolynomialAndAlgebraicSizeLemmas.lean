/- Reading edition
Collects monotonicity, sum, power and derivative rules for bounded integer polynomials and
sizes of algebraic elements, and shows elements of finite algebraic size are algebraic
over the generated field.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.Order
open MvPolynomial ArithmeticCore.V.Vojta

section MvPolynomialFacts
variable {σ : Type}

theorem bounded_mono178 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 hg h

theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

theorem bounded_one (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]; exact (polynomial_bound_properties2 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (polynomial_bound_properties2 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 h i

theorem bounded_sum21 {α : Type} {g : ℕ} (s : Finset α) (f : α → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ α g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem bounded_sum_X {ι : Type} [Fintype ι] {g : ℕ} (hg : 1 ≤ g) :
    Bounded2 (g + Fintype.card ι) (∑ i, X i : MvPolynomial ι ℤ) :=
  bounded_sum21 _ _ fun i _ => bounded_mono178 (bounded_X i) hg

theorem bounded_X_pow (i : σ) (k : ℕ) : Bounded2 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (bounded_X i) k

end MvPolynomialFacts

section Elements
variable {G : ℕ → ℕ}

theorem alg_of_size_mono2 {K τ : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, bounded_mono178 hb hg, he⟩

theorem alg_of_size_aeval (hR : Size2.QuotientClosure G) (E : IndependentParameterField) {g : ℕ} {ι : Type} {w : ι → E.K}
    (hw : ∀ l, AlgOfSize2 g E.y (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded2 g P) :
    AlgOfSize2 (G g) E.y (aeval w P) :=
  (hR E g ι).1 w _ hw ⟨P, 1, hP, bounded_one g, by simp, by simp⟩

theorem alg_of_size_sum (hR : Size2.QuotientClosure G) (E : IndependentParameterField) {g : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : ∀ l, AlgOfSize2 g E.y (w l)) (hg : 1 ≤ g) : AlgOfSize2 (G (g + Fintype.card ι)) E.y (∑ l, w l) := by
  have h := alg_of_size_aeval hR E (fun l => alg_of_size_mono2 (hw l) (Nat.le_add_right g (Fintype.card ι)))
    (bounded_sum_X (ι := ι) hg)
  simpa using h

theorem is_algebraic_of_alg_of_size (E : IndependentParameterField) {g : ℕ} {x : E.K} (h : AlgOfSize2 g E.y x) :
    IsAlgebraic (gen E.y) x := by
  obtain ⟨H, h0, -, he⟩ := h
  have hOneLe : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := fun hi => by
    have h1 := hi.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H) (by rw [aeval_map_algebraMap]; exact he)
    exact h0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h1))
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact hOneLe (AlgebraicIndependent.option_iff.mpr ⟨E.indep, hx⟩)
  exact halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range E.y))

end Elements

end ArithmeticCore.Specialization12.Order
