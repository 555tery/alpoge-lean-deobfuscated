/- Reading edition
Under good reduction and finite valuation hypotheses, proves that a scaled polynomial in a
Galois action applied to a torsion difference of two points in an invariant set lands in a
reduction subgroup.
-/

module
public import P.Consequences.T.TorsionReductionModuloPrime
public import P.Consequences.R.ReductionAndQuotientTorsion

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
open MvPolynomial ReductionTorsionBoundReduction

theorem torsion_diff_poly_mem_subgroup (S : ProductCompatibility) (reductionSubgroups : integralReductionSubgroups) (localGroupLaw : localGroupLawEstimate)
    {O : ValuationSubring S.E}
    (hGood : S.IntegralGroupLaw O) {p : ℕ} (hp : p.Prime) (hValLt17 : O.valuation (p : S.E) < 1) (R : PolynomialRetraction S O)
    (hG₀ : R.G₀ = ⊤) (hunit : O.valuation (R.n : S.E) = 1) (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (hSegment2 : finiteValueGroupSegment O p I) (σ : S.E ≃ₐ[S.k] S.E) (Φ₀ : Polynomial ℤ)
    (hPhiProp2 : ∀ u : S.G.RationalPoint2 S.E, IsOfFinAddOrder u → S.reducesTo2 O (Polynomial.aeval
        (S.act2 σ) Φ₀ u) 0)
    {A : Set (S.G.RationalPoint2 S.E)} (hActStable : ∀ x ∈ A, S.act2 σ x ∈ A) (hInertiaAct : ∀ τ ∈ I, ∀ x ∈ A,
        S.act2 τ x - x ∈ R.S₀)
    {x x' : S.G.RationalPoint2 S.E} (hx : x ∈ A) (hx' : x' ∈ A) (hTorsion2 : IsOfFinAddOrder (x' - x)) :
    Polynomial.aeval (S.act2 σ) ((R.n * p ^ hSegment2.toFinset.card) • Φ₀) (x' - x) ∈ R.S₀ := by
  obtain ⟨-, H₁, -, hH₁, -⟩ := reductionSubgroups S O hGood
  set y := Polynomial.aeval (S.act2 σ) Φ₀ (x' - x) with hy
  have hyc : S.reducesTo2 O y 0 := hPhiProp2 _ hTorsion2
  have hDenom2 : IsOfFinAddOrder y := by
    obtain ⟨m, hm, hZBound⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hTorsion2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, by rw [hy, ← map_nsmul, hZBound, map_zero]⟩
  obtain ⟨a, ha⟩ := kernelFrobeniusAssembly.exists_p_pow_smul_eq_zero S hp hValLt17 (localGroupLaw S O hGood).2 hH₁
      ((hH₁ y).2 hyc)
    hDenom2.addOrderOf_pos.ne' (addOrderOf_nsmul_eq_zero y)
  have hPowActMem : ∀ j : ℕ, ∀ t ∈ A, (S.act2 σ ^ j) t ∈ A := by
    intro j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hActStable t ht)
  have hDist8 : ∀ τ ∈ I, S.act2 τ y - y ∈ R.S₀ := by
    intro τ hτ
    let M : AddSubgroup (S.G.RationalPoint2 S.E) :=
      R.S₀.comap (S.act2 τ - 1 : Module.End ℤ (S.G.RationalPoint2 S.E)).toAddMonoidHom
    have hMemIff11 : ∀ z, z ∈ M ↔ S.act2 τ z - z ∈ R.S₀ := fun z => Iff.rfl
    have hMulVecY : ∀ i : ℕ, ((S.act2 σ) ^ i) (x' - x) ∈ M := by
      intro i
      rw [hMemIff11, map_sub, map_sub, show ∀ a b : S.G.RationalPoint2 S.E, S.act2 τ a - S.act2 τ b - (a - b) =
        (S.act2 τ a - a) - (S.act2 τ b - b) from fun a b => by abel]
      exact sub_mem (hInertiaAct τ hτ _ (hPowActMem i _ hx')) (hInertiaAct τ hτ _ (hPowActMem i _ hx))
    have hWitness : y ∈ M := by
      rw [hy, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (hMulVecY i) _
    exact (hMemIff11 _).1 hWitness
  have h := scaled_mem_of_galois_fixed_torsion R hunit p hp hValLt17 I hI hSegment2 y a (by rw [hG₀]; trivial)
    (GaussianRayAgreement.small_of_reduces_to_zero R.toGaussianRayAgreement hyc) ha hDist8
  rw [map_nsmul, LinearMap.smul_apply]
  exact h

end ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
