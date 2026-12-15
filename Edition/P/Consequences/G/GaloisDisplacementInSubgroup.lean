/- Reading edition
Shows every point is integral when there are no poles, and combines good reduction,
divisibility and Frobenius-like automorphism hypotheses to prove that Galois displacements
of points in an invariant set lie in a given subgroup.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.R.ReductionAndQuotientTorsion

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
open MvPolynomial

variable (S : ProductCompatibility)

theorem integral_of_no_poles (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E)
    (a : S.G.RationalPoint2 S.E) :
    S.Integral O a := by
  classical
  have hx := importedLogForms.RationalPoint2.has_rep a
  obtain ⟨o, -, ho⟩ := hx.has_open_chart
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun l => O.valuation (a.1.rep l)) ⟨o, Finset.mem_univ _⟩
  have hm0 : a.1.rep m ≠ 0 := by
    intro h
    have := hm o (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ho this
  refine (kernelFrobeniusAssembly.integral_iff_coordinate_ratios_mem S O a).2 ⟨_, hx, m, hΛ m, hm0, fun l => ?_⟩
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hm0)]
  exact hm l (Finset.mem_univ _)

theorem galois_displacement_mem_subgroup (reductionSubgroups2 : integralReductionSubgroups) (localGroupLaw2 : localGroupLawEstimate) (primePowerDescent : primePowerOrderDescent)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {O : ValuationSubring S.E} (hGood : S.IntegralGroupLaw O) {p : ℕ} (hp : p.Prime)
    (hpLt2 : O.valuation (p : S.E) < 1) {H : AddSubgroup (S.G.RationalPoint2 S.E)} (hDivisible5 : isDivisibleSubgroup H)
    {A : Set (S.G.RationalPoint2 S.E)} {τ : S.E ≃ₐ[S.k] S.E} (hInertia10 : isFrobeniusLift O 1 τ)
    (hActIff : ∀ b, b ∈ H ↔ S.act2 τ b ∈ H) (hτ2 : ∀ u : S.G.RationalPoint2 S.E, p ^ 2 • u = 0 → S.act2 τ u = u)
    (hActStable2 : ∀ x ∈ A, S.act2 τ x ∈ A) (hTorsion2 : ∀ x ∈ A, IsOfFinAddOrder (S.act2 τ x - x))
    (hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.RationalPoint2 S.E, p • u = 0 → x' - x - u ∈ H → u ∈ H) :
    ∀ x ∈ A, S.act2 τ x - x ∈ H := by
  classical
  obtain ⟨H', H₁, hH, hH₁, hHSpec11⟩ := reductionSubgroups2 S O hGood
  obtain ⟨-, hL⟩ := localGroupLaw2 S O hGood
  have hActMem : ∀ b ∈ H, S.act2 τ b ∈ H := fun b hb => (hActIff b).1 hb
  have h2 : ∀ y, p ^ 2 • y ∈ H → S.act2 τ y - y ∈ H := by
    intro y hy
    obtain ⟨h, hh, hph⟩ := hDivisible5 (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hy
    have hfix := hτ2 (y - h) (by rw [smul_sub, hph, sub_self])
    have e : S.act2 τ y - y = S.act2 τ h - h := by
      rw [map_sub] at hfix
      rw [← sub_eq_zero] at hfix ⊢
      rw [← hfix]; abel
    rw [e]
    exact sub_mem (hActMem h hh) hh
  have hPowActMem : ∀ j : ℕ, ∀ x ∈ A, (S.act2 τ ^ j) x ∈ A := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hActStable2 x hx)
  intro x hx
  have hxi := integral_of_no_poles S hΛ O x
  have hd : S.act2 τ x - x ∈ H₁ :=
    (hHSpec11 _ ((hH _).2 (kernelFrobeniusAssembly.integral_arithmetic_action S hInertia10 hxi)) x ((hH _).2 hxi)).2
      (kernelFrobeniusAssembly.arithmetic_action_congruent_of_q_one S hInertia10 hxi)
  obtain ⟨n, hnpos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hTorsion2 x hx)
  obtain ⟨e, he⟩ := kernelFrobeniusAssembly.exists_p_pow_smul_eq_zero S hp hpLt2 hL hH₁ hd hnpos.ne' hn
  by_contra hns
  obtain ⟨j, hj1, hj2⟩ :=
    kernelFrobeniusAssembly.exists_prime_displacement_mod primePowerDescent H (S.act2 τ) hActMem hp h2
      (by rw [he]; exact zero_mem _) hns
  obtain ⟨h, hh, hph⟩ := hDivisible5 p hp.ne_zero _ hj2
  have hu : (S.act2 τ ^ j) x - x - h ∈ H :=
    hsep x hx _ (hPowActMem j x hx) _ (by rw [smul_sub, hph, sub_self]) (by simpa using hh)
  exact hj1 (by simpa using add_mem hu hh)

end ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
