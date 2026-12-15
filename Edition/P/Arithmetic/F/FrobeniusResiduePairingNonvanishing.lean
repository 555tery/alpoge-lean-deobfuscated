/- Reading edition
Defines a Frobenius-type correction condition on place-indexed elements and shows that
residue sums pairing powers of nonzero pluricanonical sections with suitable spanning
sections cannot all vanish.
-/

module
public import P.Arithmetic.A.AdelicResidueSumPairing
public import P.Arithmetic.L.LocalDerivativeValuationBounds
public import P.Arithmetic.S.SeparatingParameterDerivativeKernel
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (k) in
def isFrobeniusCorrection (p : ℕ) (x : F) (ε : Place2 k F → F) : Prop :=
  ε ∈ adeleSpace k F ∧ ∀ P : Place2 k F,
    P.1 (x ^ (p - 1) + derivWithRespectTo k x (ε P)) ≤ WithZero.exp ((1 - (p : ℤ)) * differentialDivisor k x P)

theorem exists_split_indices {n p : ℕ} (hn : 1 ≤ n) (hp : n + 2 ≤ p) :
    ∃ m j : ℕ, n * (m + 1) + 2 ≤ p ∧ n * m + j = p + 1 ∧ n + 3 ≤ j ∧ j ≤ 2 * n + 2 := by
  have hdm := Nat.div_add_mod (p - 2) n
  have hr := Nat.mod_lt (p - 2) (by omega : 0 < n)
  have hq : 0 < (p - 2) / n := Nat.div_pos (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (p - 2) / n = m + 1 := ⟨(p - 2) / n - 1, by omega⟩
  rw [hm] at hdm
  have h1 : n * (m + 1) = n * m + n := by ring
  refine ⟨m, p + 1 - n * m, ?_, ?_, ?_, ?_⟩ <;> omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F}

theorem isFrobeniusCorrection.exists_residueSum_ne_zero (hx : isSeparatingParameter k x) (hg : 2 ≤ genus2 k F)
    {ε : Place2 k F → F} (hε : isFrobeniusCorrection k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ pluricanonicalSpace k x n) (he0 : e ≠ 0) :
    ∃ η ∈ pluricanonicalSpace k x j, residueSum k x ((e ^ m * η) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set W := differentialDivisor k x with hW
  set Z : Divisor3 k F := coordWeight k e + (n : ℤ) • W with hDataZ
  have hZPos : 0 ≤ Z := (mem_riemann_roch_iff_effective he0).1 he
  have hTotalDegLe : W.degree = 2 * (genus2 k F : ℤ) - 2 := (canonical_degree_and_dimension hx).1
  have hα : e ^ m • ε ∈ adeleSpace k F := (adeleSpace k F).smul_mem _ hε.1
  have hsub : W - (1 - (j : ℤ)) • W = (j : ℤ) • W := by rw [sub_smul, one_smul]; abel
  obtain ⟨f, hf⟩ := exists_const_approx_of_residues_vanish hx ((1 - (j : ℤ)) • W) hα (by
    intro h hh
    rw [hsub] at hh
    rw [smul_smul, mul_comm]
    exact hcon h hh)
  have hPowNe2 : e ^ m ≠ 0 := pow_ne_zero _ he0
  set hh := f / e ^ m with hHeightBound3
  have hValE : ∀ P : Place2 k F, P.1 e = WithZero.exp ((n : ℤ) * W P - Z P) := by
    intro P
    rw [Place2.v_eq_sum_V P he0, hDataZ, Finsupp.add_apply, Finsupp.smul_apply, principal_divisor_apply, smul_eq_mul]
    congr 1
    ring
  have hApprox2 : ∀ P : Place2 k F,
      P.1 (ε P - hh) ≤ WithZero.exp (-(p : ℤ) * W P + (m : ℤ) * Z P) := by
    intro P
    have h1 : e ^ m * (ε P - hh) = e ^ m * ε P - f := by
      rw [hHeightBound3, mul_sub, mul_div_cancel₀ _ hPowNe2]
    have h2 := hf P
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.smul_apply] at h2
    rw [← h1, map_mul, map_pow, hValE P, ← WithZero.exp_nsmul] at h2
    have h3 : P.1 (ε P - hh) * WithZero.exp (m • ((n : ℤ) * W P - Z P)) *
        WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) ≤
        WithZero.exp ((1 - (j : ℤ)) * W P) * WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) := by
      gcongr
      rwa [mul_comm]
    rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one,
      ← WithZero.exp_add] at h3
    refine h3.trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
    have hj' : (j : ℤ) = p + 1 - n * m := by omega
    rw [hj', nsmul_eq_mul]
    ring
  have hDerivative : ∀ P : Place2 k F, P.1 (derivWithRespectTo k x (ε P - hh)) ≤
      WithZero.exp ((1 - (p : ℤ)) * W P + ((m : ℤ) + 1) * Z P) := by
    intro P
    have hZNonneg2 : 0 ≤ Z P := hZPos P
    rcases hZNonneg2.eq_or_lt with h0 | h0
    · have h1 : P.1 (ε P - hh) ≤ WithZero.exp ((p : ℤ) * (-W P)) := by
        refine (hApprox2 P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
        rw [← h0]
        ring
      refine (valuation_deriv_le_of_p_multiple hx P p h1).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      rw [← hW, ← h0]
      ring
    · refine (valuation_deriv_le_of_le_exp hx P (hApprox2 P)).trans (WithZero.exp_le_exp.2 ?_)
      rw [← hW]
      nlinarith
  set θ := x ^ (p - 1) + derivWithRespectTo k x hh with hθ
  have hRingMem : θ ∈ combinedStageValue (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W) := by
    intro P
    have hsplit : θ = (x ^ (p - 1) + derivWithRespectTo k x (ε P)) - derivWithRespectTo k x (ε P - hh) := by
      rw [hθ, map_sub]
      ring
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hε.2 P).trans (WithZero.exp_le_exp.2 ?_)
      have : (0 : ℤ) ≤ ((m : ℤ) + 1) * Z P := mul_nonneg (by positivity) (hZPos P)
      rw [← hW]
      linarith
    · refine (hDerivative P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      ring
  have hdeg : (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W).degree < 0 := by
    have hZDeg : Z.degree = (n : ℤ) * W.degree := by
      rw [hDataZ, map_add, degree_principal_divisor, zero_add, map_zsmul, smul_eq_mul]
    rw [map_add, map_zsmul, map_zsmul, hZDeg, hTotalDegLe, smul_eq_mul, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
    have hp' : (n : ℤ) * (m + 1) + 2 ≤ p := by exact_mod_cast hp
    nlinarith
  rw [riemann_roch_eq_bot_of_degree_neg hdeg, Submodule.mem_bot] at hRingMem
  exact pow_pred_add_derivative_ne_zero p hx hh hRingMem

theorem isFrobeniusCorrection.exists_spanning_residueSum_ne_zero (hx : isSeparatingParameter k x) (hg : 2 ≤ genus2 k F)
    {ε : Place2 k F → F} (hε : isFrobeniusCorrection k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ pluricanonicalSpace k x n) (he0 : e ≠ 0) {κ : Type} {η : κ → F}
    (hη : pluricanonicalSpace k x j ≤ Submodule.span k (Set.range η)) :
    ∃ i, residueSum k x ((e ^ m * η i) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := exists_functional_residueSum hx ((adeleSpace k F).smul_mem (e ^ m) hε.1)
  have hswap : ∀ h : F, (e ^ m * h) • ε = h • e ^ m • ε := fun h => by rw [smul_smul, mul_comm]
  have hKer : Submodule.span k (Set.range η) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, ← hswap]
    exact hcon i
  obtain ⟨h, hh, hNonzero⟩ := hε.exists_residueSum_ne_zero hx hg hp hj he he0
  exact hNonzero (by rw [hswap, ← hφ]; exact hKer (hη hh))

end ArithmeticCore.FrobeniusProjectiveFiltration
