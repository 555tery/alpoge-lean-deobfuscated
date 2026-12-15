/- Reading edition
Combines the rescaling transition matrix bound with auxiliary estimates using
multiplicativity of evaluated filtrations and a tenth power bound on sums.
-/

import P.Arithmetic.W.WittJetRescalingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma span_mul_le_span_add (hS : PeriodRepresentation.weightedSpanLawsStatement) (a b : ℝ) :
    evalSpace p K n x a * evalSpace p K n x b ≤ evalSpace p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma mul_mem_span_product (hS : PeriodRepresentation.weightedSpanLawsStatement) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * evalSpace p K n x a) (hz : z ∈ evalSpace p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * evalSpace p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((span_mul_le_span_add hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma sum_powers_le_tenth_power {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem combine_split_span_bounds : PeriodRepresentation.weightedSpanLawsStatement → RescalingTransitionMatrixBound →
    RescaledActiveCoeffBound →
    RescaledCoeffSpanDecomposition → RescaledChartFiltration := by
  intro hS hTRpow hBe hBaseGe p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk hQ hTransform hδ
    ht hx hWitness hu hxs hBoundE2 hSetAux hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have hLevelSet : RescalingHypotheses p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, hTransform, hδ, ht, hx, hWitness, hu, hxs, hBoundE2⟩
  obtain ⟨M, hsum, hidx, hw, hPowLe⟩ := hTRpow p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w hLevelSet hu₁
  have hLow4 := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 hLevelSet hu₁ hSetAux
  have hTorsion := hBaseGe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 hLevelSet hu₁ hLow4
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hNLeK : N + δ ≤ k + 1 := by omega
  have hJoin : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have hwX : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    sum_powers_le_tenth_power (by omega) (by norm_num) (by norm_num)
  have hXBound13 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    sum_powers_le_tenth_power (by omega) (by norm_num) (by norm_num)
  have hBAux2 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    sum_powers_le_tenth_power (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases hIndexJ : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := hLow4 J hIndexJ
    have h2 := hw J I (N + δ) hNLeK
    rw [mul_left_comm]
    exact mul_mem_span_product hS h1 h2 (by exact_mod_cast hwX)
  · push_neg at hIndexJ
    have h1 := hTorsion J (lt_of_le_of_lt hJI hI)
    have h2 := hPowLe J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (mul_mem_span_product hS ha h2 (by exact_mod_cast hBAux2))
      (mul_mem_span_product hS hb h3 (by exact_mod_cast hXBound13))

end ArithmeticCore.FixedDegree2
