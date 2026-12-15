/- Reading edition
Characterizes powers of the maximal ideal of two-variable power series by order,
approximates series by truncations, and uses separating and generating sections to
approximate arbitrary jet data in a graded family.
-/

module
public import P.Consequences.T.TorsionMultiplicityEstimateFramework

@[expose] public section

noncomputable section
namespace ArithmeticResults.EllipticTorsionTheory.GradedJetApproximation
open MvPowerSeries IsLocalRing Finsupp

theorem mem_maximal_ideal_iff_const_zero {F : BivariatePowerSeries ℂ} : F ∈ maximalIdeal (BivariatePowerSeries ℂ) ↔
    constantCoeff F = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem mem_max_ideal_pow_iff_order (ol : PowerSeriesOrderCriteria) {F : BivariatePowerSeries ℂ} {T : ℕ} :
    F ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ T ↔ (T : ℕ∞) ≤ F.order :=
  (ol F T).2.symm

theorem degree_eq_add2 (μ : Fin 2 →₀ ℕ) : μ.degree = μ 0 + μ 1 := by rw [degree_eq_sum, Fin.sum_univ_two]

theorem pow_sub_pow_mem_maximal_ideal_pow_succ {a b : BivariatePowerSeries ℂ} (ha : a ∈ maximalIdeal
    (BivariatePowerSeries ℂ)) (hb : b ∈ maximalIdeal (BivariatePowerSeries ℂ))
    (h : a - b ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ 2) (p : ℕ) : a ^ p - b ^ p ∈ maximalIdeal
        (BivariatePowerSeries ℂ) ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show a ^ (p + 1) - b ^ (p + 1) = a * (a ^ p - b ^ p) + (a - b) * b ^ p by ring]
    refine add_mem ?_ ?_
    · rw [pow_succ' _ (p + 1)]
      exact Ideal.mul_mem_mul ha ih
    · rw [show p + 1 + 1 = 2 + p by ring, pow_add]
      exact Ideal.mul_mem_mul h (Ideal.pow_mem_pow hb p)

theorem monomial_approx_mem_pow {a₀ a₁ : BivariatePowerSeries ℂ} (h₀ : a₀ ∈ maximalIdeal (BivariatePowerSeries ℂ))
    (h₁ : a₁ ∈ maximalIdeal (BivariatePowerSeries ℂ))
    (e₀ : a₀ - X 0 ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ 2) (e₁ : a₁ - X 1 ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ 2) (p q : ℕ) :
    a₀ ^ p * a₁ ^ q - X 0 ^ p * X 1 ^ q ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ (p + q + 1) := by
  have hX : ∀ i, (X i : BivariatePowerSeries ℂ) ∈ maximalIdeal (BivariatePowerSeries ℂ) := fun i =>
      mem_maximal_ideal_iff_const_zero.2 (constantCoeff_X i)
  rw [show a₀ ^ p * a₁ ^ q - X 0 ^ p * X 1 ^ q = (a₀ ^ p - X 0 ^ p) * a₁ ^ q + X 0 ^ p * (a₁ ^ q - X 1 ^ q) by ring]
  refine add_mem ?_ ?_
  · rw [show p + q + 1 = (p + 1) + q by ring, pow_add]
    exact Ideal.mul_mem_mul (pow_sub_pow_mem_maximal_ideal_pow_succ h₀ (hX 0) e₀ p) (Ideal.pow_mem_pow h₁ q)
  · rw [show p + q + 1 = p + (q + 1) by ring, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hX 0) p) (pow_sub_pow_mem_maximal_ideal_pow_succ h₁ (hX 1) e₁ q)

theorem monomial_eq_smul_mul_pow (a b : ℕ) (c : ℂ) : monomial (single 0 a + single 1 b) c = c • ((X 0 :
    BivariatePowerSeries ℂ) ^ a * X 1 ^ b) := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one, smul_eq_C_mul]
  ext μ
  rw [coeff_C_mul, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem truncation_sub_mem_max_pow (ol : PowerSeriesOrderCriteria) (z : BivariatePowerSeries ℂ) (M : ℕ) :
    z - ∑ β ∈ Finset.range M ×ˢ Finset.range M,
    coeff (single 0 β.1 + single 1 β.2) z • ((X 0 : BivariatePowerSeries ℂ) ^ β.1 * X 1 ^ β.2) ∈ maximalIdeal
        (BivariatePowerSeries ℂ) ^ M := by
  classical
  rw [mem_max_ideal_pow_iff_order ol]
  refine nat_le_order fun μ hμ => ?_
  rw [degree_eq_add2] at hμ
  have hMuLt : single 0 (μ 0) + single 1 (μ 1) = μ := Finsupp.ext (Fin.forall_fin_two.2 (by simp))
  simp_rw [← monomial_eq_smul_mul_pow, map_sub, map_sum, coeff_monomial]
  rw [Finset.sum_eq_single (μ 0, μ 1)]
  · simp [hMuLt]
  · intro β _ hβ
    rw [ite_eq_right_iff]
    rintro rfl
    exact (hβ (Prod.ext (by simp) (by simp))).elim
  · intro h
    exact absurd (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩) h

section Graded

variable {Γ : Type} (V : ℕ → Submodule ℂ (Γ → BivariatePowerSeries ℂ))
  (one : ∀ n, (1 : Γ → BivariatePowerSeries ℂ) ∈ V n) (mul : ∀ {a b : ℕ} {x y : Γ → BivariatePowerSeries ℂ},
      x ∈ V a → y ∈ V b → x * y ∈ V (a + b))
include one mul

theorem mem_of_le2 {a b : ℕ} {x : Γ → BivariatePowerSeries ℂ} (hx : x ∈ V a) (h : a ≤ b) : x ∈ V b := by
  have := mul hx (one (b - a))
  rwa [mul_one, Nat.add_sub_cancel' h] at this

theorem pow_mem3 {a : ℕ} {x : Γ → BivariatePowerSeries ℂ} (hx : x ∈ V a) (p : ℕ) : x ^ p ∈ V (a * p) := by
  induction p with
  | zero => simpa using one 0
  | succ p ih => rw [pow_succ, Nat.mul_succ]; exact mul ih hx

theorem prod_mem2 {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → Γ → BivariatePowerSeries ℂ) (n : ι → ℕ)
    (h : ∀ i ∈ s, x i ∈ V (n i)) : ∏ i ∈ s, x i ∈ V (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype Γ]

theorem exists_indicator_mod_maximal_ideal_pow (sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ x ∈ V n, constantCoeff (x γ') = 0 ∧ constantCoeff (x γ) ≠ 0)
    (M : ℕ) (γ : Γ) : ∃ n, ∃ e ∈ V n, e γ - 1 ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M ∧
      ∀ γ' ≠ γ, e γ' ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M := by
  classical
  have mem_of_ev_invariant : ∀ γ', ∃ n, ∃ x ∈ V n, constantCoeff (x γ) = 1 ∧ (γ' ≠ γ → constantCoeff (x γ') = 0) := fun γ' => by
    by_cases h : γ' = γ
    · exact ⟨0, 1, one 0, by simp, fun h' => (h' h).elim⟩
    · obtain ⟨n, x, hx, h₀, h₁⟩ := sep γ γ' h
      refine ⟨n, (constantCoeff (x γ))⁻¹ • x, Submodule.smul_mem _ _ hx, ?_, fun _ => ?_⟩ <;>
        simp [Pi.smul_apply, smul_eq_C_mul, h₀, h₁]
  choose n x hx h₁ h₀ using mem_of_ev_invariant
  have hP := prod_mem2 V one mul Finset.univ x n fun γ' _ => hx γ'
  set P := ∏ γ', x γ'
  have hGammaAux6 : constantCoeff (P γ) = 1 := by simp [P, Finset.prod_apply, map_prod, h₁]
  have hOtherMemMaximal : ∀ γ' ≠ γ, P γ' ∈ maximalIdeal (BivariatePowerSeries ℂ) := fun γ' hγ' => mem_maximal_ideal_iff_const_zero.2 (by
    show constantCoeff ((∏ gammaSum, x gammaSum) γ') = 0
    rw [Finset.prod_apply, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ γ') (h₀ γ' hγ'))
  refine ⟨(∑ γ', n γ') * M * M, 1 - (1 - P ^ M) ^ M,
    Submodule.sub_mem _ (one _) (pow_mem3 V one mul (Submodule.sub_mem _ (one _) (pow_mem3 V one mul hP M)) M), ?_, ?_⟩
  · have : (1 - P γ ^ M) ^ M ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M :=
      Ideal.pow_mem_pow (mem_maximal_ideal_iff_const_zero.2 (by simp [hGammaAux6])) M
    simpa using neg_mem this
  · intro γ' hγ'
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 : BivariatePowerSeries ℂ) (1 - P γ' ^ M) M
    simp only [Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
    rw [show (1 : BivariatePowerSeries ℂ) - (1 - P γ' ^ M) ^ M = 1 ^ M - (1 - P γ' ^ M) ^ M by rw [one_pow], hc, sub_sub_cancel]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hOtherMemMaximal γ' hγ') M)

theorem exists_local_approx_at_point (ol : PowerSeriesOrderCriteria) (sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ x ∈ V n,
    constantCoeff (x γ') = 0 ∧ constantCoeff (x γ) ≠ 0)
    (gen : ∀ γ i, ∃ n, ∃ x ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ x γ ∈ maximalIdeal (BivariatePowerSeries ℂ) ∧
      x γ - d • X i ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ 2) (M : ℕ) (γ : Γ) :
    ∃ L, ∀ z : BivariatePowerSeries ℂ, ∃ x ∈ V L, x γ - z ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M ∧
        ∀ γ' ≠ γ, x γ' ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M := by
  classical
  obtain ⟨m, e, he, he₁, he₀⟩ := exists_indicator_mod_maximal_ideal_pow V one mul sep M γ
  have norm : ∀ i, ∃ n, ∃ g ∈ V n, g γ ∈ maximalIdeal (BivariatePowerSeries ℂ) ∧
      g γ - X i ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ 2 := fun i => by
    obtain ⟨n, x, hx, d, hd, h₁, h₂⟩ := gen γ i
    refine ⟨n, d⁻¹ • x, Submodule.smul_mem _ _ hx, ?_, ?_⟩
    · rw [Pi.smul_apply]
      exact Submodule.smul_of_tower_mem _ _ h₁
    · have := Submodule.smul_of_tower_mem _ d⁻¹ h₂
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, ← Pi.smul_apply] at this
  obtain ⟨n₀, g₀, hg₀, hgZeroSpec2, hgZeroNorm⟩ := norm 0
  obtain ⟨n₁, g₁, hg₁, hgOneSpec, hgOneNorm⟩ := norm 1
  set L := m + n₀ * M + n₁ * M
  set box := Finset.range M ×ˢ Finset.range M
  let G : ℕ × ℕ → Γ → BivariatePowerSeries ℂ := fun β => e * g₀ ^ β.1 * g₁ ^ β.2
  have hG : ∀ β ∈ box, G β ∈ V L := fun β hβ => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hβ
    refine mem_of_le2 V one mul (mul (mul he (pow_mem3 V one mul hg₀ β.1)) (pow_mem3 V one mul hg₁ β.2)) ?_
    have := Nat.mul_le_mul_left n₀ (Finset.mem_range.1 h₁).le
    have := Nat.mul_le_mul_left n₁ (Finset.mem_range.1 h₂).le
    omega
  have hG₀ : ∀ β, ∀ γ' ≠ γ, G β γ' ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M := fun β γ' hγ' => by
    simp only [G, Pi.mul_apply]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (he₀ γ' hγ'))
  have hG₁ : ∀ β k, k + 1 ≤ M → k ≤ β.1 + β.2 →
      (X 0 : BivariatePowerSeries ℂ) ^ β.1 * X 1 ^ β.2 - G β γ ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ (k + 1) :=
          fun β k hk hSmulMem3 => by
    simp only [G, Pi.mul_apply, Pi.pow_apply]
    rw [show X 0 ^ β.1 * X 1 ^ β.2 - e γ * g₀ γ ^ β.1 * g₁ γ ^ β.2 =
      -((e γ - 1) * (g₀ γ ^ β.1 * g₁ γ ^ β.2) + (g₀ γ ^ β.1 * g₁ γ ^ β.2 - X 0 ^ β.1 * X 1 ^ β.2)) by ring]
    refine neg_mem (add_mem ?_ ?_)
    · exact Ideal.pow_le_pow_right hk (Ideal.mul_mem_right _ _ he₁)
    · exact Ideal.pow_le_pow_right (by omega) (monomial_approx_mem_pow hgZeroSpec2 hgOneSpec hgZeroNorm hgOneNorm β.1 β.2)
  have derivation_triangular_induction : ∀ k ≤ M, ∀ z ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ (M - k), ∃ x ∈ V L,
      x γ - z ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M ∧ ∀ γ' ≠ γ, x γ' ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M := by
    intro k
    induction k with
    | zero => exact fun _ z hz => ⟨0, Submodule.zero_mem _, by simpa using neg_mem hz, fun _ _ => by simp⟩
    | succ k ih =>
      intro hk z hz
      set K := M - (k + 1)
      let c : ℕ × ℕ → ℂ := fun β => coeff (single 0 β.1 + single 1 β.2) z
      set S := ∑ β ∈ box, c β • G β
      have hS : S ∈ V L := Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ (hG β hβ)
      have hSAction : S γ = ∑ β ∈ box, c β • G β γ := by simp [S, Finset.sum_apply]
      have hz' : z - S γ ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ (M - k) := by
        rw [show M - k = K + 1 by omega, hSAction, show z - ∑ β ∈ box, c β • G β γ = (z - ∑ β ∈ box, c β •
          ((X 0 : BivariatePowerSeries ℂ) ^ β.1 * X 1 ^ β.2)) + ∑ β ∈ box, c β • ((X 0 : BivariatePowerSeries ℂ) ^ β.1 *
              X 1 ^ β.2 - G β γ) by
          simp only [smul_sub, Finset.sum_sub_distrib]; ring]
        refine add_mem (Ideal.pow_le_pow_right (by omega) (truncation_sub_mem_max_pow ol z M)) (Submodule.sum_mem _ fun β _ => ?_)
        by_cases hβ : K ≤ β.1 + β.2
        · exact Submodule.smul_of_tower_mem _ _ (hG₁ β K (by omega) hβ)
        · have hdeg : (single 0 β.1 + single 1 β.2 : Fin 2 →₀ ℕ).degree < K := by
            rw [degree_eq_add2]; simp only [Finsupp.add_apply, Finsupp.single_apply]; simp; omega
          have : c β = 0 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hdeg) ((mem_max_ideal_pow_iff_order ol).1 hz))
          simp [this]
      obtain ⟨x, hx, h₁, h₀⟩ := ih (by omega) _ hz'
      refine ⟨x + S, Submodule.add_mem _ hx hS, ?_, fun γ' hγ' => ?_⟩
      · rw [show (x + S) γ - z = x γ - (z - S γ) by simp; ring]
        exact h₁
      · show x γ' + (∑ β ∈ box, c β • G β) γ' ∈ _
        rw [Finset.sum_apply]
        exact add_mem (h₀ γ' hγ') (Submodule.sum_mem _ fun β _ => by
          rw [Pi.smul_apply]; exact Submodule.smul_of_tower_mem _ _ (hG₀ β γ' hγ'))
  exact ⟨L, fun z => derivation_triangular_induction M le_rfl z (by simp)⟩

theorem exists_jet_interpolation_of_sep_and_gen (ol : PowerSeriesOrderCriteria) (sep : ∀ γ γ', γ' ≠ γ →
    ∃ n, ∃ x ∈ V n, constantCoeff (x γ') = 0 ∧ constantCoeff (x γ) ≠ 0)
    (gen : ∀ γ i, ∃ n, ∃ x ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ x γ ∈ maximalIdeal (BivariatePowerSeries ℂ) ∧
      x γ - d • X i ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ 2) (M : ℕ) :
    ∃ L, ∀ y : Γ → BivariatePowerSeries ℂ, ∃ x ∈ V L, ∀ γ, x γ - y γ ∈ maximalIdeal (BivariatePowerSeries ℂ) ^ M := by
  classical
  choose L hL using exists_local_approx_at_point V one mul ol sep gen M
  refine ⟨∑ γ, L γ, fun y => ?_⟩
  choose x hx h₁ h₀ using fun γ => hL γ (y γ)
  refine ⟨∑ γ, x γ, Submodule.sum_mem _ fun γ _ =>
    mem_of_le2 V one mul (hx γ) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ)), fun γ => ?_⟩
  rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ γ), add_sub_right_comm]
  exact add_mem (h₁ γ) (Submodule.sum_mem _ fun γ' hγ' => h₀ γ' γ (Finset.ne_of_mem_erase hγ').symm)

end Graded

end ArithmeticResults.EllipticTorsionTheory.GradedJetApproximation
