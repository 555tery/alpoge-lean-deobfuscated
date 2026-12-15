/- Reading edition
Proves existence of a Taylor expansion ring map into power series built from iterated
derivations, with coefficient valuations bounded by powers of the valuation of ℓ.
-/

module
public import P.AbelianHeights.I.IteratedDerivationBasics
public import P.AbelianHeights.F.FactorialValuationBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
open NumberField IsDedekindDomain
open scoped Nat

theorem taylor_expansion_exists_holds : taylorExpansionExists := by
  intro L K _ _ _ _ g l E w R u D ev hl hEvSpec hR hUnitSpec hDerivSpec hstab
  classical
  have hmem := iteratedDerivation_mem R D hstab
  let restrictedDeriv : (Fin g →₀ ℕ) → R → R := fun α r => ⟨iteratedDerivation2 D α r, hmem α r r.2⟩
  have hRestrictedDerivCoe : ∀ α r, (restrictedDeriv α r : K) = iteratedDerivation2 D α r := fun _ _ => rfl
  let fac : (Fin g →₀ ℕ) → L := fun α => (l : L) ^ (2 * α.degree) / ∏ j, ((α j)! : L)
  have hFacNe : ∀ α : Fin g →₀ ℕ, (∏ j, ((α j)! : L)) ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hFacZero : fac 0 = 1 := by simp [fac]
  have hAntidiagonal : ∀ (α : Fin g →₀ ℕ) (p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)), p ∈ Finset.antidiagonal α →
      ((∏ j, (α j).choose (p.1 j) : ℕ) : L) * fac α = fac p.1 * fac p.2 := by
    intro α p hp
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    have key : ∀ j, ((p.1 j + p.2 j).choose (p.1 j) : L) * (((p.1 j)! : L) * ((p.2 j)! : L)) =
        ((p.1 j + p.2 j)! : L) := by
      intro j
      rw [← mul_assoc]
      have := Nat.add_choose_mul_factorial_mul_factorial (p.1 j) (p.2 j)
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this
    have hChooseFac : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) * ((∏ j, ((p.1 j)! : L)) * ∏ j, ((p.2 j)! : L)) =
        ∏ j, ((p.1 j + p.2 j)! : L) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => key j
    have hc0 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have h1 := hFacNe p.1
    have h2 := hFacNe p.2
    simp only [fac, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_prod]
    rw [← hChooseFac, mul_add, pow_add]
    field_simp
  let toSeries : R → MvPowerSeries (Fin g) L := fun r => fun α => ev (restrictedDeriv α r) * fac α
  have hCoeffSeries : ∀ r α, MvPowerSeries.coeff α (toSeries r) = ev (restrictedDeriv α r) * fac α := fun _ _ => rfl
  let τ : R →+* MvPowerSeries (Fin g) L :=
    { toFun := toSeries
      map_one' := by
        refine MvPowerSeries.ext fun α => ?_
        rw [MvPowerSeries.coeff_one, hCoeffSeries]
        split_ifs with h0
        · subst h0
          have : restrictedDeriv 0 1 = 1 := Subtype.ext (by simp [hRestrictedDerivCoe, iteratedDerivation_zero])
          rw [this, map_one, hFacZero, mul_one]
        · have : restrictedDeriv α 1 = 0 :=
            Subtype.ext (by simpa [hRestrictedDerivCoe] using iteratedDerivation_eq_zero_of_const D (fun j => (D j).map_one_eq_zero) h0)
          rw [this, map_zero, zero_mul]
      map_mul' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (toSeries (r * s)) = MvPowerSeries.coeff α (toSeries r * toSeries s)
        rw [MvPowerSeries.coeff_mul, hCoeffSeries]
        simp only [hCoeffSeries]
        have hL : restrictedDeriv α (r * s) = ∑ p ∈ Finset.antidiagonal α,
            ((∏ j, (α j).choose (p.1 j) : ℕ) : R) * (restrictedDeriv p.1 r * restrictedDeriv p.2 s) := by
          apply Subtype.ext
          push_cast
          simpa [hRestrictedDerivCoe] using leibniz_multi_formula_holds L K g D α (r : K) (s : K)
        rw [hL, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [map_mul, map_mul, map_natCast]
        linear_combination (ev (restrictedDeriv p.1 r) * ev (restrictedDeriv p.2 s)) * hAntidiagonal α p hp
      map_zero' := by
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (toSeries 0) = _
        rw [hCoeffSeries]
        have : restrictedDeriv α 0 = 0 := Subtype.ext (by simp [hRestrictedDerivCoe])
        rw [this, map_zero, zero_mul, map_zero]
      map_add' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (toSeries (r + s)) = MvPowerSeries.coeff α (toSeries r + toSeries s)
        rw [map_add, hCoeffSeries, hCoeffSeries, hCoeffSeries]
        have : restrictedDeriv α (r + s) = restrictedDeriv α r + restrictedDeriv α s := Subtype.ext (by simp [hRestrictedDerivCoe])
        rw [this, map_add, add_mul] }
  have hcoeff : ∀ r α, MvPowerSeries.coeff α (τ r) = ev (restrictedDeriv α r) * fac α := fun _ _ => rfl
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro c h hc
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, MvPowerSeries.coeff_C]
    split_ifs with h0
    · subst h0
      have : restrictedDeriv 0 ⟨_, h⟩ = ⟨_, h⟩ := Subtype.ext (by simp [hRestrictedDerivCoe, iteratedDerivation_zero])
      obtain ⟨h', hRSpec⟩ := hR c hc
      rw [this, hFacZero, mul_one]
      exact hRSpec
    · have : restrictedDeriv α ⟨_, h⟩ = 0 := Subtype.ext (by
        simpa [hRestrictedDerivCoe] using iteratedDerivation_eq_zero_of_const D (fun j => (D j).map_algebraMap c) h0)
      rw [this, map_zero, zero_mul]
  · intro i
    have hx : ∀ j k, D k (D j (u i : K)) = 0 := by
      intro j k
      rw [hDerivSpec]
      split_ifs <;> simp [Derivation.leibniz_pow, Derivation.map_natCast]
    have hsne : ∀ j : Fin g, (Finsupp.single j 1 : Fin g →₀ ℕ) ≠ 0 := fun j =>
      Finsupp.single_ne_zero.2 one_ne_zero
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    by_cases h0 : α = 0
    · subst h0
      have : restrictedDeriv 0 (u i) = u i := Subtype.ext (by simp [hRestrictedDerivCoe, iteratedDerivation_zero])
      rw [this, hFacZero, if_pos rfl, if_neg (hsne i).symm]
      ring
    by_cases h1 : α.degree = 1
    · obtain ⟨j, rfl⟩ := exists_eq_single_one_of_degree_eq_one h1
      have hFacSingle : (∏ k, (((Finsupp.single j 1 : Fin g →₀ ℕ) k)! : L)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          rw [Finsupp.single_apply]
          split_ifs <;> simp
      have hFacSingleEq : fac (Finsupp.single j 1) = (l : L) ^ 2 := by
        simp only [fac, hFacSingle, Finsupp.degree_single, div_one, mul_one]
      have hDerivSingle : restrictedDeriv (Finsupp.single j 1) (u i) = if i = j then (l : R) ^ E else 0 := by
        apply Subtype.ext
        rw [hRestrictedDerivCoe, iteratedDerivation_single_one, hDerivSpec]
        split_ifs <;> simp
      rw [hDerivSingle, hFacSingleEq, if_neg h0]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, map_pow, map_natCast]
        ring
      · rw [if_neg hij, if_neg (fun h => hij ((Finsupp.single_left_inj one_ne_zero).1 h).symm), map_zero]
        ring
    · have h2 : 2 ≤ α.degree := by
        have : α.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff _).1 h)
        omega
      have : restrictedDeriv α (u i) = 0 := Subtype.ext (by
        simpa [hRestrictedDerivCoe] using iteratedDerivation_eq_zero_of_second_vanish D hx h2)
      have hAlphaNe : α ≠ Finsupp.single i 1 := fun h => h1 (by rw [h, Finsupp.degree_single])
      rw [this, map_zero, zero_mul, if_neg h0, if_neg hAlphaNe]
      ring
  · intro r α
    rw [hcoeff, map_mul]
    have hpos : 0 < w.valuation L (∏ j, ((α j)! : L)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hFacNe α))
    calc w.valuation L (ev (restrictedDeriv α r)) * w.valuation L (fac α) ≤ 1 * w.valuation L (l : L) ^ α.degree := by
          refine mul_le_mul' (hUnitSpec _) ?_
          simp only [fac, map_div₀]
          exact (div_le_iff₀ hpos).2 (factorial_valuation_bound_holds L g l w hl hEvSpec α)
      _ = _ := one_mul _

end ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
