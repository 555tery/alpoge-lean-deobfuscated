/- Reading edition
Shows basic frame sums are eigenvectors of a compatible automorphism with root of unity
eigenvalues and uses valuations of roots of unity to give positive order lower bounds.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain

section
variable {L : Type} [Field L] [NumberField L]

private theorem aut_coordinate_transform (σ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : σ (coordinateTransform2 u y) = coordinateTransform2 u (σ y) := by
  fin_cases u <;> simp [coordinateTransform2]

theorem fixed_of_mem_zpowers {γ h : L ≃ₐ[ℚ] L} {y : L} (hγ : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hs : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := MulAction.mem_stabilizer_iff.mpr hγ
  exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hs) hh)

theorem sum_range_shift_of_periodic {M : Type} [AddCommGroup M] (g : ℕ → M) (n : ℕ) (h : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  rw [h] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem basicIndex_frameValue_eq_sum {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : (unshiftedOrbitIndex π u i k).base_proof ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * coordinateTransform2 u (x ((π ^ j) i)) := by
  simp [unshiftedOrbitIndex, OrbitIndex.base_proof]

theorem zeta_pow_mul_aut_frameValue {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)}
    (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hact : RealizesPermutation ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((unshiftedOrbitIndex π u i k).base_proof ζ x) = (unshiftedOrbitIndex π u i k).base_proof ζ x := by
  have hπ : π ^ d.factorial = 1 := by
    have := pow_card_eq_one (x := π)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have h3 : (fun j : ℕ => ζ ^ (j * (k : ℕ)) * coordinateTransform2 u (x ((π ^ j) i))) d.factorial =
      (fun j : ℕ => ζ ^ (j * (k : ℕ)) * coordinateTransform2 u (x ((π ^ j) i))) 0 := by
    simp [pow_mul, hζ.pow_eq_one, hπ]
  rw [basicIndex_frameValue_eq_sum, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (sum_range_shift_of_periodic _ _ h3)
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [map_mul, map_pow, hact.1, aut_coordinate_transform, hact.2, pow_succ' π j, Equiv.Perm.mul_apply,
    show (j + 1) * (k : ℕ) = k + j * k by ring, pow_add, mul_assoc]

theorem valuation_root_of_unity_eq_one (w : pairConsistencyIndicator L) {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    w.valuation L ζ = 1 := by
  have : w.valuation L ζ ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff.mp this).resolve_right hn

theorem valuation_nat_cast_lt_one_iff_mem (w : pairConsistencyIndicator L) (m : ℕ) :
    w.valuation L (m : L) < 1 ↔ (m : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, w.valuation_lt_one_iff_mem]

theorem not_valuation_lt_one_of_coprime (w : pairConsistencyIndicator L) {q m : ℕ} (hq : Over w q) (hm : Nat.Coprime q m) :
    ¬ w.valuation L (m : L) < 1 := by
  intro h
  have hm' : (m : 𝓞 L) ∈ w.asIdeal := (valuation_nat_cast_lt_one_iff_mem w m).mp h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hab
    push_cast at this
    rw [← this]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hq.2) (w.asIdeal.mul_mem_left _ hm')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem valuation_one_sub_root_eq_one_of_coprime (w : pairConsistencyIndicator L) {q N : ℕ} (hq : Over w q) (hN : Nat.Coprime q N) (hNBound : N ≠ 0)
    {ω : L} (hω : ω ^ N = 1) (hOmega3 : ω ≠ 1) : w.valuation L (1 - ω) = 1 := by
  have hWitness : w.valuation L ω = 1 := valuation_root_of_unity_eq_one w hNBound hω
  have hle : w.valuation L (1 - ω) ≤ 1 :=
    ((w.valuation L).map_sub 1 ω).trans (max_le (by rw [map_one]) hWitness.le)
  by_contra hNonzero
  have hlt := lt_of_le_of_ne hle hNonzero
  apply not_valuation_lt_one_of_coprime w hq hN
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - ω ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hOmega3, hω, sub_self, zero_div, sub_zero]
    simp
  rw [hsum]
  refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
  have hfac : 1 - ω ^ j = (1 - ω) * ∑ t ∈ Finset.range j, ω ^ t := by
    linear_combination mul_geom_sum ω j
  have hs : w.valuation L (∑ t ∈ Finset.range j, ω ^ t) ≤ 1 :=
    (w.valuation L).map_sum_le fun t _ => by rw [map_pow, hWitness, one_pow]
  rw [hfac, map_mul]
  exact mul_lt_one_of_lt_of_le hlt hs

theorem ord_pos_of_valuation_lt_one {w : pairConsistencyIndicator L} {y : L} (hy : y ≠ 0) (hWitness : w.valuation L y < 1) : 0 < ord2 w y := by
  unfold ord2
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hWitness
  omega

theorem normOrder_pos_of_valuation_lt_one {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) (hWitness : w.valuation L y < 1) :
    0 < normalizedValue2 w q y := by
  unfold normalizedValue2
  have hqPos2 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
  have hqv : w.valuation L (q : L) < 1 := (valuation_nat_cast_lt_one_iff_mem w q).mpr hq.2
  exact div_pos (by exact_mod_cast ord_pos_of_valuation_lt_one hy hWitness) (by exact_mod_cast ord_pos_of_valuation_lt_one hqPos2 hqv)

theorem normalized_ord_pow (w : pairConsistencyIndicator L) (q : ℕ) {y : L} (hy : y ≠ 0) (n : ℕ) : normalizedValue2 w q (y ^ n) = n * normalizedValue2 w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  unfold normalizedValue2 ord2
  rw [map_pow, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

end

theorem base_frobenius_eigen : OrbitBaseOrderLowerBound := by
  intro hFixed2 L _ _ _ d ζ x w q γ π u i k e hζ hact
  refine ⟨zeta_pow_mul_aut_frameValue u i k hζ hact, fun hq hqAux hγ hk he hfix hint hNonzero => ?_⟩
  set ξ := (unshiftedOrbitIndex π u i k).base_proof ζ x with hξ
  have hEigen5 : ζ ^ (k : ℕ) * γ ξ = ξ := zeta_pow_mul_aut_frameValue u i k hζ hact
  have hNBound : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hValZeta : w.valuation L ζ = 1 := valuation_root_of_unity_eq_one w hNBound hζ.pow_eq_one
  have hValLeOne10 : w.valuation L ξ ≤ 1 := by
    rw [hξ, basicIndex_frameValue_eq_sum]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    rw [map_mul, map_pow, hValZeta, one_pow, one_mul]
    exact hint j
  have hRootNeOne : ζ ^ (k : ℕ) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk k.isLt
  have hcop : Nat.Coprime q d.factorial := (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun h => by
    rw [hq.1.dvd_factorial] at h
    omega
  have hPowFactorial : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ), pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := valuation_one_sub_root_eq_one_of_coprime w hq hcop hNBound hPowFactorial hRootNeOne
  have hValLtOne13 : w.valuation L ξ < 1 := by
    have h1 := hγ.1 ξ hValLeOne10
    have h2 : (1 - ζ ^ (k : ℕ)) * ξ = ζ ^ (k : ℕ) * (γ ξ - ξ) := by linear_combination -hEigen5
    have h3 : w.valuation L ((1 - ζ ^ (k : ℕ)) * ξ) < 1 := by
      rw [h2, map_mul, map_pow, hValZeta, one_pow, one_mul]
      exact h1
    rwa [map_mul, hunit, one_mul] at h3
  have hPowMem14 : ∀ n : ℕ, γ ^ n ∈ Subgroup.zpowers γ := fun n =>
    (Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) n
  have hGammaPowFix : (γ ^ e) ξ = ξ := by
    rw [hξ, basicIndex_frameValue_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, fixed_of_mem_zpowers hact.1 (hPowMem14 e), aut_coordinate_transform, hfix j]
  have hIterate : ∀ n : ℕ, ζ ^ ((k : ℕ) * n) * (γ ^ n) ξ = ξ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hZetaNorm : (γ ^ n) ζ = ζ := fixed_of_mem_zpowers hact.1 (hPowMem14 n)
      have h := congrArg (γ ^ n) hEigen5
      rw [map_mul, map_pow, hZetaNorm] at h
      rw [pow_succ γ n, AlgEquiv.mul_apply, mul_add, pow_add, mul_one, mul_assoc, h, ih]
  have hZetaPowMul : ζ ^ ((k : ℕ) * e) = 1 := by
    have h := hIterate e
    rw [hGammaPowFix] at h
    exact mul_right_cancel₀ hNonzero (h.trans (one_mul ξ).symm)
  have hGammaFixPow : γ (ξ ^ e) = ξ ^ e := by
    have h := congrArg (· ^ e) hEigen5
    rw [mul_pow, ← pow_mul, hZetaPowMul, one_mul] at h
    rw [map_pow]
    exact h
  have hInertia4 : ∀ h, ActsTriviallyOnResidueField2 w h → h (ξ ^ e) = ξ ^ e := fun h hh =>
    fixed_of_mem_zpowers hGammaFixPow (hγ.2 h hh)
  obtain ⟨n, hn⟩ := hFixed2 L w q (ξ ^ e) hq hInertia4
  rw [normalized_ord_pow w q hNonzero e] at hn
  have hpos := normOrder_pos_of_valuation_lt_one hq hNonzero hValLtOne13
  have heBound2 : (0 : ℝ) < e := by exact_mod_cast he
  have hnNonneg : (0 : ℝ) < n := by rw [← hn]; positivity
  have hn1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hnNonneg
    omega
  have hOneLeN2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_le_iff₀ heBound2]
  linarith

end ArithmeticCore.UniformSelection.PolyNorms
