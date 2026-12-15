/- Reading edition
Shows prime fibers force algebraic specialization, bounds iterated derivative coefficients
and growth iterates, and combines these to find a relation whose derivative is nonzero at
roots in suitable characteristic.
-/

module
public import P.Arithmetic.S.SpecializingMinimalPolynomialCharts
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.SpecializationChart
open MvPolynomial ArithmeticCore.V.Vojta
open scoped Nat

theorem aeval_eq_zero_of_prime_fibers {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (stableLead w u ω).IsPrime) (ω : ℂ)
    (hω : Polynomial.aeval ω Φ = 0) (r : Polynomial ℤ) (hr : Polynomial.aeval (aeval w u) r = 0) :
    Polynomial.aeval ω r = 0 := by
  by_contra hNonzero
  have hmem : castPoly2 ℂ (Polynomial.aeval u r) ∈ stableLead w u ω := by
    refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker]
    rw [← Polynomial.aeval_algHom_apply]
    exact hr
  have hGood2 : castPoly2 ℂ (Polynomial.aeval u r) = Polynomial.aeval (castPoly2 ℂ u) r :=
    (Polynomial.aeval_algHom_apply (castPoly2 ℂ (σ := ι)).toIntAlgHom u r).symm
  have hconst : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) = Polynomial.aeval (C ω : MvPolynomial ι ℂ) r :=
    (Polynomial.aeval_algHom_apply (C : ℂ →+* MvPolynomial ι ℂ).toIntAlgHom ω r).symm
  have hsub : castPoly2 ℂ (Polynomial.aeval u r) - C (Polynomial.aeval ω r) ∈ stableLead w u ω := by
    refine Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ?_)
    rw [hGood2, hconst, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  have hunit : IsUnit (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) := (Ne.isUnit hNonzero).map C
  have hCMem2 : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) ∈ stableLead w u ω := by
    simpa using (stableLead w u ω).sub_mem hmem hsub
  exact (hC ω hω).ne_top (Ideal.eq_top_of_isUnit_mem _ hCMem2 hunit)

theorem specializes_of_prime_fibers {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hΦ : Φ.Monic) (hPhiMem4 : Polynomial.aeval u Φ ∈ differenceChartEquations w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (stableLead w u ω).IsPrime) (k : Type) [Field k] (ω : k)
    (hω : Polynomial.aeval ω Φ = 0) : PreservesIntegerPolynomialRoots (aeval w u) ω := by
  intro r hr
  set f : ℤ →+* ℂ := algebraMap ℤ ℂ
  have hsplit := (IsAlgClosed.splits (Φ.map f)).eq_prod_roots_of_monic (hΦ.map f)
  have hdvd : Φ ∣ r ^ (Φ.map f).roots.card := by
    rw [← Polynomial.map_dvd_map f f.injective_int hΦ]
    have h1 : ((Φ.map f).roots.map fun a => Polynomial.X - Polynomial.C a).prod ∣
        ((Φ.map f).roots.map fun _ => r.map f).prod := by
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a ha => ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      refine aeval_eq_zero_of_prime_fibers w u Φ hC a ?_ r hr
      rw [Polynomial.mem_roots (hΦ.map f).ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at ha
      exact ha
    rw [Multiset.map_const', Multiset.prod_replicate, ← hsplit] at h1
    rwa [Polynomial.map_pow]
  have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hω
  rw [map_pow] at h0
  exact eq_zero_of_pow_eq_zero h0

def toUnitMvPoly (p : Polynomial ℤ) : MvPolynomial Unit ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X () ^ i

theorem aeval_toUnitMvPoly {S : Type} [CommRing S] (p : Polynomial ℤ) (x : Unit → S) :
    aeval x (toUnitMvPoly p) = Polynomial.aeval (x ()) p := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [toUnitMvPoly, map_sum, zsmul_eq_mul]

theorem bounded_toUnitMvPoly (p : Polynomial ℤ) (n : ℕ) (hDegLe60 : p.natDegree ≤ n)
    (hc : ∀ i, (p.coeff i).natAbs ≤ 2 ^ n) : Bounded2 (3 * n + 1) (toUnitMvPoly p) := by
  have hX : Bounded2 1 (X () : MvPolynomial Unit ℤ) := (polynomial_bound_properties2 Unit Unit 0 0 0 0).2.2.1 ()
  have hPointwise : ∀ i ∈ Finset.range (p.natDegree + 1),
      Bounded2 (2 * n) ((fun j => C (p.coeff j) * X () ^ j : ℕ → MvPolynomial Unit ℤ) i) := by
    intro i hi
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    have hC2 : Bounded2 n (C (p.coeff i) : MvPolynomial Unit ℤ) :=
      (polynomial_bound_properties2 Unit Unit n 0 0 0).2.2.2.1 _ (hc i)
    have hPowBound8 : Bounded2 (i * 1) ((X () : MvPolynomial Unit ℤ) ^ i) :=
      (polynomial_bound_properties2 Unit Unit 1 0 (X ()) 0).2.2.2.2.2.2.2.1 hX i
    have hProdBound := (polynomial_bound_properties2 Unit Unit n (i * 1) (C (p.coeff i)) (X () ^ i)).2.2.2.2.2.2.1 hC2 hPowBound8
    exact (polynomial_bound_properties2 Unit Unit (n + i * 1) (2 * n) _ 0).1 (by omega) hProdBound
  have hsum := ((polynomial_bound_properties2 Unit ℕ (2 * n) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.range (p.natDegree + 1)) _ hPointwise).1
  rw [Finset.card_range] at hsum
  exact (polynomial_bound_properties2 Unit Unit _ (3 * n + 1) (toUnitMvPoly p) 0).1 (by omega) hsum

theorem iterate_derivative_coeff_bound (Φ : Polynomial ℤ) (g m i : ℕ) (hDegLe60 : Φ.natDegree ≤ g)
    (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) :
    ((Polynomial.derivative^[m] Φ).coeff i).natAbs ≤ 2 ^ (g * g + g) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  by_cases h : i + m ≤ Φ.natDegree
  · have hg : g < 2 ^ g := Nat.lt_two_pow_self
    have h1 : (i + m).descFactorial m ≤ 2 ^ (g * g) :=
      calc (i + m).descFactorial m ≤ (i + m) ^ m := Nat.descFactorial_le_pow _ _
        _ ≤ (2 ^ g) ^ m := Nat.pow_le_pow_left (by omega) m
        _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
        _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    calc (i + m).descFactorial m * (Φ.coeff (i + m)).natAbs ≤ 2 ^ (g * g) * 2 ^ g :=
          Nat.mul_le_mul h1 (hcoeff _)
      _ = 2 ^ (g * g + g) := (pow_add 2 _ _).symm
  · rw [not_le] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    simp

theorem aeval_top_derivative_ne_zero {K : Type} [Field K] [CharZero K] (Φ : Polynomial ℤ)
    (hΦ : Φ.Monic) (x : K) : Polynomial.aeval x (Polynomial.derivative^[Φ.natDegree] Φ) ≠ 0 := by
  have hDegLe60 : (Polynomial.derivative^[Φ.natDegree] Φ).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative _ _).trans (by simp)
  rw [Polynomial.eq_C_of_natDegree_le_zero hDegLe60, Polynomial.coeff_iterate_derivative, zero_add,
    hΦ.coeff_natDegree, Nat.descFactorial_self]
  simp [Nat.factorial_ne_zero]

theorem aeval_ne_zero_of_specializes {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {ζ : K} {ω : L}
    (hζ : IsIntegral ℤ ζ) (hConj14 : PreservesIntegerPolynomialRoots ζ ω) (q : Polynomial ℤ) (hq : Polynomial.aeval ζ q ≠ 0) :
    Polynomial.aeval ω q ≠ 0 := by
  intro hOmegaSpec3
  have hInt6 : IsIntegral ℚ ζ := hζ.tower_top
  have hMin2 : minpoly ℚ ζ = (minpoly ℤ ζ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ
  have hOmega2 : Polynomial.aeval ω (minpoly ℚ ζ) = 0 := by
    rw [hMin2, Polynomial.aeval_map_algebraMap]
    exact hConj14 _ (minpoly.aeval ℤ ζ)
  have heq : minpoly ℚ ζ = minpoly ℚ ω :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hInt6) hOmega2 (minpoly.monic hInt6)
  have hdvd : minpoly ℚ ω ∣ q.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ ω (by rw [Polynomial.aeval_map_algebraMap]; exact hOmegaSpec3)
  apply hq
  rw [← Polynomial.aeval_map_algebraMap ℚ]
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (heq ▸ hdvd) (minpoly.aeval ℚ ζ)

theorem growth_iterate_nine_bound {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : 3 * (g * g + g) + 3 ≤ G^[9] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g * g ≤ G^[1] g := hG.val_prod_le_add h0 h0
  have h2 : g * g + g ≤ G^[2] g := hG.val_add_le (hG.up h1 (by norm_num)) (hG.up h0 (by norm_num))
  have hPowLe7 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have h3 : 3 * (g * g + g) ≤ G^[3] g := hG.val_prod_le_add hPowLe7 h2
  have h4 : 3 * (g * g + g) + 3 ≤ G^[4] g := hG.val_add_le h3 (hG.up hPowLe7 (by norm_num))
  exact h4.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)

theorem exists_annihilator_with_derivative_ne_zero (G : ℕ → ℕ) (hG : Good G) (hS : TranscendenceBasisAlgSize G) (hL : PolynomialBoundProperties2 G) (E : IndependentParameterField) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (Φ : Polynomial ℤ) (hw : E.StructuralData g w) (hu : Bounded2 g u)
    (hΦ : Φ.Monic) (hDegLe60 : Φ.natDegree ≤ g) (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g)
    (hPhiMem4 : Polynomial.aeval u Φ ∈ differenceChartEquations w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (stableLead w u ω).IsPrime) :
    ∃ c : Polynomial ℤ, Polynomial.aeval (aeval w u) c = 0 ∧ ∀ (k : Type) [Field k] (ω : k),
      ((G^[10] g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → Polynomial.aeval ω (Polynomial.derivative c) ≠ 0 := by
  classical
  have hAevalPhi : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact hPhiMem4
  have hint : IsIntegral ℤ (aeval w u) := ⟨Φ, hΦ, hAevalPhi⟩
  have hex : ∃ m, Polynomial.aeval (aeval w u) (Polynomial.derivative^[m] Φ) ≠ 0 :=
    ⟨Φ.natDegree, aeval_top_derivative_ne_zero Φ hΦ _⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0] at hspec
    exact hspec hAevalPhi
  refine ⟨Polynomial.derivative^[Nat.find hex - 1] Φ, ?_, ?_⟩
  · by_contra hNonzero
    have := Nat.find_min' hex hNonzero
    omega
  have hDerivative : Polynomial.derivative (Polynomial.derivative^[Nat.find hex - 1] Φ) =
      Polynomial.derivative^[Nat.find hex] Φ := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
  rw [hDerivative]
  set D := Polynomial.derivative^[Nat.find hex] Φ with hD
  have hDNeZero : Polynomial.aeval (aeval w u) D ≠ 0 := Nat.find_spec hex
  have hNoCommonZero : ∀ x : Unit → ℂ, ∃ j, aeval x (![toUnitMvPoly Φ, toUnitMvPoly D] j) ≠ 0 := by
    intro x
    by_cases hx : Polynomial.aeval (x ()) Φ = 0
    · refine ⟨1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, aeval_toUnitMvPoly]
      exact aeval_ne_zero_of_specializes hint (specializes_of_prime_fibers w u Φ hΦ hPhiMem4 hC ℂ (x ()) hx) D hDNeZero
    · exact ⟨0, by simpa [aeval_toUnitMvPoly] using hx⟩
  have hBounded6 : Bounded2 (3 * (g * g + g) + 3) (toUnitMvPoly Φ) :=
    (polynomial_bound_properties2 Unit Unit _ _ (toUnitMvPoly Φ) 0).1 (by omega)
      (bounded_toUnitMvPoly Φ (g * g + g) (by omega)
        fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hbBound2 : Bounded2 (3 * (g * g + g) + 3) (toUnitMvPoly D) :=
    (polynomial_bound_properties2 Unit Unit _ _ (toUnitMvPoly D) 0).1 (by omega)
      (bounded_toUnitMvPoly D (g * g + g) ((Polynomial.natDegree_iterate_derivative _ _).trans (by omega))
        fun i => iterate_derivative_coeff_bound Φ g _ i hDegLe60 hcoeff)
  have hmem := hL.2.2.2.1 (3 * (g * g + g) + 3) Unit (Fin 2) ![toUnitMvPoly Φ, toUnitMvPoly D]
    (by simp) (by intro j; fin_cases j; exacts [hBounded6, hbBound2]) hNoCommonZero
  intro k _ ω hFactor2 hW14 hz
  have hle : Ideal.span (Set.range ![toUnitMvPoly Φ, toUnitMvPoly D]) ≤
      RingHom.ker (aeval (fun _ : Unit => ω) : MvPolynomial Unit ℤ →ₐ[ℤ] k) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    fin_cases j <;> simp [aeval_toUnitMvPoly, hW14, hz]
  have h0 : (((G (3 * (g * g + g) + 3))! : ℕ) : k) = 0 := by
    have := (RingHom.mem_ker).1 (hle hmem)
    simpa using this
  apply hFactor2
  have hs : G (3 * (g * g + g) + 3) ≤ G^[10] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 (growth_iterate_nine_bound hG g)
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hs
  rw [hq, Nat.cast_mul, h0, zero_mul]

end ArithmeticCore.Specialization12.SpecializationChart
