/- Reading edition
Combines bounds for field operations and block polynomials to control the numerators and
denominators of orbit sums and orbit values from bounded conjugate lifts.
-/

module
public import P.Arithmetic.E.EliminationTreeFrameworkStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial IntermediateField

private def partialSumBound (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), f k

private theorem partial_sum_bound_monotone (f : ℕ → ℕ) : Monotone (partialSumBound f) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private theorem le_partial_sum_bound (f : ℕ → ℕ) (n : ℕ) : f n ≤ partialSumBound f n :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

def orbitInputBound (G : ℕ → ℕ) (b : ℕ) : ℕ := 2 * b + 1 + G b

def orbitQuotientBound (PartialHomomorphisms AnalyticDeformation : ℕ → ℕ) (b : ℕ) : ℕ := PartialHomomorphisms (orbitInputBound AnalyticDeformation b)

theorem small_of_small_two {σ : Type} {X n m : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : Small2 2 n P)
    (hnm : n ≤ m) : Small2 X m P :=
  ⟨h.1.trans hnm, h.2.trans ((Nat.pow_le_pow_left hX n).trans (Nat.pow_le_pow_right (by omega) hnm))⟩

theorem integral_size_of_norm_le_one {X b s : ℕ} (hX : 2 ≤ X) {y : IntegralFunctionRing s} (h : ∀ χ : IntegralFunctionRing s →+* ℂ, ‖χ y‖ ≤ 1) :
    HasComplexGrowthBound X b y := by
  intro χ r hr _
  refine (h χ).trans (one_le_pow₀ ?_)
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem has_small_quotient_mono (hH : ComplexGrowthBoundProperties) {X a b s : ℕ} (hX : 2 ≤ X) {K : IntermediateFunctionField s} {f : K} (h : HasBoundedFractionRepresentation X a f)
    (hab : a ≤ b) : HasBoundedFractionRepresentation X b f := by
  obtain ⟨y, z, hy, hz, hyHeight, hHEval2, hZNonneg3, hf⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 hyHeight hab, (hH s X a b z z hX).1 hHEval2 hab, hZNonneg3, hf⟩

private theorem has_small_quotient_one {X b s : ℕ} (hX : 2 ≤ X) (K : IntermediateFunctionField s) : HasBoundedFractionRepresentation X b (1 : K) :=
  ⟨1, 1, by simp, by simp, integral_size_of_norm_le_one hX fun χ => by simp,
    integral_size_of_norm_le_one hX fun χ => by simp, one_ne_zero, by simp⟩

theorem hasSmallQuotient_nonzeroOrOne {X b s : ℕ} (hX : 2 ≤ X) {K : IntermediateFunctionField s} {f : K} (h : HasBoundedFractionRepresentation X b f) : HasBoundedFractionRepresentation X b (nonzeroOrOne f) := by
  unfold nonzeroOrOne
  split_ifs
  · exact has_small_quotient_one hX K
  · exact h

theorem integral_over_fraction_field {s : ℕ} (Θ : IntegralFunctionRing s) : IsIntegral (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s) :=
  ((mem_integralClosure_iff (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s)).1 Θ.2).tower_top

theorem theta_field_finrank_le_minpoly_nat_degree {s : ℕ} (Θ : IntegralFunctionRing s) :
    Module.finrank (RationalFunctionField4 s) (ThetaField Θ) ≤ (minpoly (IntegerPolynomialRing s) Θ).natDegree := by
  have hi : IsIntegral (IntegerPolynomialRing s) (Θ : FunctionFieldAlgebraicClosure s) := (mem_integralClosure_iff (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s)).1 Θ.2
  rw [ThetaField, adjoin.finrank (integral_over_fraction_field Θ)]
  have hm := minpoly.monic hi
  have hp : ((minpoly (IntegerPolynomialRing s) (Θ : FunctionFieldAlgebraicClosure s)).map (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s))) ≠ 0 :=
    (hm.map _).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (RationalFunctionField4 s) (Θ : FunctionFieldAlgebraicClosure s) hp
    (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have := Polynomial.natDegree_le_natDegree hd
  rw [hm.natDegree_map] at this
  have heq : minpoly (IntegerPolynomialRing s) (Θ : FunctionFieldAlgebraicClosure s) = minpoly (IntegerPolynomialRing s) Θ :=
    minpoly.algebraMap_eq Subtype.val_injective Θ
  rwa [heq] at this

theorem root_of_unity_has_small_quotient {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : IntegralSpecializationData X b₀ s d t c) :
    HasBoundedFractionRepresentation X b 𝔽.rootOfUnity2 := by
  have hζ : HasComplexGrowthBound X b 𝔽.ζ := integral_size_of_norm_le_one hX fun χ => by
    have h1 : ‖χ 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).1 h1).le
  exact ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simp, hζ, integral_size_of_norm_le_one hX fun χ => by simp, one_ne_zero,
    by simp [IntegralSpecializationData.rootOfUnity2]⟩

theorem conjugate_has_small_quotient {X b₀ s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : IntegralSpecializationData X b₀ s d t c)
    (i : Fin d) : HasBoundedFractionRepresentation X b₀ (𝔽.conj i) := by
  have hcast : ((𝔽.g₀ : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) = (𝔽.g₀ : FunctionFieldAlgebraicClosure s) := by simp
  have hZNonneg3 : (𝔽.g₀ : IntegralFunctionRing s) ≠ 0 := by
    intro h
    have := congrArg 𝔽.χ h
    rw [map_intCast, map_zero, Int.cast_eq_zero] at this
    exact 𝔽.hg.1 this
  have hg0 : (𝔽.g₀ : FunctionFieldAlgebraicClosure s) ≠ 0 := by
    rw [← hcast]
    exact fun h => hZNonneg3 (Subtype.ext h)
  have hGH2 : HasComplexGrowthBound X b₀ (𝔽.g₀ : IntegralFunctionRing s) := by
    intro χ r hr _
    rw [map_intCast, Complex.norm_intCast]
    have h1 : |(𝔽.g₀ : ℝ)| ≤ (X : ℝ) ^ b₀ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast 𝔽.hg.2
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  refine ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hcast]; exact intCast_mem _ _, (𝔽.hy i).2.1, hGH2, hZNonneg3, ?_⟩
  rw [hcast]
  simp only [IntegralSpecializationData.conj, IntermediateField.coe_div, SubringClass.coe_intCast]
  exact div_mul_cancel₀ _ hg0

theorem orbit_base_and_val_small_quotient (hH : ComplexGrowthBoundProperties) (hG : CoordinateDerivationsExist) {PartialHomomorphisms AnalyticDeformation : ℕ → ℕ} (hF : BoundedFractionOperations PartialHomomorphisms)
    (hS : BoundedBlockPolynomials AnalyticDeformation) (hGAux3 : Monotone AnalyticDeformation) {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ}
    (𝔽 : IntegralSpecializationData X b₀ s d t c) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hs : s ≤ b) (hd : d ≤ b) (a : OrbitIndex d) :
    HasBoundedFractionRepresentation X (orbitQuotientBound PartialHomomorphisms AnalyticDeformation b) (a.base_proof 𝔽.rootOfUnity2 𝔽.conj) ∧
      HasBoundedFractionRepresentation X (orbitQuotientBound PartialHomomorphisms AnalyticDeformation b) (a.val 𝔽.rootOfUnity2 𝔽.conj) := by
  haveI : FiniteDimensional (RationalFunctionField4 s) (ThetaField 𝔽.Θ) := adjoin.finiteDimensional (integral_over_fraction_field 𝔽.Θ)
  obtain ⟨𝒟⟩ := hG s (ThetaField 𝔽.Θ)
  have hbBound : b ≤ orbitInputBound AnalyticDeformation b := by unfold orbitInputBound; omega
  have hPartitionAux := hF X (orbitInputBound AnalyticDeformation b) s (ThetaField 𝔽.Θ) 𝒟 hX (hs.trans hbBound)
    ((theta_field_finrank_le_minpoly_nat_degree 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans hbBound)))
  obtain ⟨P, P', hP, hP', hRealization⟩ := hS d a
  have hDerivAux5 := hRealization (ThetaField 𝔽.Θ) 𝔽.rootOfUnity2 𝔽.conj
  have hconj : ∀ i, HasBoundedFractionRepresentation X (orbitInputBound AnalyticDeformation b) (𝔽.conj i) := fun i =>
    has_small_quotient_mono hH hX (conjugate_has_small_quotient hX 𝔽 i) (hb₀.trans hbBound)
  have hargs : ∀ o : Option (Fin d × Bool), HasBoundedFractionRepresentation X (orbitInputBound AnalyticDeformation b)
      (o.elim 𝔽.rootOfUnity2 fun p => if p.2 then (𝔽.conj p.1)⁻¹ else 𝔽.conj p.1) := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact root_of_unity_has_small_quotient hX 𝔽
    · exact hconj i
    · exact (hPartitionAux.1 _ (hconj i)).1
  have hcard : Fintype.card (Option (Fin d × Bool)) ≤ orbitInputBound AnalyticDeformation b := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, orbitInputBound]
    omega
  have hValueBound2 : AnalyticDeformation d ≤ orbitInputBound AnalyticDeformation b := (hGAux3 hd).trans (by unfold orbitInputBound; omega)
  refine ⟨?_, ?_⟩
  · rw [← hDerivAux5.1]
    exact hPartitionAux.2.2 _ _ P hcard hargs (small_of_small_two hX hP hValueBound2)
  · rw [← hDerivAux5.2]
    exact hPartitionAux.2.2 _ _ P' hcard hargs (small_of_small_two hX hP' hValueBound2)

end ArithmeticCore.UniformSelection.PolyNorms

open ArithmeticCore.UniformSelection.PolyNorms in
theorem ArithmeticCore.UniformSelection.PolyNorms.orbit_bounds_of_field_and_block_bounds : ArithmeticCore.UniformSelection.PolyNorms.FrameSmallnessReduction := by
  rintro hH hG ⟨PartialHomomorphisms, hGBound2⟩ ⟨AnalyticDeformation, hGAux3⟩
  refine ⟨orbitQuotientBound (partialSumBound PartialHomomorphisms) (partialSumBound AnalyticDeformation), fun G _ hGLe => ?_⟩
  have hF := hGBound2 _ (partial_sum_bound_monotone PartialHomomorphisms) (le_partial_sum_bound PartialHomomorphisms)
  have hS := hGAux3 _ (partial_sum_bound_monotone AnalyticDeformation) (le_partial_sum_bound AnalyticDeformation)
  intro X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  obtain ⟨h1, h2⟩ := orbit_base_and_val_small_quotient hH hG hF hS (partial_sum_bound_monotone AnalyticDeformation) 𝔽 hX hb₀ hs hd a
  exact ⟨has_small_quotient_mono hH hX (hasSmallQuotient_nonzeroOrOne hX h2) (hGLe b), has_small_quotient_mono hH hX (hasSmallQuotient_nonzeroOrOne hX h1) (hGLe b)⟩
