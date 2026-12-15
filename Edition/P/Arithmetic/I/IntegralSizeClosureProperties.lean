/- Reading edition
Proves that integral size bounds persist under increasing exponents, negation, addition,
multiplication, evaluation of small polynomials, and suitable algebra automorphisms.
-/

module
public import P.Arithmetic.I.IntegralSizeAndDerivationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms

theorem two_le_nat_cast_mul_of_one_le {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : 2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem ring_hom_eq_aeval_image_X {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A) (P : MvPolynomial σ ℤ) :
    f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P := by
  induction P using MvPolynomial.induction_on
  · exact (RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C) (algebraMap ℤ A)) _).trans
      (MvPolynomial.aeval_C _ _).symm
  · simp_all
  · simp_all

theorem norm_aeval_le_coeff_l1_norm_mul_pow {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ} {a : ℕ}
    (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (coeffNatAbsSum5 P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, coeffNatAbsSum5, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd' : ∑ i ∈ d.support, d i ≤ a := (MvPolynomial.le_totalDegree hd).trans hP
  have hc : ∀ c : ℤ, ‖algebraMap ℤ ℂ c‖ = (c.natAbs : ℝ) := fun c => by
    simp [Nat.cast_natAbs]
  rw [norm_mul, norm_prod, hc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by
      gcongr with i
      exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR hd'

namespace HasComplexGrowthBound
variable {X a b s : ℕ} {y y' : IntegralFunctionRing s}

theorem mono (h : HasComplexGrowthBound X a y) (hX : 2 ≤ X) (hab : a ≤ b) : HasComplexGrowthBound X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [two_le_nat_cast_mul_of_one_le hX hr]) hab)

theorem neg2 (h : HasComplexGrowthBound X b y) : HasComplexGrowthBound X b (-y) := by
  intro χ r hr ht
  rw [map_neg, norm_neg]
  exact h χ r hr ht

theorem add (h : HasComplexGrowthBound X a y) (h' : HasComplexGrowthBound X b y') (hX : 2 ≤ X) : HasComplexGrowthBound X (max a b + 1) (y + y') := by
  intro χ r hr ht
  have h2 := two_le_nat_cast_mul_of_one_le hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have hScaledLe := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : HasComplexGrowthBound X a y) (h' : HasComplexGrowthBound X b y') : HasComplexGrowthBound X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem int_poly_embed_of_small (hX : 2 ≤ X) {P : IntegerPolynomialRing s} (hP : Small2 X b P) : HasComplexGrowthBound X b (integralClosureInclusion P) := by
  intro χ r hr ht
  rw [show χ (integralClosureInclusion P) = _ from ring_hom_eq_aeval_image_X (χ.comp integralClosureInclusion) P]
  refine (norm_aeval_le_coeff_l1_norm_mul_pow P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem aeval_of_small (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → IntegralFunctionRing s} (hP : Small2 X a P)
    (hWitness : ∀ i, HasComplexGrowthBound X b (v i)) : HasComplexGrowthBound X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [two_le_nat_cast_mul_of_one_le hX hr]
  have hR : 1 ≤ ((X : ℝ) * r) ^ b := one_le_pow₀ h1
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using ring_hom_eq_aeval_image_X (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (norm_aeval_le_coeff_l1_norm_mul_pow P _ hR (fun i => hWitness i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have hPBound : (coeffNatAbsSum5 P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (coeffNatAbsSum5 P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right hPBound (pow_nonneg (by linarith) _)

theorem conjugate2 (h : HasComplexGrowthBound X b y) (φ : FunctionFieldAlgebraicClosure s ≃ₐ[RationalFunctionField4 s] FunctionFieldAlgebraicClosure s) (hφ : IsIntegral (IntegerPolynomialRing s) (φ y)) :
    HasComplexGrowthBound X b (⟨φ y, hφ⟩ : IntegralFunctionRing s) := by
  intro χ r hr ht
  let f : IntegralFunctionRing s →ₐ[IntegerPolynomialRing s] FunctionFieldAlgebraicClosure s :=
    ((φ : FunctionFieldAlgebraicClosure s →ₐ[RationalFunctionField4 s] FunctionFieldAlgebraicClosure s).restrictScalars (IntegerPolynomialRing s)).comp
      (integralClosure (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s)).val
  let ψ : IntegralFunctionRing s →ₐ[IntegerPolynomialRing s] IntegralFunctionRing s := f.codRestrict (integralClosure (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s)) fun w =>
    IsIntegral.map ((φ : FunctionFieldAlgebraicClosure s →ₐ[RationalFunctionField4 s] FunctionFieldAlgebraicClosure s).restrictScalars (IntegerPolynomialRing s)) w.2
  have hψ : ∀ p, ψ (integralClosureInclusion p) = integralClosureInclusion p := fun p => ψ.commutes p
  have := h (χ.comp (ψ : IntegralFunctionRing s →+* IntegralFunctionRing s)) r hr fun i => by
    show ‖χ (ψ (integralClosureInclusion (MvPolynomial.X i)))‖ ≤ r
    rw [hψ]
    exact ht i
  exact this

end HasComplexGrowthBound

theorem log_house_properties2 : ComplexGrowthBoundProperties := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.neg2, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => HasComplexGrowthBound.int_poly_embed_of_small hX hP, fun ι P v hP hWitness => HasComplexGrowthBound.aeval_of_small hX hP hWitness,
    fun φ hφ h => h.conjugate2 φ hφ⟩

end ArithmeticCore.UniformSelection.PolyNorms
