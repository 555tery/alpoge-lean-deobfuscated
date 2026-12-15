/- Reading edition
Derives a chain rule for bivariate chart evaluations and proves closure under normalized
differentiation when the defining relation has invertible evaluated derivative.
-/

import P.Arithmetic.I.IntegralTracesAndMinimalPolynomialLifts

noncomputable section
namespace ArithmeticCore.Pipeline.DiscriminantBasis
open coordinateData.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {m : ℕ}

omit [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem exists_derivation_val_decomposition (c : GaussianRayAgreement K L m) (d : Derivation K L L) (H : K[X][Y]) :
    ∃ α ∈ c.ring ⊤, d (c.val H) = α * d c.φ + c.val (derivative H) * d c.z := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨α, hα, e⟩ := hp
    obtain ⟨β, hβ, e'⟩ := hq
    refine ⟨α + β, add_mem hα hβ, ?_⟩
    simp only [GaussianRayAgreement.val, map_add] at e e' ⊢
    rw [e, e']
    ring
  | monomial n a =>
    have hWitness : ∀ (k : ℕ) (b : K[X]), c.val (monomial k b) = aeval c.φ b * c.z ^ k := fun k b => by
      simp [val_eq_eval_map]
    refine ⟨aeval c.φ (derivative a) * c.z ^ n, mul_mem (aeval_mem_gen_of_coeff_mem (by simp) fun _ => trivial)
      (pow_mem (mem_gen_of_mem (by simp)) _), ?_⟩
    rw [derivative_monomial, hWitness, hWitness, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem deriv_div_deriv_mem_chart_ring (c : GaussianRayAgreement K L m) (d : Derivation K L L) (hφ : d c.φ ≠ 0) (hG : c.val c.G = 0)
    (hGNonneg : c.val (derivative c.G) ≠ 0) (hGZero2 : (c.val (derivative c.G))⁻¹ ∈ c.ring ⊤) :
    ∀ y ∈ c.ring ⊤, d y / d c.φ ∈ c.ring ⊤ := by
  have hz : d c.z / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := exists_derivation_val_decomposition c d c.G
    rw [hG, map_zero] at e
    have : d c.z / d c.φ = -(α * (c.val (derivative c.G))⁻¹) := by
      field_simp
      linear_combination -e
    rw [this]
    exact neg_mem (mul_mem hα hGZero2)
  have hWitness : d (c.val c.h) / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := exists_derivation_val_decomposition c d c.h
    rw [e, add_div, mul_div_cancel_right₀ _ hφ, mul_div_assoc]
    exact add_mem hα (mul_mem (val_mem_ring_of_coeff_mem c fun _ _ => trivial) hz)
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | rfl | rfl | rfl
    · rw [Derivation.map_algebraMap, zero_div]
      exact zero_mem _
    · rw [div_self hφ]
      exact one_mem _
    · exact hz
    · rw [Derivation.leibniz_inv, smul_eq_mul, mul_div_assoc]
      exact mul_mem (neg_mem (pow_mem (mem_gen_of_mem (by simp)) _)) hWitness
  | zero => rw [map_zero, zero_div]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero, zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, neg_div]; exact neg_mem hx
  | mul x y hMax2 my hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
    exact add_mem (mul_mem hMax2 hy) (mul_mem my hx)

theorem exists_integral_with_order_one (h : HypImportedCharts) {f : L} (hf : Transcendental K f) (P : Place2 K L) (hP : P.1 f ≤ 1) :
    ∃ w ∈ hScaleBound10 (⊤ : Subring K) f, P.ord2 w = 1 := by
  classical
  have hAtZero3 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨R, hR⟩ := exists_place_valuation_sub_constant_lt_one (k := K) (t := f⁻¹) (fun e => hf (IsAlgebraic.inv_iff.1 e)) 0
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 hAtZero3))] at hR
  have hNonzero : ∀ Q : Place2 K L, Q.1 f ≤ 1 → Q ≠ R := fun Q hQ e => hR.not_ge (e ▸ hQ)
  let D : ℤ → Divisor3 K L := fun n => Finsupp.single R (2 * (genus2 K L : ℤ) + 2) + Finsupp.single P (-n)
  have hdeg : ∀ n, (D n).degree = 2 * (genus2 K L : ℤ) + 2 - n := fun n => by
    simp only [D, map_add, Finsupp.degree_single]
    ring
  have hP' : ∀ n, D n P = -n := fun n => by simp [D, (hNonzero P hP).symm]
  have hQ' : ∀ n Q, Q ≠ P → D n Q = D 1 Q := fun n Q hQ => by simp [D, Finsupp.single_apply, hQ.symm]
  have hQNonneg : ∀ Q, Q ≠ R → D 1 Q ≤ 0 := fun Q hQ => by
    simp only [D, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hQ.symm]
    split_ifs <;> simp
  have h1 := (h.hCombination4 K L).1 (D 1) (by rw [hdeg]; omega)
  have h2 := (h.hCombination4 K L).1 (D 2) (by rw [hdeg]; omega)
  rw [hdeg] at h1 h2
  have hle : combinedStageValue (D 2) ≤ combinedStageValue (D 1) := divisor_space_mono fun Q => by
    by_cases e : Q = P
    · rw [e, hP', hP']; norm_num
    · rw [hQ' 2 Q e]
  have hlt : combinedStageValue (D 2) < combinedStageValue (D 1) := lt_of_le_of_ne hle fun e => by
    have : divisorSpaceDimension (D 2) = divisorSpaceDimension (D 1) := by rw [divisorSpaceDimension, divisorSpaceDimension, e]
    omega
  obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt hlt
  have w0 : w ≠ 0 := fun e => hw' (e ▸ zero_mem _)
  rw [mem_riemann_roch_iff_neg_le_order w0] at hw hw'
  refine ⟨w, ((h.closure K L ⊤ (fun _ => trivial) f hf).2.2.2.1 w).2 fun Q hQ => ?_, ?_⟩
  · have := hw Q
    have := hQNonneg Q (hNonzero Q hQ)
    exact (Q.order_nonneg_iff_valuation_le_one2 w).1 (by omega)
  · have a := hw P
    rw [hP'] at a
    by_contra c
    refine hw' fun Q => ?_
    by_cases e : Q = P
    · rw [e, hP']; omega
    · rw [hQ' 2 Q e]; exact hw Q

end ArithmeticCore.Pipeline.DiscriminantBasis
