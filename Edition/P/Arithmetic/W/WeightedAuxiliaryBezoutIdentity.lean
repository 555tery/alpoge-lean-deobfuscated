/- Reading edition
Splits powers of a sum of products to construct a Bézout identity for auxiliary Witt
polynomials with coefficient weights bounded by 2(a + G).
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section generic2
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem mem_weight_at_most_mono5 {Q : CoordPolynomial K dep} {γ γ' : ℝ} (h : Q ∈ weightAtMost p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weightAtMost p dep K 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ

private theorem one_mem_weight_at_most_zero8 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  simpa using pow_mem_weight_le (p := p) (ω := 1) (γ := 0) (Q := (0 : CoordPolynomial K dep)) (zero_mem _) 0

private theorem exists_weight_bounded_pow_sum_decomposition {S T C V : CoordPolynomial K dep} (hS : S ∈ weightAtMost p dep K 1 1) (hT : T ∈ weightAtMost p dep K 1 1)
    (hC : C ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : CoordPolynomial K dep, α ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weightAtMost p dep K 1 2 := mem_weight_at_most_mono5 (mul_mem_weightAtMost hS hT) (by norm_num)
  have hCVMem : C * V ∈ weightAtMost p dep K 1 2 := mem_weight_at_most_mono5 (mul_mem_weightAtMost hC hV) (by norm_num)
  have hx : S * T + C * V ∈ weightAtMost p dep K 1 2 := Submodule.add_mem _ hST hCVMem
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, mem_weight_at_most_mono5 (pow_mem_weight_le hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        mem_weight_at_most_mono5 (pow_mem_weight_le hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G hInd =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, hBetaSpec, e₂⟩ := hInd
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (mem_weight_at_most_mono5 (mul_mem_weightAtMost hS hα₁) ?_) (mem_weight_at_most_mono5 (mul_mem_weightAtMost hCVMem hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (mem_weight_at_most_mono5 (mul_mem_weightAtMost hST hβ₁) ?_) (mem_weight_at_most_mono5 (mul_mem_weightAtMost hC hBetaSpec) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem exists_weight_bounded_one_add_pow_factor {B : CoordPolynomial K dep} (hB : B ∈ weightAtMost p dep K 1 2) (N : ℕ) :
    ∃ γ : CoordPolynomial K dep, γ ∈ weightAtMost p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ weightAtMost p dep K 1 2 :=
    Submodule.add_mem _ (mem_weight_at_most_mono5 one_mem_weight_at_most_zero8 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (mem_weight_at_most_mono5 hγ (by push_cast; linarith))
      (mem_weight_at_most_mono5 (pow_mem_weight_le h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem exists_weight_bounded_one_decomposition {S T C V B : CoordPolynomial K dep} (hS : S ∈ weightAtMost p dep K 1 1) (hT : T ∈ weightAtMost p dep K 1 1)
    (hC : C ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : CoordPolynomial K dep, α ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ weightAtMost p dep K 1 2 :=
    Submodule.add_mem _ (mem_weight_at_most_mono5 (mul_mem_weightAtMost hS hT) (by norm_num)) (mem_weight_at_most_mono5 (mul_mem_weightAtMost hC hV) (by norm_num))
  have hB' : B ∈ weightAtMost p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (mem_weight_at_most_mono5 one_mem_weight_at_most_zero8 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := exists_weight_bounded_pow_sum_decomposition hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := exists_weight_bounded_one_add_pow_factor hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (mem_weight_at_most_mono5 hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem X_pow_mem_weightAtMost_one (v : CoordIndex dep) (k : ℕ) (hk : (k : ℝ) * coordWeight p v ≤ 1) :
    (X v ^ k : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 1 := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold indexWeight
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end generic2

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem wittVariables_coeff_zero3 (hn : 0 < n) (l : ExtendedIndex2 ι φ s) :
    (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : CoordIndex fun _ : ExtendedIndex2 ι φ s => n) := by
  simp only [wittVariables, WittVector.coeff_mk]
  exact dif_pos hn

private theorem X_pow_frobenius_mem_weightAtMost_one (hn : 0 < n) (l : ExtendedIndex2 ι φ s) :
    (X (⟨(l, 0), hn⟩ : CoordIndex fun _ : ExtendedIndex2 ι φ s => n) ^ p ^ (n - 1) : CoordPolynomial K fun _ : ExtendedIndex2 ι φ s => n) ∈
      weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine X_pow_mem_weightAtMost_one _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem slot_bezout_identity : SlotBezoutIdentity := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  haveI : CharP (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (PrimeCoordinates.PrimeFieldClosure p)) p
  haveI : ExpChar (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : ExtendedIndex2 ι φ s → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : CoordIndex fun _ : ExtendedIndex2 ι φ s => n)
  have hEvalX : wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (hQBound8 j f 0)) = x (hQBound8 j f 0) ^ p ^ (n - 1) := by
    rw [wittFrobeniusSubstitution, aeval_X, wittVariables_coeff_zero3 p (PrimeCoordinates.PrimeFieldClosure p) hn]
    rfl
  have hDefEq : pivotFrobeniusPow p (PrimeCoordinates.PrimeFieldClosure p) n hn = x pairGradingTwist ^ p ^ (n - 1) := rfl
  have hSumInr : relationPolys (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1 := rfl
  have hcoeff : (relationWittFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (hQBound8 j f 2) * x pairGradingTwist + x (hQBound8 j f 3) * x (hQBound8 j f 0) - 1 := by
    have e : (relationWittFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p))
          (X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1 : MvPolynomial (ExtendedIndex2 ι φ s) ℤ)) := by
      rw [relationWittFamily, hSumInr]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) l) = x l :=
      fun l => wittVariables_coeff_zero3 p (PrimeCoordinates.PrimeFieldClosure p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((relationWittFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (hQBound8 j f 2) ^ p ^ (n - 1) * pivotFrobeniusPow p (PrimeCoordinates.PrimeFieldClosure p) n hn +
        x (hQBound8 j f 3) ^ p ^ (n - 1) * wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (hQBound8 j f 0)) - 1 := by
    rw [hcoeff, hEvalX, hDefEq, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
    fun l => X_pow_frobenius_mem_weightAtMost_one p (PrimeCoordinates.PrimeFieldClosure p) hn l
  have hT : pivotFrobeniusPow p (PrimeCoordinates.PrimeFieldClosure p) n hn ∈ weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := hx pairGradingTwist
  have hV : wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (hQBound8 j f 0)) ∈ weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := by
    rw [hEvalX]
    exact hx _
  exact exists_weight_bounded_one_decomposition (hx _) hT (hx _) hV hB a G

end ArithmeticCore.E.PositivelyHomogeneous
