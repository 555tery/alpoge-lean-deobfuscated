/- Reading edition
Proves additivity, multiplicativity, monomial and dehomogenization properties of weighted
homogenization, weight bookkeeping for the pivot coordinate, and a Bezout-type identity
for slot variables, assembling the homogenization laws.
-/

import P.Arithmetic.W.WittHomogenizationConstraintReduction

section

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

private theorem exists_weight_bounded_pow_sum_decomposition {S T C V : CoordPolynomial K dep} (hS : S ∈ weightAtMost p dep K 1 1)
    (hT : T ∈ weightAtMost p dep K 1 1)
    (hC : C ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : CoordPolynomial K dep, α ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weightAtMost p dep K 1 2 := mem_weight_at_most_mono5 (mul_mem_weightAtMost hS hT) (by norm_num)
  have hCVMem : C * V ∈ weightAtMost p dep K 1 2 := mem_weight_at_most_mono5 (mul_mem_weightAtMost hC hV) (by norm_num)
  have hx : S * T + C * V ∈ weightAtMost p dep K 1 2 := Submodule.add_mem _ hST hCVMem
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, mem_weight_at_most_mono5 (pow_mem_weight_le hx G) (by push_cast; linarith),
        zero_mem _, by simp⟩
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
      · refine Submodule.add_mem _ (mem_weight_at_most_mono5 (mul_mem_weightAtMost hS hα₁) ?_)
            (mem_weight_at_most_mono5 (mul_mem_weightAtMost hCVMem hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (mem_weight_at_most_mono5 (mul_mem_weightAtMost hST hβ₁) ?_)
            (mem_weight_at_most_mono5 (mul_mem_weightAtMost hC hBetaSpec) ?_) <;>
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

private theorem exists_weight_bounded_one_decomposition {S T C V B : CoordPolynomial K dep} (hS : S ∈ weightAtMost p dep K 1 1)
    (hT : T ∈ weightAtMost p dep K 1 1)
    (hC : C ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : CoordPolynomial K dep, α ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ weightAtMost p dep K 1 2 :=
    Submodule.add_mem _ (mem_weight_at_most_mono5 (mul_mem_weightAtMost hS hT) (by norm_num))
        (mem_weight_at_most_mono5 (mul_mem_weightAtMost hC hV) (by norm_num))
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
    (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : CoordIndex fun _ : ExtendedIndex2 ι φ s => n) := by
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
  haveI : ExpChar (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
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
          (X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1 :
              MvPolynomial (ExtendedIndex2 ι φ s) ℤ)) := by
      rw [relationWittFamily, hSumInr]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff
        (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) l) = x l :=
      fun l => wittVariables_coeff_zero3 p (PrimeCoordinates.PrimeFieldClosure p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((relationWittFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (hQBound8 j f 2) ^ p ^ (n - 1) * pivotFrobeniusPow p (PrimeCoordinates.PrimeFieldClosure p) n hn +
        x (hQBound8 j f 3) ^ p ^ (n - 1) * wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (hQBound8 j f 0)) - 1 := by
    rw [hcoeff, hEvalX, hDefEq, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
    fun l => X_pow_frobenius_mem_weightAtMost_one p (PrimeCoordinates.PrimeFieldClosure p) hn l
  have hT : pivotFrobeniusPow p (PrimeCoordinates.PrimeFieldClosure p) n hn ∈ weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n)
      (PrimeCoordinates.PrimeFieldClosure p) 1 1 := hx pairGradingTwist
  have hV : wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (hQBound8 j f 0)) ∈ weightAtMost p (fun _ : ExtendedIndex2 ι φ s => n)
      (PrimeCoordinates.PrimeFieldClosure p) 1 1 := by
    rw [hEvalX]
    exact hx _
  exact exists_weight_bounded_one_decomposition (hx _) hT (hx _) hV hB a G

end ArithmeticCore.E.PositivelyHomogeneous

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem scaledCoordWeight_single_pivot (m : ℕ) :
    scaledCoordWeight (φ := φ) (s := s) p n k τ (Finsupp.single (special_sets_and_minimal_closure n hn) m) = m := by
  unfold scaledCoordWeight
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [special_sets_and_minimal_closure, pairGradingTwist, extendedWeightNat]

theorem scaledCoordWeight_add (a b : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) :
    scaledCoordWeight p n k τ (a + b) = scaledCoordWeight p n k τ a + scaledCoordWeight p n k τ b := by
  unfold scaledCoordWeight
  exact map_add _ a b

theorem graded_eq_sum_of_support_subset (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))
    (S : Finset (WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)))
    (hS : F.support ⊆ S) :
    LocalModels p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a))
        (F.coeff a) := by
  unfold LocalModels
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem graded_add (F G : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    LocalModels p K n k hn τ N (F + G) = LocalModels p K n k hn τ N F + LocalModels p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [graded_eq_sum_of_support_subset p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    graded_eq_sum_of_support_subset p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    graded_eq_sum_of_support_subset p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem graded_smul (c : K) (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    LocalModels p K n k hn τ N (c • F) = c • LocalModels p K n k hn τ N F := by
  rw [graded_eq_sum_of_support_subset p K n k hn τ N (c • F) F.support support_smul, LocalModels, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def LocalModels.linearMap3 : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) →ₗ[K] CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) where
  toFun := LocalModels p K n k hn τ N
  map_add' := graded_add p K n k hn τ N
  map_smul' := graded_smul p K n k hn τ N

theorem graded_sum2 {α : Type*} (S : Finset α) (f : α → CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    LocalModels p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, LocalModels p K n k hn τ N (f i) :=
  map_sum (LocalModels.linearMap3 p K n k hn τ N) f S

theorem graded_monomial (b : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) (c : K) :
    LocalModels p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ b)) c := by
  classical
  rw [graded_eq_sum_of_support_subset p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem graded_mem_restrictSupport (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))
    (S : Set (WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a) ∈ S) :
    LocalModels p K n k hn τ N F ∈ restrictSupport K S := by
  unfold LocalModels
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem scaledCoordWeight_le_of_mem {F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} (hF : F ∈ scaledWeightAtMost p K n k τ N)
    {a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)} (ha : a ∈ F.support) : scaledCoordWeight p n k τ a ≤ N := by
  unfold scaledWeightAtMost at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem graded_mul (N' : ℕ) {F G : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} (hF : F ∈ scaledWeightAtMost p K n k τ N)
    (hG : G ∈ scaledWeightAtMost p K n k τ N') :
    LocalModels p K n k hn τ (N + N') (F * G) = LocalModels p K n k hn τ N F * LocalModels p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, graded_eq_sum_of_support_subset p K n k hn τ N F F.support subset_rfl,
    graded_eq_sum_of_support_subset p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [graded_sum2, graded_monomial]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := scaledCoordWeight_le_of_mem p K n k τ N hF ha
  have h2 := scaledCoordWeight_le_of_mem p K n k τ N' hG hb
  rw [monomial_mul, scaledCoordWeight_add,
    show N + N' - (scaledCoordWeight p n k τ a + scaledCoordWeight p n k τ b) =
        (N - scaledCoordWeight p n k τ a) + (N' - scaledCoordWeight p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem graded_one : LocalModels (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (special_sets_and_minimal_closure n hn) ^ N := by
  rw [← C_1, C_apply, graded_monomial, X_pow_eq_monomial]
  congr 1
  simp [scaledCoordWeight]

theorem graded_mem_exact {F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} (hF : F ∈ scaledWeightAtMost p K n k τ N) :
    LocalModels p K n k hn τ N F ∈ scaledWeightExact p K n k τ N := by
  unfold scaledWeightExact
  refine graded_mem_restrictSupport p K n k hn τ N F _ fun a ha => ?_
  show scaledCoordWeight p n k τ (a + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a)) = N
  rw [scaledCoordWeight_add, scaledCoordWeight_single_pivot]
  have := scaledCoordWeight_le_of_mem p K n k τ N hF ha
  omega

theorem indexWeight_add_single_pivot (ω : ExtendedIndex2 ι φ s → ℝ) (a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) (m : ℕ) :
    indexWeight p ω (a + Finsupp.single (special_sets_and_minimal_closure n hn) m) =
            indexWeight p ω a + m * (ω pairGradingTwist * coordWeight p (special_sets_and_minimal_closure (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold indexWeight
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem coordWeight_pivot : coordWeight p (special_sets_and_minimal_closure (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [coordWeight, special_sets_and_minimal_closure, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem graded_mem_weightAtMost_one {F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} (d : ℝ) (hF : F ∈ weightAtMost p _ K 1 d) :
    LocalModels p K n k hn τ N F ∈ weightAtMost p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold weightAtMost at hF ⊢
  refine graded_mem_restrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : indexWeight p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show indexWeight p 1 (a + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [indexWeight_add_single_pivot, coordWeight_pivot p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - scaledCoordWeight p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - scaledCoordWeight p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem graded_preserves_slot_weight {F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} (d : ℝ)
    (hF : F ∈ weightAtMost p _ K (slotIndicatorWeight (ι := ι) (φ := φ) (s := s)) d) :
    LocalModels p K n k hn τ N F ∈ weightAtMost p _ K (slotIndicatorWeight (ι := ι) (φ := φ) (s := s)) d := by
  unfold weightAtMost at hF ⊢
  refine graded_mem_restrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : indexWeight p slotIndicatorWeight a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show indexWeight p slotIndicatorWeight (a + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a)) ≤ d
  have h0 : slotIndicatorWeight (ι := ι) (φ := φ) (s := s) pairGradingTwist = 0 := rfl
  rw [indexWeight_add_single_pivot, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem indexWeight_extendedWeight (a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) :
    indexWeight p (extendedWeight n k τ) a = (scaledCoordWeight p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [indexWeight, scaledCoordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : extendedWeight n k τ l = (extendedWeightNat n k τ l : ℝ) := by rcases l with l | u | q <;> simp [extendedWeight, extendedWeightNat]
  simp only [coordWeight, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem mem_weightAtMost_iff_scaled (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) (E : ℕ) :
    F ∈ weightAtMost p _ K (extendedWeight n k τ) E ↔ F ∈ scaledWeightAtMost p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hSetEq : {a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n) | indexWeight p (extendedWeight n k τ) a ≤ (E : ℝ)} =
      {a | scaledCoordWeight p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, indexWeight_extendedWeight p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold weightAtMost scaledWeightAtMost
  rw [hSetEq]

theorem dehomogenize_monomial_pivot (e : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) (he : e (special_sets_and_minimal_closure n hn) = 0) (m : ℕ)
    (c : K) :
    dehomogenize6 K n hn (monomial (e + Finsupp.single (special_sets_and_minimal_closure n hn) m) c) = monomial e c := by
  have h1 : dehomogenize6 K n hn (X (special_sets_and_minimal_closure (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [dehomogenize6]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold dehomogenize6
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hV2 => ?_
  have hv' : v ≠ special_sets_and_minimal_closure n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hV2) he
  simp [hv']

theorem graded_dehomogenize {G : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} (hG : G ∈ scaledWeightExact p K n k τ N) :
    LocalModels p K n k hn τ N (dehomogenize6 K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, scaledCoordWeight p n k τ b = N := fun b hb => by
    unfold scaledWeightExact at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, graded_sum2]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := scaledCoordWeight_add p n k τ (b.erase (special_sets_and_minimal_closure n hn)) (Finsupp.single (special_sets_and_minimal_closure n hn) (b (special_sets_and_minimal_closure n hn)))
  rw [Finsupp.erase_add_single, scaledCoordWeight_single_pivot, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (special_sets_and_minimal_closure n hn) + Finsupp.single (special_sets_and_minimal_closure n hn) (b (special_sets_and_minimal_closure n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [dehomogenize_monomial_pivot K n hn _ Finsupp.erase_same, graded_monomial,
    show N - scaledCoordWeight p n k τ (b.erase (special_sets_and_minimal_closure n hn)) = b (special_sets_and_minimal_closure n hn) by omega]

end

theorem homogenization_laws : HomogenizationLaws := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact graded_mul p K n k hn τ N N' hF hG
  · exact graded_one p K n k hn τ N'
  · exact graded_add p K n k hn τ N F G
  · exact graded_smul p K n k hn τ N c F
  · exact graded_mem_exact p K n k hn τ N hF
  · exact graded_mem_weightAtMost_one p K n k hn τ N d hF
  · exact graded_preserves_slot_weight p K n k hn τ N d hF
  · exact mem_weightAtMost_iff_scaled p K n k hn τ F E
  · exact graded_dehomogenize p K n k hn τ N hG

end ArithmeticCore.E.PositivelyHomogeneous

end

end
