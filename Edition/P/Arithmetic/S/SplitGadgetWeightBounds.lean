/- Reading edition
Collects weight monotonicity, product and relation space lemmas for Witt coordinate
polynomials and combines them to establish the split gadget membership statement for
denominator powers.
-/

module
public import P.Arithmetic.T.TaylorSpanAndHomogeneousAnnihilator

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem mem_weightAtMost_of_le4 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : JetCoeffIndex K n ι} (h : A ∈ weightAtMost p _ K ω x)
    (hxy : x ≤ y) : A ∈ weightAtMost p _ K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hxy

private theorem prod_mem_weightAtMost5 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → JetCoeffIndex K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weightAtMost p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weightAtMost p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem mul_mem_product_weight {ι : Type} {M : Submodule K (JetCoeffIndex K n ι)} {c c' : ℝ} {x y : JetCoeffIndex K n ι}
    (hx : x ∈ M * weightAtMost p _ K 1 c) (hy : y ∈ weightAtMost p _ K 1 c') : x * y ∈ M * weightAtMost p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mul_mem_weightAtMost hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

private theorem relationSpace_mul_weight_mono2 {ι κ : Type} (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : relationSpace p K n b r * weightAtMost p _ K 1 c ≤ relationSpace p K n k r * weightAtMost p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => mem_weightAtMost_of_le4 h (by exact_mod_cast hb)))
    fun _ h => mem_weightAtMost_of_le4 h hc

private theorem squareThickening_mul_weight_mono {ι κ : Type} (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) (t : ℝ) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : squareThickening p K n t b r * weightAtMost p _ K 1 c ≤ squareThickening p K n t k r * weightAtMost p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => mem_weightAtMost_of_le4 h (by exact_mod_cast hb)))
    fun _ h => mem_weightAtMost_of_le4 h hc

private def uniformWittCoordIdx {ι : Type} (l : ι) (j : ℕ) (h : j < n) : CoordIndex fun _ : ι => n := ⟨(l, j), h⟩

private theorem frobeniusCoord_mem_weight_one {ι : Type} (hn : 0 < n) (l : ι) :
    (wittVariables p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1) ∈ weightAtMost p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (wittVariables p (fun _ : ι => n) K l).coeff 0 = (X (uniformWittCoordIdx l 0 hn) : JetCoeffIndex K n ι) := dif_pos hn
  rw [hu, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [coordWeight, uniformWittCoordIdx, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

private theorem pull_inl_witt_coeff {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((wittVariables p (fun _ : α => n) K a).coeff j) =
      (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (wittVariables p (fun _ : α => n) K a).coeff j = X (uniformWittCoordIdx a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (wittVariables p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

private def frobeniusConstantCoeff4 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

private theorem frobeniusConstantCoeff_apply2 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobeniusConstantCoeff4 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

private theorem denominatorPower_mem_weight [CharP K p] {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) : denominatorFrobeniusPower p K n (β := β) den ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 N := by
  have key : denominatorFrobeniusPower p K n (β := β) den = ((frobeniusConstantCoeff4 p n (JetCoeffIndex K n (α ⊕ β))).comp
      (evalWittPolynomial p K fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, evalWittPolynomial, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((frobeniusConstantCoeff4 p n (JetCoeffIndex K n (α ⊕ β))).comp (WittVector.map (algebraMap K (JetCoeffIndex K n (α ⊕ β)))))
      (den.coeff m) = algebraMap K (JetCoeffIndex K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, frobeniusConstantCoeff_apply2, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weightAtMost_of_le4 (prod_mem_weightAtMost5 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_weight_le (frobeniusCoord_mem_weight_one (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

theorem split_gadget_statement : LocalDivisibilityByLift := by
  intro n k θ a p _ K _ _ α β _ _ den num T P R u₀ _ jump_iterate_property index_weight_estimate hn hθ hden hnum _ spec hP hR hV E k' hE hk' X hX
  obtain ⟨c, rfl⟩ : ∃ c, θ = c + 1 := ⟨θ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + (c + 1)) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n * (b - (c + 1)) * (c + 1) := ⟨_, rfl⟩
  have hloc : pullbackExponent n k (c + 1) a = n * b * (c + 1) := by rw [pullbackExponent, hb]
  have hdeg : taylorSpanBound n k (c + 1) a =
      (k + 2) * (b * (n * k + 1)) + a + (a + (c + 1)) * k + (n * k + k + 2) * (c + 1) := by rw [taylorSpanBound, hb]
  rw [hdeg] at hk'
  have hNormEstimate : c + 1 ≤ b := by
    rw [hb]
    exact le_trans (Nat.le_add_left _ a) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hbc : b ≤ b * (n * k + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos _)
  have hComp9 : e ≤ E := by
    rw [he]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) ?_
    rw [← hloc]
    exact hE
  have hke : k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k = k * E := by
    have h1 : k * (n * (b - (c + 1))) * (c + 1) = k * e := by rw [he]; ring
    rw [h1, mul_comm (E - e) k, ← Nat.mul_add, Nat.add_sub_cancel' hComp9]
  have h2 : (n * k + k + 2) * (c + 1) = (n * k + k + 1) * (c + 1) + (c + 1) := by ring
  have hU : leftVariableFrobeniusPower p K n (β := β) u₀ ∈ weightAtMost p _ K 1 1 := frobeniusCoord_mem_weight_one (p := p) (K := K) hn (Sum.inl u₀ : α ⊕ β)
  have hSumBound7 : denominatorFrobeniusPower p K n (β := β) den ∈ weightAtMost p _ K 1 k := denominatorPower_mem_weight hn hden
  have hWeightPreserved : leftVariableFrobeniusPower p K n (β := β) u₀ = pull p K n Sum.inl ((wittVariables p (fun _ : α => n) K u₀).coeff 0 ^ p ^ (n - 1)) := by
    show (wittVariables p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1) = _
    rw [map_pow, pull_inl_witt_coeff]
  have hg : (evalWittPolynomial p K (wittVariables p (fun _ : α ⊕ β => n) K) (MvPolynomial.X (Sum.inl u₀))).coeff 0 ^ p ^ (n - 1) =
      leftVariableFrobeniusPower p K n (β := β) u₀ := by
    show _ = (wittVariables p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1)
    rw [evalWittPolynomial, eval₂Hom_X']
  have hAnalyticOn : VanishesOnGraph p K n den num
      (P ^ (a + (c + 1)) - leftVariableFrobeniusPower p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero] at h
    simp only [map_sub, map_mul, map_pow, h, mul_pow, sub_self]
  have hDiffWeight : P ^ (a + (c + 1)) - leftVariableFrobeniusPower p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)) ∈
      weightAtMost p _ K 1 (b : ℝ) := by
    have h1 : (a + (c + 1)) * k ≤ b := by rw [hb]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h3 : (a + (c + 1)) * 1 + (a + (c + 1)) * k ≤ b := le_of_eq (by rw [hb]; ring)
    refine sub_mem (mem_weightAtMost_of_le4 (pow_mem_weight_le hP _) ?_) (mem_weightAtMost_of_le4 (mul_mem_weightAtMost (pow_mem_weight_le hU _) (pow_mem_weight_le hR _)) ?_)
    · exact_mod_cast h1
    · exact_mod_cast h3
  have hTAction : T (P ^ (a + (c + 1)) - leftVariableFrobeniusPower p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) =
      T (P ^ (a + (c + 1))) - leftVariableFrobeniusPower p K n (β := β) u₀ ^ (a + (c + 1)) * T (R ^ (a + (c + 1))) := by
    rw [map_sub, hWeightPreserved, ← map_pow (pull p K n (Sum.inl : α → α ⊕ β)), spec.pull]
  have hT1 := spec.squareThickening b _ hNormEstimate hDiffWeight hAnalyticOn
  have hWeightStep2 : denominatorFrobeniusPower p K n (β := β) den ^ (n * (b - (c + 1))) *
      T (P ^ (a + (c + 1)) - leftVariableFrobeniusPower p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) - 0 * 0 ∈
      squareThickening p K n ((c + 1 : ℕ) : ℝ) (b * (n * k + 1)) (rel p K n den num) *
        weightAtMost p _ K 1 ((b * (n * k + 1) : ℕ) : ℝ) := by
    rw [mul_zero, sub_zero]
    exact squareThickening_mul_weight_mono _ _ hbc (by exact_mod_cast (le_of_eq (by ring) : b + n * k * b ≤ b * (n * k + 1))) hT1
  have hW := spec.deg 1 1 _ (R ^ (a + (c + 1))) zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) (pow_mem_weight_le hR _)
  have gen : ∀ I : WittMultiIndex fun _ : α ⊕ β => n, indexWeight p 1 I ≤ ((c + 1 : ℕ) : ℝ) - 1 →
      ∃ B ∈ weightAtMost p _ K 1 k', leftVariableFrobeniusPower p K n (β := β) u₀ ^ a * B ∈ weightAtMost p _ K 1 k' ∧
        denominatorFrobeniusPower p K n (β := β) den ^ E * (D p K I (T (P ^ (a + (c + 1)))) - leftVariableFrobeniusPower p K n (β := β) u₀ ^ a * B) ∈
          relationSpace p K n k' (rel p K n den num) * weightAtMost p _ K 1 k' := by
    intro I hI
    have hIc : indexWeight p 1 I ≤ (c : ℝ) := by push_cast at hI; linarith
    have hWeightLtSucc : indexWeight p 1 I < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hC := index_weight_estimate jump_iterate_property p K n α β den num k (n * (b - (c + 1))) c (b * (n * k + 1)) _ 0 0 I hn hden hnum
      (zero_mem _) hWeightStep2 hIc
    have hC' := (mul_le_mul' (sup_le (show Submodule.span K _ ≤ relationSpace p K n (b * (n * k + 1)) (rel p K n den num) by
      rw [Submodule.span_le]
      rintro x ⟨I', -, rfl⟩
      rw [map_zero]
      exact zero_mem _) le_rfl) le_rfl) hC
    obtain ⟨-, hB2⟩ := (jump_iterate_property p K n).2.2.1 (MvPolynomial.X (Sum.inl u₀) : MvPolynomial (α ⊕ β) (WittVector p K)) 1
      (c + 1) (T (R ^ (a + (c + 1)))) I hn (totalDegree_X _).le hWeightLtSucc
    have h3 := hB2 a _ hW
    rw [hg] at h3
    obtain ⟨B, hB, hBEq⟩ := Submodule.mem_span_singleton_mul.1 h3
    have hkMul : (a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1) ≤ k' := by omega
    refine ⟨B, mem_weightAtMost_of_le4 hB (by exact_mod_cast hkMul), mem_weightAtMost_of_le4 (mul_mem_weightAtMost (pow_mem_weight_le hU a) hB) ?_, ?_⟩
    · have h4 : a * 1 + ((a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1)) ≤ k' := by omega
      exact_mod_cast h4
    have hX : D p K I (T (P ^ (a + (c + 1)))) - leftVariableFrobeniusPower p K n (β := β) u₀ ^ a * B =
        D p K I (T (P ^ (a + (c + 1)) - leftVariableFrobeniusPower p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)))) := by
      rw [hBEq, hTAction, map_sub]
    have hsplit : ∀ Y : JetCoeffIndex K n (α ⊕ β), denominatorFrobeniusPower p K n (β := β) den ^ E * Y =
        denominatorFrobeniusPower p K n (β := β) den ^ (n * (b - (c + 1)) * (c + 1)) * Y * denominatorFrobeniusPower p K n (β := β) den ^ (E - e) := by
      intro Y
      rw [he] at hComp9 ⊢
      rw [mul_comm _ (denominatorFrobeniusPower p K n (β := β) den ^ (E - _)), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hComp9]
    rw [hX, hsplit]
    have h5 : (k + 2) * (b * (n * k + 1)) + k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k ≤ k' := by
      rw [add_assoc, hke]
      exact le_trans (by omega) hk'
    have hbAux3 : b * (n * k + 1) ≤ k' :=
      le_trans (Nat.le_mul_of_pos_left (b * (n * k + 1)) (by omega : 0 < k + 2)) (le_trans (by omega) hk')
    refine relationSpace_mul_weight_mono2 _ hbAux3 ?_ (mul_mem_product_weight hC' (pow_mem_weight_le hSumBound7 _))
    exact_mod_cast h5
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    exact gen I hI
  | zero =>
    refine ⟨0, zero_mem _, by rw [mul_zero]; exact zero_mem _, ?_⟩
    rw [mul_zero, sub_zero, mul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨B₁, hB₁, hU₁, h₁⟩ := hx
    obtain ⟨B₂, hB₂, hU₂, h₂⟩ := hy
    refine ⟨B₁ + B₂, add_mem hB₁ hB₂, by rw [mul_add]; exact add_mem hU₁ hU₂, ?_⟩
    have e' : denominatorFrobeniusPower p K n (β := β) den ^ E * (x + y - leftVariableFrobeniusPower p K n (β := β) u₀ ^ a * (B₁ + B₂)) =
        denominatorFrobeniusPower p K n (β := β) den ^ E * (x - leftVariableFrobeniusPower p K n (β := β) u₀ ^ a * B₁) +
          denominatorFrobeniusPower p K n (β := β) den ^ E * (y - leftVariableFrobeniusPower p K n (β := β) u₀ ^ a * B₂) := by ring
    rw [e']
    exact add_mem h₁ h₂
  | smul r x _ hx =>
    obtain ⟨B, hB, hU', h⟩ := hx
    refine ⟨r • B, Submodule.smul_mem _ r hB, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hU', ?_⟩
    rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
    exact Submodule.smul_mem _ r h

end ArithmeticCore.UniformSelection.IsSplitGadget
