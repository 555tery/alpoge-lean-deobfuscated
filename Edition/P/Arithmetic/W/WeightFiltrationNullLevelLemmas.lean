/- Reading edition
Proves monotonicity and product rules for weight-bounded submodules of Witt coordinate
polynomials, evaluates an optional slot labeling function, and derives membership in the
third level of a null filtration.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem weight_at_most_mono9 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem one_mem_weight_at_most7 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ := by
  have h0 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
    simpa using pow_mem_weight_le (p := p) (ω := ω) (γ := 0) (Q := (0 : CoordPolynomial K dep)) (zero_mem _) 0
  exact weight_at_most_mono9 h h0

theorem mem_mul_of_le {M M' N N' : Submodule K (CoordPolynomial K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoordPolynomial K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem weightAtMost_mul_le {ω : ι → ℝ} (γ γ' : ℝ) :
    weightAtMost p dep K ω γ * weightAtMost p dep K ω γ' ≤ weightAtMost p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_weightAtMost hQ hR

theorem mul_mem_submodule_mul_weight_at_most6 {ω : ι → ℝ} {M : Submodule K (CoordPolynomial K dep)} {s t : ℝ} {x y : CoordPolynomial K dep}
    (hx : x ∈ M * weightAtMost p dep K ω s) (hy : y ∈ weightAtMost p dep K ω t) : x * y ∈ M * weightAtMost p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact mem_mul_of_le le_rfl (weightAtMost_mul_le s t) this

theorem mem_mul_weightAtMost_mono {ω : ι → ℝ} {M M' : Submodule K (CoordPolynomial K dep)} {s s' : ℝ} {x : CoordPolynomial K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weightAtMost p dep K ω s) : x ∈ M' * weightAtMost p dep K ω s' :=
  mem_mul_of_le hM (weight_at_most_mono9 hs) hx

theorem mem_mul_weightAtMost_of_mem3 {ω : ι → ℝ} {M : Submodule K (CoordPolynomial K dep)} {s : ℝ} (hs : 0 ≤ s) {x : CoordPolynomial K dep}
    (hx : x ∈ M) : x ∈ M * weightAtMost p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (one_mem_weight_at_most7 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

omit [Fact p.Prime] in
theorem mem_sup_of_mem {ω : ι → ℝ} (S S' : Submodule K (CoordPolynomial K dep)) {s : ℝ} {x : CoordPolynomial K dep}
    (hx : x ∈ weightAtMost p dep K ω s) : x ∈ (Submodule.span K {(1 : CoordPolynomial K dep)} ⊔ S ⊔ S') * weightAtMost p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : CoordPolynomial K dep)))) hx
  rwa [one_mul] at h

theorem mem_span_sup_mul_of_product_bound {N M : Submodule K (CoordPolynomial K dep)} (hNM : N ≤ M) {v a g Y : CoordPolynomial K dep}
    {k q s b : ℝ} (hWitness : v - (1 + a * g) ∈ N * weightAtMost p dep K 1 k) (ha : a ∈ weightAtMost p dep K 1 1)
    (hY : Y ∈ weightAtMost p dep K 1 q) (hMulMem16 : g * Y ∈ M * weightAtMost p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hKQLe : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * weightAtMost p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul_of_le le_sup_left (weight_at_most_mono9 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_mul_weightAtMost_mono le_sup_right hs (mul_mem_submodule_mul_weight_at_most6 hMulMem16 ha)
  · exact mem_mul_weightAtMost_mono (hNM.trans le_sup_right) hKQLe (mul_mem_submodule_mul_weight_at_most6 hWitness hY)
end

section slot_optional_label_card_le
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
theorem slot_label_zero_none : slot_optional_label_card_le v u 0 none = v := rfl
theorem slot_label_zero_some : slot_optional_label_card_le v u 0 (some f) = 1 := rfl
theorem slot_label_one_none : slot_optional_label_card_le v u 1 none = 1 := rfl
theorem slot_label_one_some : slot_optional_label_card_le v u 1 (some f) = u f := rfl
theorem slot_label_two_none : slot_optional_label_card_le v u 2 none = v := rfl
theorem slot_label_two_some : slot_optional_label_card_le v u 2 (some f) = 1 := rfl
end slot_optional_label_card_le

theorem mem_null_succ4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n} {j : ℕ}
    {x : CoordPolynomial K fun _ : ι => n} (h1 : x ∈ weightAtMost p _ K 1 k) (h2 : x ∈ weightAtMost p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relationSpace p K n k r ⊔ null p K n k r τ γ U j) * weightAtMost p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem relationSpace_mono8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) : relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono9 (Nat.cast_le.2 hk)))

theorem null_level_three_membership : WittFamilyDegreeEstimate := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ hWitness ha hg ht hw _ hℓ hEllMem hCurve hXSpec hX hgh hFMem
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := relationSpace_mono8 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have hShift : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ weightAtMost p _ K 1 k, X - u f * B ∈ weightAtMost p _ K 1 k →
      X - u f * B ∈ weightAtMost p _ K τ (γ 0) → g * (X - u f * B) ∈ relationSpace p K n k r * weightAtMost p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (slot_optional_label_card_le v u) 1 := by
    intro f X _ B _ hY hMem73 hMulMem16
    refine mem_null_succ4 (j := 0) (weight_at_most_mono9 (by linarith) hY) hMem73 ?_
    rintro (_ | f')
    · rw [slot_label_zero_none]
      have := mem_span_sup_mul_of_product_bound (b := k') le_rfl hWitness ha hY hMulMem16 (by linarith) (by linarith) (by linarith)
      exact mem_mul_weightAtMost_mono (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [slot_label_zero_some]
      exact mem_sup_of_mem _ _ (weight_at_most_mono9 (by linarith) hY)
  have hXLe : 𝒳 ≤ null p K n k' r τ γ (slot_optional_label_card_le v u) 2 := by
    intro X hXMem
    refine mem_null_succ4 (j := 1) (weight_at_most_mono9 (by linarith) (hCurve hXMem)) (hXSpec hXMem) ?_
    rintro (_ | f)
    · rw [slot_label_one_none]
      exact mem_sup_of_mem _ _ (weight_at_most_mono9 (by linarith) (hCurve hXMem))
    · obtain ⟨B, hB, hY, hMem73, hMulMem16⟩ := hX f X hXMem
      rw [slot_label_one_some]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact mem_mul_of_le (le_sup_left.trans le_sup_left) (weight_at_most_mono9 (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact mem_mul_weightAtMost_mono le_sup_right le_rfl
          (mem_mul_weightAtMost_of_mem3 (by linarith) (hShift f X hXMem B hB hY hMem73 hMulMem16))
  refine mem_null_succ4 (j := 2) (weight_at_most_mono9 (by linarith) hℓ) hEllMem ?_
  rintro (_ | f)
  · rw [slot_label_two_none]
    have hProdMem : g * ℓ ∈ (𝒳 ⊔ relationSpace p K n k r ⊔ Submodule.span K {v}) * weightAtMost p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mem_mul_weightAtMost_mono le_sup_left le_rfl (mul_mem_submodule_mul_weight_at_most6 hgh ht)
      · exact mem_mul_of_le le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mul_mem_weightAtMost hg hw))
      · exact mem_mul_weightAtMost_mono ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul hFMem hg)
    have := mem_span_sup_mul_of_product_bound (b := k') (le_sup_right.trans le_sup_left) hWitness ha hℓ hProdMem
      (by linarith) (by linarith) (by linarith)
    refine mem_mul_weightAtMost_mono ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact hXLe.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [slot_label_two_some]
    exact mem_sup_of_mem _ _ (weight_at_most_mono9 (by linarith) hℓ)

end ArithmeticCore.UniformSelection.HasSmallRelation3
