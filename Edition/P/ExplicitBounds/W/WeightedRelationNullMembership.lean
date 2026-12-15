/- Reading edition
Combines weighted submodule product bounds and monotonicity of relation spaces to
establish a criterion for membership in the third null space.
-/

import P.ExplicitBounds.A.ArithmeticAuxiliaryPolynomialData

noncomputable section

namespace ArithBounds.Construction6

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem weightAtMost_mono6 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem one_mem_weightAtMost2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ := by
  refine weightAtMost_mono6 h ?_
  simpa using pow_mem_weight_le (p := p) (ω := ω) (γ := 0) (Q := (0 : CoordPolynomial K dep)) (zero_mem _) 0

private theorem mem_mul_of_le_of_le {M M' N N' : Submodule K (CoordPolynomial K dep)} (hM : M ≤ M') (hN : N ≤ N')
    {x : CoordPolynomial K dep} (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

private theorem weightAtMost_mul_le5 {ω : ι → ℝ} (γ γ' : ℝ) :
    weightAtMost p dep K ω γ * weightAtMost p dep K ω γ' ≤ weightAtMost p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_weightAtMost hQ hR

theorem mul_mem_product_weightAtMost2 {ω : ι → ℝ} {M : Submodule K (CoordPolynomial K dep)} {s t : ℝ} {x y : CoordPolynomial K dep}
    (hx : x ∈ M * weightAtMost p dep K ω s) (hy : y ∈ weightAtMost p dep K ω t) :
    x * y ∈ M * weightAtMost p dep K ω (s + t) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (weightAtMost_mul_le5 s t) h

theorem mem_product_weightAtMost_mono {ω : ι → ℝ} {M M' : Submodule K (CoordPolynomial K dep)} {s s' : ℝ} {x : CoordPolynomial K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weightAtMost p dep K ω s) : x ∈ M' * weightAtMost p dep K ω s' :=
  mul_le_mul' hM (weightAtMost_mono6 hs) hx

theorem mem_product_weightAtMost_of_mem {ω : ι → ℝ} {M : Submodule K (CoordPolynomial K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : CoordPolynomial K dep} (hx : x ∈ M) : x ∈ M * weightAtMost p dep K ω s := by
  simpa using Submodule.mul_mem_mul hx (one_mem_weightAtMost2 (p := p) (ω := ω) hs)

omit [Fact p.Prime] in
theorem mem_span_one_sup_sup_mul_weight_at_most {ω : ι → ℝ} (S S' : Submodule K (CoordPolynomial K dep)) {s :
    ℝ} {x : CoordPolynomial K dep}
    (hx : x ∈ weightAtMost p dep K ω s) :
    x ∈ (Submodule.span K {(1 : CoordPolynomial K dep)} ⊔ S ⊔ S') * weightAtMost p dep K ω s := by
  have h1 : (1 : CoordPolynomial K dep) ∈ Submodule.span K {(1 : CoordPolynomial K dep)} ⊔ S ⊔ S' :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  simpa using Submodule.mul_mem_mul h1 hx

private theorem mem_span_sup_mul_of_mul_mem {N M : Submodule K (CoordPolynomial K dep)} (hNM : N ≤ M)
    {v a g Y : CoordPolynomial K dep} {k q s b : ℝ} (hWitness : v - (1 + a * g) ∈ N * weightAtMost p dep K 1 k)
    (ha : a ∈ weightAtMost p dep K 1 1) (hY : Y ∈ weightAtMost p dep K 1 q) (hMul10 : g * Y ∈ M * weightAtMost p dep K 1 s)
    (hq : q ≤ b) (hs : s + 1 ≤ b) (hkqLe : k + q ≤ b) :
    Y ∈ (Submodule.span K {v} ⊔ M) * weightAtMost p dep K 1 b := by
  rw [show Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y by ring]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul_of_le_of_le le_sup_left (weightAtMost_mono6 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_product_weightAtMost_mono le_sup_right hs (mul_mem_product_weightAtMost2 hMul10 ha)
  · exact mem_product_weightAtMost_mono (hNM.trans le_sup_right) hkqLe (mul_mem_product_weightAtMost2 hWitness hY)

end

theorem mem_null_succ2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n}
    {j : ℕ} {x : CoordPolynomial K fun _ : ι => n} (h1 : x ∈ weightAtMost p _ K 1 k) (h2 : x ∈ weightAtMost p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ ArithmeticCore.relationSpace p K n k r ⊔ ArithmeticCore.null p K n k r τ γ U
        j) *
      weightAtMost p _ K 1 k) :
    x ∈ ArithmeticCore.null p K n k r τ γ U (j + 1) := by
  rw [ArithmeticCore.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem relationSpace_mono2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k') (r : CoordinateFamily p κ (CoordPolynomial K
        fun _ : ι => n)) : ArithmeticCore.relationSpace p K n k r ≤ ArithmeticCore.relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weightAtMost_mono6 (Nat.cast_le.2 hk)))

theorem null_membership_of_relations : NullMembershipOfRelations := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ hWitness ha hg ht hw _ hℓ hEllMem hCurve hXSpec hX hgh hFMem
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have hKCastNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := relationSpace_mono2 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have hJointWeight : ∀ Y, Y ∈ weightAtMost p _ K 1 k → Y ∈ weightAtMost p _ K τ (γ 0) →
      g * Y ∈ ArithmeticCore.relationSpace p K n k r * weightAtMost p _ K 1 k →
          Y ∈ ArithmeticCore.null p K n k' r τ γ (alternatingNullFamily v
          u) 1 := by
    intro Y hY hWeightY hMul10
    refine mem_null_succ2 (j := 0) (weightAtMost_mono6 (by linarith) hY) hWeightY ?_
    rintro (_ | _)
    · refine mem_product_weightAtMost_mono (sup_le (le_sup_left.trans le_sup_left)
        (hN.trans (le_sup_right.trans le_sup_left))) le_rfl ?_
      exact mem_span_sup_mul_of_mul_mem le_rfl hWitness ha hY hMul10 (by linarith) (by linarith)
        (by linarith)
    · exact mem_span_one_sup_sup_mul_weight_at_most _ _ (weightAtMost_mono6 (by linarith) hY)
  have hXLeNull : 𝒳 ≤ ArithmeticCore.null p K n k' r τ γ (alternatingNullFamily v u) 2 := by
    intro X hXMem
    refine mem_null_succ2 (j := 1) (weightAtMost_mono6 (by linarith) (hCurve hXMem)) (hXSpec hXMem) ?_
    rintro (_ | f)
    · exact mem_span_one_sup_sup_mul_weight_at_most _ _ (weightAtMost_mono6 (by linarith) (hCurve hXMem))
    obtain ⟨B, hB, hY, hWeightY, hMul10⟩ := hX f X hXMem
    rw [show X = u f * B + (X - u f * B) by ring]
    refine add_mem ?_ (mem_product_weightAtMost_mono le_sup_right le_rfl
      (mem_product_weightAtMost_of_mem (by linarith) (hJointWeight _ hY hWeightY hMul10)))
    exact mem_mul_of_le_of_le (le_sup_left.trans le_sup_left) (weightAtMost_mono6 (by linarith))
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
  refine mem_null_succ2 (j := 2) (weightAtMost_mono6 (by linarith) hℓ) hEllMem ?_
  rintro (_ | _)
  · have hMulEllMem : g * ℓ ∈ (𝒳 ⊔ ArithmeticCore.relationSpace p K n k r ⊔ Submodule.span K {v}) * weightAtMost p _ K 1 (k +
      1) := by
      rw [show g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g by ring]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mem_product_weightAtMost_mono le_sup_left le_rfl (mul_mem_product_weightAtMost2 hgh ht)
      · exact mem_mul_of_le_of_le le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mul_mem_weightAtMost hg hw))
      · exact mem_product_weightAtMost_mono (le_sup_right.trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul hFMem hg)
    refine mem_product_weightAtMost_mono ?_ le_rfl (mem_span_sup_mul_of_mul_mem
      (le_sup_right.trans le_sup_left) hWitness ha hℓ hMulEllMem (by linarith) (by linarith) (by linarith))
    exact sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le (hXLeNull.trans le_sup_right)
      (hN.trans (le_sup_right.trans le_sup_left))) (le_sup_left.trans le_sup_left))
  · exact mem_span_one_sup_sup_mul_weight_at_most _ _ (weightAtMost_mono6 (by linarith) hℓ)

end ArithBounds.Construction6
