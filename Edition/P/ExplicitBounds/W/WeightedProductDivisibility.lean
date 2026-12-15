/- Reading edition
Uses a relation among complementary products to combine divisibility by individual powers
modulo a submodule into divisibility by the product power with explicit weight growth.
-/

import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem weight_at_most_mono11 {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K 1 γ ≤ weightAtMost p dep K 1 γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem constant_mem_weight_at_most2 {γ : ℝ} (hγ : 0 ≤ γ) (k : K) : (C k : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 γ := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simpa [indexWeight] using hγ

private theorem prod_mem_weight_at_most_sum5 {α : Type} (s : Finset α) (f : α → CoordPolynomial K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weightAtMost p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ weightAtMost p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using constant_mem_weight_at_most2 p le_rfl (1 : K)
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem mul_mem_submodule_mul_weight_of_le (J : Submodule K (CoordPolynomial K dep)) {D e D' : ℝ} (hle : D + e ≤ D')
    {z y : CoordPolynomial K dep}
    (hz : z ∈ weightAtMost p dep K 1 e) (hy : y ∈ J * weightAtMost p dep K 1 D) : z * y ∈ J * weightAtMost p dep K 1 D' := by
  have hIndexJ : J * weightAtMost p dep K 1 D ≤ (J * weightAtMost p dep K 1 D').comap (LinearMap.mulLeft K z) := by
    refine Submodule.mul_le.2 fun j hj q hq => Submodule.mem_comap.2 ?_
    rw [LinearMap.mulLeft_apply, mul_left_comm, mul_comm z q]
    exact Submodule.mul_mem_mul hj (weight_at_most_mono11 p hle (mul_mem_weightAtMost hq hz))
  exact Submodule.mem_comap.1 (hIndexJ hy)

theorem product_power_mem_of_factor_powers {τ : Type} [Fintype τ] [DecidableEq τ] (J : Submodule K (CoordPolynomial K dep))
    (v A : τ → CoordPolynomial K dep) (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0)
    (hWitness : ∀ g, v g ∈ weightAtMost p dep K 1 (G g))
    (hA : ∀ g, A g ∈ weightAtMost p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g') - C c ∈ J) {P : CoordPolynomial K dep} {D : ℝ}
    (hP0 : P ∈ weightAtMost p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g) ^ T} * weightAtMost p dep K 1
        (D + Fintype.card τ * T * (1 + ∑ g, G g)) ⊔
      J * weightAtMost p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ g, (G g : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card τ * T := ⟨_, rfl⟩
  have hOneLeL : 1 ≤ L := by
    have : (0 : ℝ) ≤ ∑ g, (G g : ℝ) := Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
    rw [hL]; linarith
  have he : D + (n : ℝ) * L = D + Fintype.card τ * T * (1 + ∑ g, G g) := by
    rw [hn, hL]; push_cast; ring
  rw [← he]
  obtain ⟨e, heDef⟩ : ∃ e : ℝ, e = D + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← heDef]
  have hDLeE : D ≤ e := by
    have : (0 : ℝ) ≤ n * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [heDef]; linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have hCcMemJ : C c ∈ J := by simpa using hrel
    have hPc : C c * (c⁻¹ • P)    = P := by
      rw [mul_smul_comm, C_mul',  smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine Submodule.mem_sup_right ?_
    rw [← hPc]
    exact Submodule.mul_mem_mul   hCcMemJ (weight_at_most_mono11 p hDLeE (Submodule.smul_mem _ _ hP0))
  obtain ⟨W, hWDef⟩ : ∃ W : τ → CoordPolynomial K dep, W = fun g => ∏ g' ∈ Finset.univ.erase g, v g' := ⟨_, rfl⟩
  obtain ⟨S, hSDef⟩ : ∃ S : CoordPolynomial K dep, S = ∑ g, A g * W g := ⟨_, rfl⟩
  have hSubMemJ : S - C c ∈ J := by rw [hSDef, hWDef]; exact hrel
  have hWMulVEqProd : ∀ g, W g * v g = ∏ g', v g' := by
    intro g; rw [hWDef]; exact Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  have hW : ∀ g, W g ∈ weightAtMost p dep K 1 (L - 1) := by
    intro g
    rw [hWDef]
    refine weight_at_most_mono11 p ?_ (prod_mem_weight_at_most_sum5 p (Finset.univ.erase g) (fun g' => v g')
      (fun g' => (G g' : ℝ) * 1) fun g' _ => (mul_one (G g' : ℝ)).symm ▸ hWitness g')
    simp only [mul_one]
    rw [hL, add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
  have hAWWeight : ∀ g, A g * W g ∈ weightAtMost p dep K 1 L := by
    intro g
    have h := mul_mem_weightAtMost (hA g) (hW g)
    rwa [show (1 : ℝ) + (L - 1) = L by ring] at h
  have hS : S ∈ weightAtMost p dep K 1 L := by rw [hSDef]; exact sum_mem fun g _ => hAWWeight g
  obtain ⟨R, hRDef⟩ : ∃ R : CoordPolynomial K dep, R = ∑ i ∈ Finset.range n, S ^ i * C c ^ (n - 1 - i) := ⟨_, rfl⟩
  have hGeomMul : R * (S - C c) = S ^ n - C c ^ n := by rw [hRDef]; exact geom_sum₂_mul S (C c) n
  have hR : R ∈ weightAtMost p dep K 1 (n * L) := by
    rw [hRDef]
    refine sum_mem fun i hi => ?_
    have h1 := mul_mem_weightAtMost (pow_mem_weight_le hS i) (constant_mem_weight_at_most2 p (dep := dep) le_rfl (c ^ (n - 1 - i)))
    rw [add_zero, map_pow] at h1
    refine weight_at_most_mono11 p ?_ h1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (by linarith)
  have hIndexJ : (S ^ n - C c ^ n) * P ∈ J * weightAtMost p dep K 1 e := by
    rw [← hGeomMul, show R * (S - C c) * P = (S - C c) * (R * P) by ring]
    exact Submodule.mul_mem_mul hSubMemJ (weight_at_most_mono11 p (by rw [heDef]; linarith) (mul_mem_weightAtMost hR hP0))
  have hSn : S ^ n * P ∈ Submodule.span K {(∏ g, v g) ^ T} * weightAtMost p dep K 1 e ⊔ J * weightAtMost p dep K
      1 e := by
    rw [hSDef, Finset.sum_pow', Finset.sum_mul]
    refine sum_mem fun φ _ => ?_
    obtain ⟨g, hg⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := φ) (n := T)
      (by rw [Fintype.card_fin, hn])
    obtain ⟨F, hFSubset, hFCard⟩ := Finset.exists_subset_card_eq hg
    have hFg : ∀ i ∈ F, φ i = g := fun i hi => (Finset.mem_filter.1 (hFSubset hi)).2
    have hProdFEqPow : ∏ i ∈ F, A (φ i) * W (φ i) = (A g * W g) ^ T := by
      rw [← hFCard, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hFg i hi]
    have hcard : (T : ℝ) + (Fᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl F
      rw [hFCard, Fintype.card_fin] at h
      exact_mod_cast h
    have hnLSplit : (n : ℝ) * L = T * L + Fᶜ.card * L := by rw [← hcard]; ring
    have hTMulOneLe : (T : ℝ) * 1 ≤ T * L := mul_le_mul_of_nonneg_left hOneLeL (Nat.cast_nonneg T)
    have hQ := prod_mem_weight_at_most_sum5 p Fᶜ (fun i => A (φ i) * W (φ i)) (fun _ => L) fun i _ => hAWWeight (φ i)
    rw [Finset.sum_const, nsmul_eq_mul] at hQ
    rw [← Finset.prod_mul_prod_compl F, hProdFEqPow]
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hP g)
    obtain ⟨q, hq, hqMulEq⟩ := Submodule.mem_span_singleton_mul.1 hx
    rw [← hxy, ← hqMulEq, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [show (A g * W g) ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * (v g ^ T * q) =
          (W g * v g) ^ T * (A g ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * q) by ring, hWMulVEqProd g]
      refine Submodule.mem_span_singleton_mul.2
          ⟨_, weight_at_most_mono11 p ?_ (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le (hA g) T) hQ) hq), rfl⟩
      rw [heDef]; linarith
    · exact mul_mem_submodule_mul_weight_of_le p J (by rw [heDef]; linarith) (mul_mem_weightAtMost (pow_mem_weight_le
        (hAWWeight g) T) hQ) hy
  have hPowMulDecomp : C (c ^ n) * P = S ^ n * P - (S ^ n - C c ^ n) * P := by rw [map_pow]; ring
  have hmem : C (c ^ n) * P ∈ Submodule.span K
      {(∏ g, v g) ^ T} * weightAtMost p dep K 1 e ⊔ J * weightAtMost p dep K 1 e := by
    rw [hPowMulDecomp]; exact sub_mem hSn (Submodule.mem_sup_right hIndexJ)
  have hPc : (c ^ n)⁻¹ • (C (c ^ n) * P) = P := by
    rw [C_mul', smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
  rw [← hPc]
  exact Submodule.smul_mem _ _ hmem
end

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
