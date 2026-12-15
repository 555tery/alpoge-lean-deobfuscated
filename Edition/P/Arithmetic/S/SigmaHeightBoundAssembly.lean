/- Reading edition
Combines exceptional monotonicity with a real inequality chaining height estimates to
prove a height bound in terms of section values.
-/

module
public import P.Arithmetic.S.SectionNormFactorialBound
public import P.Arithmetic.S.SectionHeightAlternative
public import P.Arithmetic.H.HeightBoundsFromLocalScaling

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open StatementData NumberField Module Height ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Complete2.ParameterHeightAssembly

private theorem exceptional_mono5 {e e' : ℕ} {ι R : Type} [CommRing R] {x : ι → R} (hx : Exceptional2 e' x)
    (h : e' ≤ e) : Exceptional2 e x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hWitness⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hWitness⟩

private theorem height_le_of_scaled_height_bound {H h Λ B C d m L K : ℝ} (hB : H ≤ B * (d + h)) (h₁ : h ≤ m * Λ + 2 * d * L)
    (h₂ : -(2 * d * L) ≤ m * Λ) (hB₀ : 0 ≤ B) (hd : 0 ≤ d) (hm : 1 ≤ m) (hL : 0 ≤ L) (hLK : L ≤ K)
    (hBmLe : B * m ≤ C) (hBK : B * (K + K + 1) ≤ C) (hKC : K + K + 1 ≤ C) : H ≤ C * (Λ + d * C) := by
  have hH : H ≤ B * d * (1 + 2 * L) + B * (m * Λ) := by nlinarith [mul_le_mul_of_nonneg_left h₁ hB₀]
  have hB2 : B * (1 + 2 * L) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * L ≤ K + K + 1) hB₀) hBK
  have hC : 1 ≤ C := by linarith
  have e₁ : B * d * (1 + 2 * L) ≤ d * C := by nlinarith [mul_le_mul_of_nonneg_left hB2 hd]
  rcases le_or_gt 0 Λ with hΛ | hΛ
  · have e₂ : B * (m * Λ) ≤ C * Λ := by nlinarith [mul_le_mul_of_nonneg_right hBmLe hΛ]
    have e₃ : d * C ≤ d * C * C := by nlinarith [mul_le_mul_of_nonneg_left hC (mul_nonneg hd (by linarith : (0 : ℝ) ≤ C))]
    nlinarith
  · have e₂ : B * (m * Λ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB₀ (by nlinarith)
    have e₄ : m * Λ ≤ Λ := by nlinarith
    have e₅ : 2 * d * L ≤ d * (C - 1) := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * L ≤ C - 1) hd]
    have e₆ : 0 ≤ C * (Λ + d * C - d) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

theorem sigma_height_bound_holds : ParameterHeightAssembly := by
  intro hl G G' hL hS hT hH g P T q s m t a σ hP hs hm₀ hProductBound3 ht ha hσ h₀ hind hSection F _ _ z hz
  have hG : Good G := hL.1
  have le' : ∀ {i x : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hL.le hx hi
  have h₈ : G^[8] g ≤ G' g := le' le_rfl (by norm_num)
  have hEightBound2 : ContainsAlgebraicElementsOfSize (G^[8] g) (P.x ∘ T) z := fun f hf => mem_ring_of_contains_bounded z hz h₈ hf
  rcases exceptional_or_height_le_sections hG hS hH hP hσ h₀ hind z hEightBound2 with hE | hB
  · exact Or.inl (exceptional_mono5 hE h₈)
  refine Or.inr fun c hc => ?_
  have hg₁ : g + 1 ≤ G^[1] g := hG.lowerTail g
  have hN₃ : G (G (g + 1)) ≤ G^[3] g := hG.growth_le_step (hG.growth_le_step hg₁)
  have hZBound2 : ContainsAlgebraicElementsOfSize (G (G (g + 1))) (P.x ∘ T) z :=
    fun f hf => mem_ring_of_contains_bounded z hz (le' hN₃ (by norm_num)) hf
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hg' : g ≤ G' g := le' (hG.le_growth_iterate 0 g) (by norm_num)
  have hgGrowth : G g ≤ G' g := le' (i := 1) le_rfl (by norm_num)
  have mem : ∀ {x : P.K}, AlgOfSize2 g (P.x ∘ T) x → x ∈ z.A := fun hx => mem_ring_of_contains_bounded z hz hg' hx
  have hInvMemA : ∀ {x : P.K}, AlgOfSize2 g (P.x ∘ T) x → x⁻¹ ∈ z.A :=
    fun hx => mem_ring_of_contains_bounded z hz hgGrowth (hS.1 E g _ _ hx hx).2.2.2.1
  have hb : ∀ (w : IndexSet F) l, w.norm ((z.val ∘ σ) l * (fun i => z.val (a i)) (c w) ^ m) ≤
      w.bound (factorialPNat (G (G (g + 1)))) := fun w l => by
    have h := norm_val_mul_pow_le_bound_factorial hl hG hS hT hP hs hProductBound3 ht (fun i => (ha i).2) hσ hSection z hZBound2 w (c w) (hc w) l
    rwa [mem_and_val_mul z (mem (hσ l)) (pow_mem (mem (ha _).2) m), val_pow2 z (mem (ha _).2)] at h
  have hSigmaZero : z.val (σ 0) ≠ 0 := (val_inv_and_val_ne_zero z (mem (hσ 0)) (hInvMemA (hσ 0)) h₀).2
  have hβ : ∀ i, z.val (a i) ≠ 0 := fun i => (val_inv_and_val_ne_zero z (mem (ha i).2) (hInvMemA (ha i).2) (ha i).1).2
  obtain ⟨h₁, h₂⟩ := height_bounds_of_scaled_coordinates hl (z.val ∘ σ) (fun i => z.val (a i)) c _ hSigmaZero hβ hb
  have hN3 : (G (G (g + 1))).factorial ≤ G^[4] g := hG.factorial_le_growth hN₃
  have hLK : Real.log ((factorialPNat (G (G (g + 1))) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hN3)
  have hK₁ : G^[4] g + G^[4] g + 1 ≤ G^[6] g :=
    hG.val_add_le (hG.val_add_le le_rfl le_rfl) (by have := hG.add_le_iterate 5 g; omega)
  have hKC : G^[4] g + G^[4] g + 1 ≤ G' g := le' hK₁ (by norm_num)
  have hBK : G^[8] g * (G^[4] g + G^[4] g + 1) ≤ G' g :=
    le' (hG.val_prod_le_add le_rfl (hG.up hK₁ (by norm_num))) (by norm_num)
  have hBmLe : G^[8] g * m ≤ G' g :=
    le' (hG.val_prod_le_add le_rfl (hG.up (hProductBound3.trans (hG.le_growth_iterate 0 g)) (by norm_num))) (by norm_num)
  exact height_le_of_scaled_height_bound hB h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hm₀)
    (Real.log_natCast_nonneg _) hLK (by exact_mod_cast hBmLe) (by exact_mod_cast hBK) (by exact_mod_cast hKC)

end ArithmeticCore.Complete2
