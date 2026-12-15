/- Reading edition
Shows that for primes p ≥ 20 and n among 1, 7, 13, 19, some ternary theta component is
nonzero, using that short integer vectors are determined by their reductions mod p.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix UpperHalfPlane

namespace ThetaNonvanishing

private lemma abs_le_six_of_dotProduct_le {v : Fin 3 → ℤ} (hWitness : v ⬝ᵥ v ≤ 38) (i : Fin 3) : |v i| ≤ 6 := by
  simp only [dotProduct, Fin.sum_univ_three] at hWitness
  have h0 := mul_self_nonneg (v 0)
  have h1 := mul_self_nonneg (v 1)
  have h2 := mul_self_nonneg (v 2)
  have hi : v i * v i ≤ 38 := by fin_cases i <;> simp <;> nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma eq_of_cast_eq_of_small_norm {p : ℕ} (hp : 20 ≤ p) {v w : Fin 3 → ℤ} (hWitness : v ⬝ᵥ v ≤ 38)
    (hw : w ⬝ᵥ w ≤ 38) (h : (fun i => (v i : ZMod p)) = fun i => (w i : ZMod p)) : v = w := by
  funext i
  have hd : (p : ℤ) ∣ w i - v i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
  have hNormLe := abs_le_six_of_dotProduct_le hWitness i
  have hwi := abs_le_six_of_dotProduct_le hw i
  have hlt : |w i - v i| < p := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hp
    rw [abs_lt] at *; rw [abs_le] at hNormLe hwi; constructor <;> linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hd hlt]

private lemma exists_theta_component_ne_zero (h : ThetaComponentQExpansion) {p n : ℕ} [Fact p.Prime]
    {κ : (Fin 3 → ℤ) → ℤ} (hp : 20 ≤ p) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    (hκ : IsTernaryThetaKernel n κ) (v₀ : Fin 3 → ℤ) (hWitness : v₀ ⬝ᵥ v₀ = 2 * n) (h6 : (6 : ℤ) ∣ ∑ i, v₀ i) :
    ∃ (x : Fin 3 → ZMod p) (τ : ℍ), thetaComponent κ τ x ≠ 0 := by
  have hThreeEight : (2 * n : ℤ) ≤ 38 := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨b, hb, hNonneg6⟩ := h p n κ hp hn hκ (fun i => (v₀ i : ZMod p))
  have hEvalBNe2 : b 0 = κ v₀ := by
    rw [hNonneg6, finsum_eq_single _ v₀]
    · rw [finsum_eq_if, ite_eq_left ⟨hWitness, rfl⟩]
    · intro w hw
      rw [finsum_eq_if, ite_eq_right]
      rintro ⟨hWeightAux4, hwx⟩
      exact hw (eq_of_cast_eq_of_small_norm hp (hWeightAux4 ▸ hThreeEight) (hWitness ▸ hThreeEight) hwx)
  have hKappaPos : κ v₀ ≠ 0 := by
    intro h0
    have := hκ.1 v₀
    rw [ite_eq_left ⟨h6, by rw [hWitness]⟩, h0] at this
    norm_num at this
  refine ⟨fun i => (v₀ i : ZMod p), ?_⟩
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : ∀ τ : ℍ, HasSum (fun m => (b m : ℂ) • Function.Periodic.qParam p τ ^ m)
      ((fun _ : ℍ => (0 : ℂ)) τ) := by
    intro τ
    simpa [smul_eq_mul, imported_bound_spec τ] using (hb τ).2
  have ht := tendsto_atImInfty_of_hasSum_qExpansion hpos hsum
  have hZeroAux : ((b 0 : ℤ) : ℂ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact hKappaPos (by rw [← hEvalBNe2]; exact_mod_cast hZeroAux)

end ThetaNonvanishing

open ThetaNonvanishing in
theorem theta_component_nonvanishing (h : ThetaComponentQExpansion) : ThetaComponentNonvanishing := by
  intro p n _ κ hp hn hκ
  rcases hn with rfl | rfl | rfl | rfl
  · exact exists_theta_component_ne_zero h hp (by norm_num) hκ ![1, -1, 0] (by decide) (by decide)
  · exact exists_theta_component_ne_zero h hp (by norm_num) hκ ![3, 2, 1] (by decide) (by decide)
  · exact exists_theta_component_ne_zero h hp (by norm_num) hκ ![4, -3, -1] (by decide) (by decide)
  · exact exists_theta_component_ne_zero h hp (by norm_num) hκ ![6, 1, -1] (by decide) (by decide)

end ArithmeticCore.ExtendedVars.RationalPlaces
