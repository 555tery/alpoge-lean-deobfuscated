/- Reading edition
Establishes monotonicity of integral lifting bounds, transfers polynomial relations to
Witt vectors, and bounds the normalized logarithmic norm by the logarithmic house.
-/

import P.NumberFields.E.ExplicitPolynomialBoundParameters
import P.NumberFields.C.CurveInputHeightNonnegativity

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}

theorem BoundedIntegralForm.mono {Λ Λ' : ℝ} (hG : BoundedIntegralForm a N Λ G) (hΛ : Λ ≤ Λ') : BoundedIntegralForm a N Λ' G :=
  ⟨hG.nonneg.trans hΛ, hG.form, fun i m => (hG.size i m).trans hΛ, hG.lead⟩

theorem wt_nonneg (a : ℕ) (l : Fin 5) : 0 ≤ wt a l := by
  fin_cases l <;> simp [wt]

theorem weaken_factorial_parameter (ha : 1 ≤ a) (l : Fin 5) : wt a l ≤ a := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases l <;> simp [wt, h]

theorem IntegralRootLifting.mono {Λ Λ' h : ℝ} {m₀ : 𝓞 F} {z : Fin 5 → 𝓞 F} (hz : IntegralRootLifting a N Λ G h m₀ z)
    (hΛ : Λ ≤ Λ') : IntegralRootLifting a N Λ' G h m₀ z where
  rel i := ⟨(hz.rel i).1, fun m => ((hz.rel i).2.1 m).trans hΛ, (hz.rel i).2.2⟩
  baseBound11 := hz.baseBound11.trans hΛ
  size l := (hz.size l).trans (mul_le_mul_of_nonneg_left (by linarith) (wt_nonneg a l))
  norm := le_trans (by linarith) hz.norm
  ne := hz.ne
  off := hz.off

omit [NumberField F] in
theorem eval_rho_map_eq_zero {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* ResidueClosureWittVectors p) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) (q : Fin 2)
    (h : MvPolynomial.eval z (rho2 G m₀ q) = 0) :
    MvPolynomial.eval (fun l => σ (z l)) (rho2 (G.map (MvPolynomial.map σ)) (σ m₀) q) = 0 := by
  have e := MvPolynomial.eval₂_comp_left σ (RingHom.id _) z (rho2 G m₀ q)
  rw [map_eval_coeff, MvPolynomial.eval_map]
  simpa [h, Function.comp_def] using e.symm

theorem mem_witt_null_space_one {p : ℕ} [Fact p.Prime] {n k : ℕ} {ρ : Fin 2 → MvPolynomial (Fin 5) (ResidueClosureWittVectors p)} {u : ℕ → Fin 5}
    {g : ℕ → ℕ} {τ : Fin 5 → ℝ} {γ : ℕ → ℝ} {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 5 => n}
    (h₁ : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k) (h₂ : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) τ (γ 0))
    (h₃ : P ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p _ _ (MvPolynomial.X (u 0)) ^ g 0} ⊔
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k fun i => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (wittVariables p (fun _ : Fin 5 => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) * weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k) :
    P ∈ wittNullSpace p n k ρ u g τ γ 1 := by
  simp only [wittNullSpace, ArithmeticCore.null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf]
  exact ⟨⟨h₁, h₂⟩, fun _ => h₃⟩

theorem log_norm_le_log_house (x : 𝓞 F) : logNorm2 x ≤ logHouse x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [logNorm2, div_le_iff₀ hd, mul_comm]
  exact integer_log_height_norm_le x

end ArithmeticCore.NumberFields
