/- Reading edition
Combines uniform coordinate bounds and system height estimates with growth and
discriminant inequalities to derive a lifted elimination bound.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.CenteredGaussianCombinations

namespace EliminationBound

private theorem le_growth16 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem growth_le_lift5 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (le_growth16 h.1) 98 b)

private theorem small_mono17 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {H : MvPolynomial ι ℤ}
    (h : Small2 β m H) (hmn : m ≤ n) : Small2 β n H :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

private theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end EliminationBound

open EliminationBound in
theorem elimination_of_system_height : EliminationOfSystemHeight := by
  intro hSetup8 G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v h0 hDetAux4 hWitness hvRho
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : S.UniformCoordinateBounds (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    hSetup8 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) (fun d => by positivity)
      fun lead hlead => hN S lead n hlead hn hρ
  rcases hB F x v ⟨h0, hDetAux4, hWitness, hvRho⟩ with ⟨H, hH, hs, hx⟩ | hle
  · exact Or.inl ⟨H, hH, small_mono17 hs (growth_le_lift5 hL n), hx⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, growthValue]
    gcongr
    · exact one_add_log_abs_discr_nonneg F
    · exact_mod_cast growth_le_lift5 hL _

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
