/- Reading edition
Clears denominators in polynomial expressions involving auxiliary values and reduces
modulo a monic polynomial to transfer relations to another root with invertible
denominator.
-/

module
public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def HasDenominatorClearing (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, evaluationHom2 c x dl * v f = evalCoeffPoly c x Θ (el f)) →
      evaluationHom2 c x dl ^ N * aeval (frameValues c x Θ v) g = evalCoeffPoly c x Θ a

theorem has_denominator_clearing_constant (n : ℤ) : HasDenominatorClearing dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [evalCoeffPoly, Polynomial.eval₂_C]; simp [evaluationHom2]⟩

theorem has_denominator_clearing_variable (n : (γ ⊕ ι) ⊕ Option Φ) : HasDenominatorClearing dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [frameValues, evalCoeffPoly, evaluationHom2]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [frameValues, evalCoeffPoly]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hWitness => by simpa [frameValues] using hWitness f⟩

theorem has_denominator_clearing_add {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : HasDenominatorClearing dl el g) (hh : HasDenominatorClearing dl el h) :
    HasDenominatorClearing dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hWitness => ?_⟩
  have h1 := ha S c x Θ v hWitness
  have h2 := hb S c x Θ v hWitness
  simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem has_denominator_clearing_mul {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : HasDenominatorClearing dl el g) (hh : HasDenominatorClearing dl el h) :
    HasDenominatorClearing dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hWitness => ?_⟩
  have h1 := ha S c x Θ v hWitness
  have h2 := hb S c x Θ v hWitness
  simp only [evalCoeffPoly, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem has_denominator_clearing (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : HasDenominatorClearing dl el g :=
  MvPolynomial.induction_on g (has_denominator_clearing_constant dl el) (fun _ _ => has_denominator_clearing_add dl el)
    (fun _ n hp => has_denominator_clearing_mul dl el hp (has_denominator_clearing_variable dl el n))

theorem eval_coeff_poly_mod_by_monic {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalCoeffPoly c x Θ W = 0) :
    evalCoeffPoly c x Θ (a %ₘ W) = evalCoeffPoly c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem eval_coeff_poly_eq_zero_of_coeff_eq_zero {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, evaluationHom2 c x (r.coeff k) = 0) : evalCoeffPoly c x Θ r = 0 := by
  have hRMapZero : r.map (evaluationHom2 c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [evalCoeffPoly, ← Polynomial.eval_map, hRMapZero, Polynomial.eval_zero]

theorem frame_relations_specialize : FrameRelationsSpecialize := by
  unfold FrameRelationsSpecialize VanishesOnIdeal
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hSmallDeg hX hWitness hrel hunit hΘ hv' g hg
  rw [differenceChartEquations, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := has_denominator_clearing dl el g
  have hK := ha K c x ϑ v hWitness
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : evalCoeffPoly c x ϑ (a %ₘ W) = 0 := (eval_coeff_poly_mod_by_monic c x ϑ a W hX).trans hK.symm
  have hModAux := hSmallDeg (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : evalCoeffPoly c' x' Θ (a %ₘ W) = 0 := eval_coeff_poly_eq_zero_of_coeff_eq_zero c' x' Θ _ fun k => hrel _ (hModAux k)
  rw [eval_coeff_poly_mod_by_monic c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end ArithmeticCore.V.Derivations2
