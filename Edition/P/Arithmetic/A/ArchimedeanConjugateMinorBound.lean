/- Reading edition
Uses linearity of directional logarithmic derivatives and the local tangent bound to
estimate conjugate entries before applying an archimedean determinant bound.
-/

import P.Arithmetic.P.PlaceCostMinorFramework

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module ArithmeticCore.One

namespace ArchimedeanMinorBound

private lemma log_deriv_direction_linear_comb {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k) (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    directionalLogDeriv t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * directionalLogDeriv t (v b) f := by
  simp only [directionalLogDeriv, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private lemma archimedean_conjugate_ratio_bound {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k)
    (hSB : ResidueRatioPlaceBound) (hG : AdaptedTangentData k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (residueRatio x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, hGProp, hGLast⟩ := hG
  have hMulApply : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := hGProp (C b)
  rw [← hMulApply] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have hForallF : ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (directionalLogDeriv (lmulCharpolyCoeffs k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f = 0
    · simp [directionalLogDeriv, hz]
    obtain ⟨l, -, hV⟩ := hGLast f hf hz
    have hsum : directionalLogDeriv (lmulCharpolyCoeffs k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [hMulApply, log_deriv_direction_linear_comb]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) hForallF).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key

end ArchimedeanMinorBound

open ArchimedeanMinorBound in
theorem archimedean_minor_bound_holds : ArchimedeanMinorBound := by
  intro hSB hArg k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have hApplied := hArg s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (residueRatio x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, InfinitePlace.norm_embedding_eq]
      exact archimedean_conjugate_ratio_bound ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at hApplied
  exact hApplied

end ArithmeticCore.UniformExplicitBoundsForm
