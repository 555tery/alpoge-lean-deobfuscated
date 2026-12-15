/- Reading edition
A non-central element of GL2(𝔽ₚ) of order prime to p fixes exactly two points of the
projective line over 𝔽_{p²}.
-/

module

public import P.Consequences.Q.QuadraticFieldProjectiveAction
public import P.Consequences.N.NoncentralMatrixTraceFreeDeterminant
public import P.Consequences.Q.QuadraticRootsInFp2
public import P.Consequences.S.SplitMatrixProjectiveFixedPoints

@[expose] public section

namespace ArithmeticResults

variable {p : ℕ} [Fact p.Prime]

theorem card_fixed_points_noncentral_eq_two {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    {x | quadraticProjectiveAction p g x = x}.ncard = 2 := by
  set f := algebraMap (ZMod p) (GaloisField p 2)
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
  set G := Matrix.GeneralLinearGroup.map f g
  have hG : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f.mapMatrix M := rfl
  have hStepError : Matrix.trace (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f M.trace := by
    rw [hG]; simp [Matrix.trace_fin_two]
  have hDetAux4 : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)).det = f M.det := by
    rw [hG, RingHom.map_det]
  have hDiscrNeZero : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro h
    apply det_twice_sub_trace_ne_zero hg hp
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two]
    simp
    linear_combination -h
  obtain ⟨z, hz⟩ := quadratic_has_root_in_fp2 (p := p) (-M.trace) M.det
  have key := ncard_fixed_points_eq_two_of_split G ⟨z, by rw [hStepError, hDetAux4]; simpa [sub_eq_add_neg] using hz⟩
    (by
      rw [hStepError, hDetAux4]
      intro h
      apply hDiscrNeZero
      apply f.injective
      simpa [map_sub, map_mul, map_pow, map_ofNat] using h)
  exact key

end ArithmeticResults
