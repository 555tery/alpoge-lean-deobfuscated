/- Reading edition
Expresses each ternary theta component as a finite kernel-weighted sum of products of
one-variable partial theta functions of level 24p, using absolute summability of product
series.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Real Matrix UpperHalfPlane

namespace ThetaDecomposition

theorem summable_prod_and_tsum_prod (n : ℕ) (f : Fin n → ℤ → ℂ)
    (hf : ∀ i, Summable fun m => ‖f i m‖) :
    Summable (fun v : Fin n → ℤ => ‖∏ i, f i (v i)‖) ∧
      ∑' v : Fin n → ℤ, ∏ i, f i (v i) = ∏ i, ∑' m, f i m := by
  induction n with
  | zero => simpa using Summable.of_finite
  | succ n ih =>
    obtain ⟨hs, ht⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    let e := Fin.consEquiv fun _ : Fin (n + 1) => ℤ
    have he : ∀ z : ℤ × (Fin n → ℤ), ∏ i, f i (e z i) = f 0 z.1 * ∏ i, f i.succ (z.2 i) := by
      intro z
      rw [Fin.prod_univ_succ]
      simp [e, Fin.consEquiv_apply]
    constructor
    · rw [← e.summable_iff]
      have h2 := summable_mul_of_summable_norm (R := ℝ) (f := fun a => ‖f 0 a‖)
        (g := fun w : Fin n → ℤ => ‖∏ i, f i.succ (w i)‖) (by simpa using hf 0) (by simpa using hs)
      refine h2.congr fun z => ?_
      simp only [Function.comp_apply, he, norm_mul]
    · rw [← e.tsum_eq, Fin.prod_univ_succ, ← ht, tsum_mul_tsum_of_summable_norm (hf 0) hs]
      exact tsum_congr fun z => he z

theorem summable_partialTheta_terms (M : ℕ) [NeZero M] (r : ZMod M) (τ : ℂ)
    (hτ : 0 < τ.im) :
    Summable fun m : ℤ =>
      ‖if (m : ZMod M) = r then Complex.exp (π * Complex.I * τ * m ^ 2 / M) else 0‖ := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h := summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff 0 (τ / M)).mpr
    (by rw [Complex.div_natCast_im]; exact div_pos hτ hM))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) h
  split_ifs
  · refine le_of_eq (congrArg norm ?_)
    unfold jacobiTheta₂_term
    congr 1
    ring
  · simp

end ThetaDecomposition

open ThetaDecomposition in
theorem theta_component_decomposition : ThetaComponentAsUnaryProduct := by
  intro p _ κ hκ τ x
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (24 * p) := ⟨by positivity⟩
  have hs : ∀ r : ZMod (24 * p), Summable fun m : ℤ =>
      ‖if (m : ZMod (24 * p)) = r then
        Complex.exp (π * Complex.I * τ * m ^ 2 / ((24 * p : ℕ) : ℂ)) else 0‖ :=
    fun r => summable_partialTheta_terms (24 * p) r τ τ.im_pos
  have key : ∀ v : Fin 3 → ℤ, (if (fun i => (v i : ZMod p)) = x then
      (κ v : ℂ) * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0) =
      ∑ c : Fin 3 → ZMod (24 * p),
        if (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x then
          (κ (fun i => ((c i).val : ℤ)) : ℂ) * ∏ i, (if (v i : ZMod (24 * p)) = c i then
            Complex.exp (π * Complex.I * τ * (v i : ℂ) ^ 2 / ((24 * p : ℕ) : ℂ)) else 0)
        else 0 := by
    intro v
    rw [Finset.sum_eq_single (fun i => (v i : ZMod (24 * p)))]
    · have hcast : (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (v i : ZMod (24 * p))) =
          fun i => (v i : ZMod p) := by
        funext i
        simp
      have hVal2 : κ (fun i => ((v i : ZMod (24 * p)).val : ℤ)) = κ v := by
        have hWitness : v = (fun i => ((v i : ZMod (24 * p)).val : ℤ)) +
            24 • (fun i => (p : ℤ) * (v i / (24 * p : ℕ))) := by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, ZMod.val_intCast]
          have := Int.emod_add_mul_ediv (v i) ((24 * p : ℕ) : ℤ)
          push_cast at this ⊢
          rw [nsmul_eq_mul]
          push_cast
          linarith
        conv_rhs => rw [hWitness]
        exact (hκ _ _).symm
      have hProdBound : ∏ i, (if (v i : ZMod (24 * p)) = (v i : ZMod (24 * p)) then
          Complex.exp (π * Complex.I * τ * (v i : ℂ) ^ 2 / ((24 * p : ℕ) : ℂ)) else 0) =
          Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) := by
        simp only [ite_true, ← Complex.exp_sum]
        congr 1
        simp only [dotProduct, Fin.sum_univ_three]
        push_cast
        field_simp
        ring
      rw [hcast, hVal2, hProdBound]
    · intro c _ hc
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ (v i : ZMod (24 * p)) := by
        by_contra hNonzero
        push Not at hNonzero
        exact hc (funext hNonzero)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])]
      simp
    · simp
  unfold thetaComponent residueTheta
  rw [tsum_congr key, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [tsum_mul_left, (summable_prod_and_tsum_prod 3 _ fun i => hs (c i)).2]
    · simp
  · intro c _
    split_ifs
    · exact ((summable_prod_and_tsum_prod 3 _ fun i => hs (c i)).1.of_norm).mul_left _
    · exact summable_zero

end ArithmeticCore.ExtendedVars.RationalPlaces
