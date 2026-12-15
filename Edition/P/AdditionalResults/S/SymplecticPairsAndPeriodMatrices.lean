/- Reading edition
Defines subtraction of paired basis components and uses imaginary pairing identities for a
positive definite Hermitian form to establish invertibility and the period matrix
condition.
-/

import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section ThetaRelation
variable {W : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {T : W →ₗ[ℚ] W}

def symplecticRemainder (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) {κ : Type} [Fintype κ] (e f : κ → W) (w : W) : W :=
  w - (∑ i, β w (f i) • e i - ∑ i, β w (e i) • f i)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {s : Matrix κ κ ℤ}
end ThetaRelation

theorem det_ne_zero_and_period_matrix {E : Matrix (Fin g) (Fin g) ℂ} (h : H.PosDef) {c : ℝ} (hc : 0 < c)
    (decodeCentered : ∀ i j, ((Nᴴ * H * N) i j).im = 0) (hIdem4 : ∀ i j, ((Eᴴ * H * E) i j).im = 0)
    (decodeShift : ∀ i j, ((Nᴴ * H * E) i j).im = if i = j then c else 0) :
    N.det ≠ 0 ∧ CellAssignment (N⁻¹ * E) := by
  have real : ∀ {A : Matrix (Fin g) (Fin g) ℂ}, (∀ i j, (A i j).im = 0) → A.map star = A :=
    fun hA => Matrix.ext fun i j => Complex.conj_eq_iff_im.2 (hA i j)
  have powAct : ∀ (A : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      star (A *ᵥ z) = A.map star *ᵥ star z := fun A z => by
    ext i; simp [mulVec, dotProduct]
  have mm : ∀ A B : Matrix (Fin g) (Fin g) ℂ, (A * B).map star = A.map star * B.map star :=
    fun A B => by ext i j; simp [mul_apply]
  have height_bound_of_offdiag : ∀ A : Matrix (Fin g) (Fin g) ℂ, Aᴴ = (A.map star)ᵀ := fun A => rfl
  have c0 : (2 * Complex.I * c : ℂ) ≠ 0 := by simp [hc.ne']
  have hNoPrimeFactor : Nᴴ * H * E - (Nᴴ * H * E).map star = (2 * Complex.I * c : ℂ) • 1 := by
    ext i j
    have := decodeShift i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, this, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
    ring
  have inj : ∀ z, N *ᵥ z = 0 → z = 0 := fun z hz => by
    have h1 : (Nᴴ * H * N) *ᵥ star z = 0 := by
      rw [← real decodeCentered, ← powAct, ← mulVec_mulVec, hz, mulVec_zero, star_zero]
    have h2 : N *ᵥ star z = 0 := by
      by_contra hn
      have := h.dotProduct_mulVec_pos hn
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h1] at this
      simp at this
    have h3 : ∀ y, N *ᵥ y = 0 → (Nᴴ * H * E)ᴴ *ᵥ y = 0 := fun y hy => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec,
        ← mulVec_mulVec, hy, mulVec_zero, mulVec_zero]
    have h4 := congrArg star (h3 _ h2)
    rw [powAct, star_star, star_zero] at h4
    have h5 : (Nᴴ * H * E)ᴴ.map star = (Nᴴ * H * E)ᵀ := Matrix.ext fun _ _ => star_star _
    have h6 := congrArg (fun A => Aᵀ *ᵥ z) hNoPrimeFactor
    simp only [transpose_sub, sub_mulVec] at h6
    rw [← h5, h4, ← height_bound_of_offdiag, h3 z hz, transpose_smul, transpose_one, smul_mulVec, one_mulVec,
      sub_zero] at h6
    exact (smul_eq_zero.1 h6.symm).resolve_left c0
  have inj' : Function.Injective N.mulVec :=
    (injective_iff_map_eq_zero N.mulVecLin).2 inj
  have d0 : N.det ≠ 0 := fun h0 => by
    obtain ⟨v, v0, hWitness⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact v0 (inj v hWitness)
  have hG := h.conjTranspose_mul_mul_same inj'
  obtain ⟨Ω, rfl⟩ : ∃ Ω, E = N * Ω := ⟨N⁻¹ * E, by rw [mul_nonsing_inv_cancel_left _ _ d0.isUnit]⟩
  rw [nonsing_inv_mul_cancel_left _ _ d0.isUnit]
  refine ⟨d0, ?_⟩
  have e1 : Nᴴ * H * (N * Ω) = Nᴴ * H * N * Ω := by simp only [Matrix.mul_assoc]
  have e2 : (N * Ω)ᴴ * H * (N * Ω) = Ωᴴ * (Nᴴ * H * N * Ω) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1] at hNoPrimeFactor
  rw [e2] at hIdem4
  have inducedMap := real decodeCentered
  generalize Nᴴ * H * N = G at *
  have equalityExponent : Gᵀ = G := by rw [← inducedMap, ← height_bound_of_offdiag, hG.1.eq, inducedMap]
  rw [mm, inducedMap] at hNoPrimeFactor
  have k1_2 : G * Ω.map star = G * Ω - (2 * Complex.I * c : ℂ) • 1 := by rw [← hNoPrimeFactor]; abel
  have k2 : Ωᴴ * G = Ωᵀ * G - (2 * Complex.I * c : ℂ) • 1 := by
    have := congrArg transpose k1_2
    rwa [transpose_mul, transpose_sub, transpose_mul, equalityExponent, transpose_smul, transpose_one] at this
  have hLower8 := real hIdem4
  have hFirstTerm : Ωᴴ.map star = Ωᵀ := by ext; simp
  rw [mm, mm, inducedMap, hFirstTerm, k1_2, ← Matrix.mul_assoc Ωᴴ, k2, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, sub_right_inj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at hLower8
  have hyPolar : Ωᵀ = Ω := smul_right_injective _ c0 hLower8
  refine ⟨hyPolar, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin g) (Fin g) ℂ, Y = (Ω.map Complex.im).map (↑) := ⟨_, rfl⟩
  have one_le_y : Ω - Ω.map star = (2 * Complex.I : ℂ) • Y := by
    ext i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, hY]
    simp
    ring
  have y2 : G * Y = (c : ℂ) • 1 := by
    rw [← Matrix.mul_sub, one_le_y, Matrix.mul_smul, mul_smul _ (c : ℂ)] at hNoPrimeFactor
    exact smul_right_injective _ (by simp) hNoPrimeFactor
  have hCubeAux : Y = (c : ℂ) • G⁻¹ := by
    have := congrArg (G⁻¹ * ·) y2
    simpa only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hG.isUnit),
      Matrix.mul_smul, Matrix.mul_one] using this
  have hTripleLeQuadruple : Y.PosDef := hCubeAux ▸ hG.inv.smul (by exact_mod_cast hc)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg Complex.im (congrFun (congrFun hyPolar i) j)
  · have := hTripleLeQuadruple.dotProduct_mulVec_pos (x := hcLe2 x) fun h0 => hx (funext fun i => by
      simpa [hcLe2] using congrFun h0 i)
    have e : star (hcLe2 x) ⬝ᵥ Y *ᵥ hcLe2 x = ((star x ⬝ᵥ Ω.map Complex.im *ᵥ x : ℝ) : ℂ) := by
      simp [hY, hcLe2, dotProduct, mulVec]
    rw [e] at this
    exact_mod_cast this

theorem period_map_injective (h : CellAssignment Ω) {a b : V (Fin g)} (e : remaining_condition Ω a = remaining_condition Ω b) : a = b := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  exact P.injective (by rwa [hP])

end ThetaArithmetic.T
