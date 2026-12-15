/- Reading edition
Separates frame reduction conditions from coefficient bounds and proves that bounded
shears preserve the structural conditions while controlling growth of the norms.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.FrameReductionBounds

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

lemma delta_pow77_le_two_pow (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 77 ≤ 2 ^ δ := by
  have hL : 10 ≤ Nat.log 2 δ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hδ)
  have hlt : δ < 2 ^ (Nat.log 2 δ).succ := Nat.lt_pow_succ_log_self (by norm_num) δ
  have hle : 2 ^ Nat.log 2 δ ≤ δ := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, 10 ≤ L → 77 * (L + 1) ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  calc δ ^ 77 ≤ (2 ^ (Nat.log 2 δ).succ) ^ 77 := Nat.pow_le_pow_left hlt.le 77
    _ = 2 ^ (77 * (Nat.log 2 δ + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ Nat.log 2 δ) := Nat.pow_le_pow_right (by norm_num) (key _ hL)
    _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hle

lemma twice_shear_factor_product_le_two_pow (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 ^ δ := by
  have h1 : δ ^ 14 + 2 ≤ 2 * δ ^ 14 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  have h2 : δ ^ 62 + 2 ≤ 2 * δ ^ 62 := by
    have : 2 ≤ δ ^ 62 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  calc 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 * ((2 * δ ^ 14) * (2 * δ ^ 62)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 8 * δ ^ 76 := by ring
    _ ≤ δ * δ ^ 76 := Nat.mul_le_mul_right _ (by omega)
    _ = δ ^ 77 := by ring
    _ ≤ 2 ^ δ := delta_pow77_le_two_pow δ hδ

lemma powered_shear_growth_le_two_pow_sq (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ ≤ 2 ^ (δ ^ 2) := by
  calc 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ = (2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2))) ^ δ := by
        rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ δ) ^ δ := Nat.pow_le_pow_left (twice_shear_factor_product_le_two_pow δ hδ) δ
    _ = 2 ^ (δ ^ 2) := by rw [← pow_mul, sq]

lemma shear_growth_le_two_pow_sq (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) ≤ 2 ^ (δ ^ 2) := by
  refine le_trans ?_ (powered_shear_growth_le_two_pow_sq δ hδ)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.le_self_pow (by omega) _

def FrameReduction {F : Type} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → TenVarPoly) : Prop :=
  z ≤ 10 ∧ (∀ i, (lam i).IsHomogeneous 1 ∧ (mu i).IsHomogeneous 1) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i) ∧
    (∀ i, aeval ξ (lam i) = x i) ∧
    ∀ j : Fin 10, z ≤ j.val → IsLeadingNonconstant j (m j) ∧ (m j).totalDegree ≤ δ ∧ aeval ξ (m j) = 0 ∧
      aeval ξ (pderiv j (m j)) ≠ 0

def BoundedCoefficients (z A mulSpec : ℕ) (lam mu m : Fin 10 → TenVarPoly) : Prop :=
  (∀ i, mvPolynomialCoeffNorm (lam i) ≤ A ∧ mvPolynomialCoeffNorm (mu i) ≤ A) ∧ ∀ j : Fin 10, z ≤ j.val → mvPolynomialCoeffNorm (m j) ≤ mulSpec

lemma frame_reduction_of_bounded_frame {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → TenVarPoly} (h : IsEliminationSetup x z δ ξ lam mu m) : FrameReduction x z δ ξ lam mu m := by
  obtain ⟨hz, ⟨hl, hm, hi1, hIndexCond2⟩, hx, hT, hTail⟩ := h
  exact ⟨hz, fun i => ⟨(hl i).1, (hm i).1⟩, hi1, hIndexCond2, hx, fun j hj =>
    ⟨(hT j hj).1, (hT j hj).2.1, (hTail j hj).1, (hTail j hj).2⟩⟩

lemma bounded_frame_of_reduction_and_norms {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → TenVarPoly} (h : FrameReduction x z δ ξ lam mu m) (hn : BoundedCoefficients z (2 ^ (δ ^ 2)) (2 ^ (δ ^ 2)) lam mu m) :
    IsEliminationSetup x z δ ξ lam mu m := by
  obtain ⟨hz, hh, hi1, hIndexCond2, hx, hj⟩ := h
  exact ⟨hz, ⟨fun i => ⟨(hh i).1, (hn.1 i).1⟩, fun i => ⟨(hh i).2, (hn.1 i).2⟩, hi1, hIndexCond2⟩, hx,
    fun j hzAux3 => ⟨(hj j hzAux3).1, (hj j hzAux3).2.1, hn.2 j hzAux3⟩,
    fun j hzAux3 => ⟨(hj j hzAux3).2.2.1, (hj j hzAux3).2.2.2⟩⟩

lemma inverse_shear_bind_shear_variable (h1b : ShearPreservesBounds) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (shearInverse2 j c) (shearMap j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma shear_bind_inverse_shear_variable (h1b : ShearPreservesBounds) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (shearMap j c) (shearInverse2 j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma aeval_shear_at_inverse_point {F : Type} [Field F] (h1b : ShearPreservesBounds) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : TenVarPoly) :
    aeval (inverseShearPoint j c ξ) (bind₁ (shearMap j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have e : (fun i => aeval (inverseShearPoint j c ξ) (shearMap j c i)) = ξ := by
    funext i
    have e1 : aeval (inverseShearPoint j c ξ) (shearMap j c i) = aeval ξ (bind₁ (shearInverse2 j c) (shearMap j c i)) := by
      rw [aeval_bind₁]; rfl
    rw [e1, inverse_shear_bind_shear_variable h1b j c b hb i, aeval_X]
  rw [e]

lemma homogeneous_one_bind (f : Fin 10 → TenVarPoly) (hf : ∀ i, (f i).IsHomogeneous 1) (P : TenVarPoly) (hP : P.IsHomogeneous 1) :
    (bind₁ f P).IsHomogeneous 1 := by
  have := hP.aeval (g := f) hf
  simpa using this

lemma shear_variable_homogeneous (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (shearMap j c i).IsHomogeneous 1 := by
  unfold shearMap
  split_ifs
  · exact (isHomogeneous_X ℤ i).add (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma inverse_shear_variable_homogeneous (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (shearInverse2 j c i).IsHomogeneous 1 := by
  unfold shearInverse2
  split_ifs
  · exact (isHomogeneous_X ℤ i).sub (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma frame_reduction_shear {F : Type} [Field F] (h1b : ShearPreservesBounds) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → TenVarPoly} (h : FrameReduction x z δ ξ lam mu m) (hJCastNonneg : Fin 10) (hj0 : hJCastNonneg.val < z)
    (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    FrameReduction x z δ (inverseShearPoint hJCastNonneg c ξ) (shearPolynomialFamily hJCastNonneg c lam) (composeInverseShear hJCastNonneg c mu) (shearPolynomialFamily hJCastNonneg c m) := by
  obtain ⟨hz, hh, hi1, hIndexCond2, hx, hj⟩ := h
  refine ⟨hz, fun i => ⟨homogeneous_one_bind _ (shear_variable_homogeneous hJCastNonneg c) _ (hh i).1,
    homogeneous_one_bind _ (fun k => (hh k).2) _ (inverse_shear_variable_homogeneous hJCastNonneg c i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [composeInverseShear]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (shearPolynomialFamily hJCastNonneg c lam) (mu k)) = shearMap hJCastNonneg c := by
      funext k
      show bind₁ (fun i' => bind₁ (shearMap hJCastNonneg c) (lam i')) (mu k) = _
      rw [← bind₁_bind₁, hi1 k, bind₁_X_right]
    rw [e, shear_bind_inverse_shear_variable h1b hJCastNonneg c b hb i]
  · intro i
    simp only [shearPolynomialFamily]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (composeInverseShear hJCastNonneg c mu) (shearMap hJCastNonneg c k)) = mu := by
      funext k
      show bind₁ (fun i' => bind₁ mu (shearInverse2 hJCastNonneg c i')) (shearMap hJCastNonneg c k) = mu k
      rw [← bind₁_bind₁, inverse_shear_bind_shear_variable h1b hJCastNonneg c b hb k, bind₁_X_right]
    rw [e, hIndexCond2 i]
  · intro i
    simp only [shearPolynomialFamily]
    rw [aeval_shear_at_inverse_point h1b hJCastNonneg c b hb, hx i]
  · intro j hzAux3
    obtain ⟨hL, hd, h0, hp⟩ := hj j hzAux3
    have hlt : hJCastNonneg < j := by rw [Fin.lt_def]; omega
    have E := h1b 10 hJCastNonneg c b hb (m j)
    refine ⟨⟨(E.2.2.2.2.2.2 j hlt).1 hL.1, ?_⟩, ?_, ?_, ?_⟩
    · simp only [shearPolynomialFamily]; rw [E.1]; exact hL.2
    · simp only [shearPolynomialFamily]; rw [E.1]; exact hd
    · simp only [shearPolynomialFamily]; rw [aeval_shear_at_inverse_point h1b hJCastNonneg c b hb, h0]
    · simp only [shearPolynomialFamily]; rw [(E.2.2.2.2.2.2 j hlt).2, aeval_shear_at_inverse_point h1b hJCastNonneg c b hb]; exact hp

lemma coeff_norm_X_eq_one (i : Fin 10) : mvPolynomialCoeffNorm (X i : TenVarPoly) = 1 := by
  have := CyclicIsogenyBounds.G.Bounds20.coeff_norm_monomial4 (σ := Fin 10) (Finsupp.single i 1) 1
  simpa [X] using this

lemma shear_modularWeight {F : Type} [Field F] (h1b : ShearPreservesBounds) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → TenVarPoly} (h : FrameReduction x z δ ξ lam mu m) (A mulSpec : ℕ) (hA : 1 ≤ A)
    (hn : BoundedCoefficients z A mulSpec lam mu m) (hJCastNonneg : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    BoundedCoefficients z (A * (b + 1)) (mulSpec * (b + 1) ^ δ) (shearPolynomialFamily hJCastNonneg c lam) (composeInverseShear hJCastNonneg c mu) (shearPolynomialFamily hJCastNonneg c m) := by
  obtain ⟨hz, hh, hi1, hIndexCond2, hx, hj⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun j hzAux3 => ?_⟩
  · simp only [shearPolynomialFamily]
    have E := (h1b 10 hJCastNonneg c b hb (lam i)).2.2.1
    refine E.trans ?_
    apply Nat.mul_le_mul (hn.1 i).1
    calc (b + 1) ^ (lam i).totalDegree ≤ (b + 1) ^ 1 :=
          Nat.pow_le_pow_right (by omega) (hh i).1.totalDegree_le
      _ = b + 1 := pow_one _
  · simp only [composeInverseShear]
    have E := (CyclicIsogenyBounds.G.polynomial_substitution_bounds (Fin 10) (Fin 10) (shearInverse2 hJCastNonneg c i) mu).1 A hA
      (fun k => (hn.1 k).2)
    refine E.trans ?_
    have hs : mvPolynomialCoeffNorm (shearInverse2 hJCastNonneg c i) ≤ b + 1 := by
      have E2 := (h1b 10 hJCastNonneg c b hb (X i)).2.2.2.1
      rw [bind₁_X_right, coeff_norm_X_eq_one, totalDegree_X, one_mul, pow_one] at E2
      exact E2
    have hPowLe : A ^ (shearInverse2 hJCastNonneg c i).totalDegree ≤ A := by
      calc A ^ (shearInverse2 hJCastNonneg c i).totalDegree ≤ A ^ 1 :=
            Nat.pow_le_pow_right hA (inverse_shear_variable_homogeneous hJCastNonneg c i).totalDegree_le
        _ = A := pow_one _
    calc mvPolynomialCoeffNorm (shearInverse2 hJCastNonneg c i) * A ^ (shearInverse2 hJCastNonneg c i).totalDegree ≤ (b + 1) * A :=
          Nat.mul_le_mul hs hPowLe
      _ = A * (b + 1) := mul_comm _ _
  · simp only [shearPolynomialFamily]
    have E := (h1b 10 hJCastNonneg c b hb (m j)).2.2.1
    refine E.trans ?_
    exact Nat.mul_le_mul (hn.2 j hzAux3) (Nat.pow_le_pow_right (by omega) (hj j hzAux3).2.1)

lemma modularWeight_mono {z A mulSpec A' scaleBound4 : ℕ} {lam mu m : Fin 10 → TenVarPoly} (h : BoundedCoefficients z A mulSpec lam mu m)
    (hA : A ≤ A') (hB : mulSpec ≤ scaleBound4) : BoundedCoefficients z A' scaleBound4 lam mu m :=
  ⟨fun i => ⟨(h.1 i).1.trans hA, (h.1 i).2.trans hA⟩, fun j hj => (h.2 j hj).trans hB⟩

end CyclicIsogenyBounds.X.FrameReductionBounds

namespace CyclicIsogenyBounds.X

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

theorem finiteness_branch_of_shear_bounds (h1b : ShearPreservesBounds) : PureShimura2 := by
  intro F _ _ x z δ ξ lam mu m hδ hS hlm hm hFirstCond hSum c1 c2 hj1 hj2 hc1 hcBound
  have hpre := FrameReductionBounds.frame_reduction_of_bounded_frame hS
  have hReduction : FrameReductionBounds.BoundedCoefficients z (2 ^ δ) (2 ^ δ) lam mu m := ⟨hlm, hm⟩
  have hA : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have hFirstBound := FrameReductionBounds.frame_reduction_shear h1b hpre hFirstCond hj1 c1 _ hc1
  have hn1 := FrameReductionBounds.shear_modularWeight h1b hpre _ _ hA hReduction hFirstCond c1 _ hc1
  have hA1 : 1 ≤ 2 ^ δ * (δ ^ 14 + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hSecondBound := FrameReductionBounds.frame_reduction_shear h1b hFirstBound hSum hj2 c2 _ hcBound
  have hn2 := FrameReductionBounds.shear_modularWeight h1b hFirstBound _ _ hA1 hn1 hSum c2 _ hcBound
  have hBoundA := FrameReductionBounds.powered_shear_growth_le_two_pow_sq δ hδ
  have hBoundB := FrameReductionBounds.shear_growth_le_two_pow_sq δ hδ
  have hb1 : 1 ≤ (δ ^ 62 + 2) ^ δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ δ ^ 62 + 2 := by omega
  refine ⟨FrameReductionBounds.bounded_frame_of_reduction_and_norms hFirstBound (FrameReductionBounds.modularWeight_mono hn1 ?_ ?_),
    FrameReductionBounds.bounded_frame_of_reduction_and_norms hSecondBound (FrameReductionBounds.modularWeight_mono hn2 ?_ ?_)⟩
  · refine le_trans ?_ hBoundB
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) = 2 ^ δ * (δ ^ 14 + 2) * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) := Nat.mul_le_mul_left _ hb2
  · refine le_trans ?_ hBoundA
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) ^ δ = 2 ^ δ * (δ ^ 14 + 2) ^ δ * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ := Nat.mul_le_mul_left _ hb1
  · refine le_trans (le_of_eq ?_) hBoundB; ring
  · refine le_trans (le_of_eq ?_) hBoundA; ring

end CyclicIsogenyBounds.X
