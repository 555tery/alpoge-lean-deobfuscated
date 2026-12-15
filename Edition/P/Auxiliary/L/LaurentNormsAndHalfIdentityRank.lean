/- Reading edition
Bounds Laurent polynomial norms and combines controlled kernel approximations to derive a
contradiction for sufficiently accurate low-rank approximations to half the identity
modulo integers.
-/

module

public import P.Auxiliary.C.ControlledApproximationOfKernelChains

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section

lemma norm_sum_le_pow_two {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → LaurentPoly} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, norm2 D (f i) ≤ 2 ^ b) : norm2 D (∑ i, f i) ≤ 2 ^ (a + b) := by
  refine (norm_sum_le2 _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans ?_)
  have : (card ι : ℝ) ≤ 2 ^ a := by exact_mod_cast ha
  rw [card_univ, nsmul_eq_mul, pow_add]
  gcongr

lemma norm_prod_le_pow_two {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → LaurentPoly} (hb : ∀ i, norm2 D (f i) ≤ 2 ^ b) :
    norm2 D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  refine (norm_prod_le _ _).trans ((prod_le_prod₀ (fun i _ => normOf_nonneg _ _) fun i _ => hb i).trans_eq ?_)
  rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma norm_mul_le_pow_add {D a b : ℕ} {u v : LaurentPoly} (hu : norm2 D u ≤ 2 ^ a) (hWitness : norm2 D v ≤ 2 ^ b) :
    norm2 D (u * v) ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact norm_mul_le2.trans (mul_le_mul hu hWitness (normOf_nonneg _ _) (by positivity))

lemma norm_mul_sign_le_pow_two {D a : ℕ} {u v : LaurentPoly} (hu : norm2 D u ≤ 2 ^ a) (hWitness : IsSign v) : norm2 D (u * v) ≤ 2 ^ a :=
  norm_mul_le_pow_add (b := 0) hu (by simpa using hWitness.norm_from_zero_le)

lemma norm_pow_two_mono {D a b : ℕ} {u : LaurentPoly} (hu : norm2 D u ≤ 2 ^ a) (h : a ≤ b) : norm2 D u ≤ 2 ^ b :=
  hu.trans (pow_le_pow_right₀ one_le_two h)

lemma norm_sign_le_pow_two {D a : ℕ} {u : LaurentPoly} (hu : IsSign u) : norm2 D u ≤ 2 ^ a :=
  hu.norm_from_zero_le.trans (one_le_pow₀ one_le_two)

def zeroVarMonomial (h : ℕ) : LaurentPoly := monomialOf (Finsupp.single 0 (h : ℤ))

lemma vars_in_range_zero_monomial (h : ℕ) : VarsInRange 0 1 (zeroVarMonomial h) := supportedIn_monomial fun j hj => by
  have := Finsupp.support_single_subset hj
  simp only [mem_singleton] at this
  omega

lemma norm_zero_monomial_le {D : ℕ} (hD : 0 < D) (h : ℕ) : norm2 D (zeroVarMonomial h) ≤ 2 ^ (h / D + 1) := by
  have e : exponentWeight (Finsupp.single 0 (h : ℤ)) = h := by
    rw [exponentWeight, Finsupp.sum_single_index rfl, Int.natAbs_natCast]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [zeroVarMonomial, norm_monomial, e, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hD').2 ?_)
  exact_mod_cast (mul_comm D _ ▸ Nat.lt_mul_div_succ h hD).le

section line
variable {Γ CellAssignment O T Row Col : Type} [Fintype Γ] [Fintype CellAssignment] {B : ℕ} (e : Fin B → (CellAssignment ≃ O × T))
  {Ll : Γ → Row → CellAssignment → LaurentPoly} {Lr : Γ → Col → CellAssignment → LaurentPoly} {squareSlot : Fin B →
      Γ × O × O → T → T → LaurentPoly}

lemma mul_line_family (w : LaurentPoly) (xl : Row) (rightPoint : Col) :
    w * joinedRays e Ll Lr squareSlot xl rightPoint = joinedRays e (fun γ x s => w * Ll γ x s) Lr squareSlot xl rightPoint := by
  simp only [joinedRays, mul_sum, mul_assoc]

lemma vars_in_range_line_family {i : ℕ} (e1 : ∀ γ x s, VarsInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VarsInRange 0 i (Lr γ x s))
    (hExpEqPow2 : ∀ j z a b, VarsInRange 0 i (squareSlot j z a b)) (xl : Row) (rightPoint : Col) :
        VarsInRange 0 i (joinedRays e Ll Lr squareSlot xl rightPoint) :=
  VarsInRange.sum2 fun _ _ => VarsInRange.sum2 fun _ _ => ((e1 _ _ _).mul (e2 _ _ _)).mul (VarsInRange.abelianProd fun _ _ =>
      hExpEqPow2 _ _ _ _)

lemma norm_line_family_le {D m g : ℕ} (n1 : ∀ γ x s, norm2 D (Ll γ x s) ≤ 2 ^ m) (degreeBound4 : ∀ γ x s, norm2 D (Lr γ x s) ≤ 2 ^ m)
    (sampleDegrees : ∀ j z a b, norm2 D (squareSlot j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS :
        card CellAssignment ≤ 2 ^ g) (xl : Row) (rightPoint : Col) :
    norm2 D (joinedRays e Ll Lr squareSlot xl rightPoint) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have hs : card (Fin (B + 1) → CellAssignment) ≤ 2 ^ (g * (B + 1)) := by
    rw [pow_mul]
    simpa using Nat.pow_le_pow_left hS (B + 1)
  refine norm_pow_two_mono (norm_sum_le_pow_two hΓ fun γ => norm_sum_le_pow_two hs fun sg =>
    norm_mul_le_pow_add (norm_mul_le_pow_add (n1 ..) (degreeBound4 ..)) (norm_prod_le_pow_two fun c => sampleDegrees ..)) (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring
end line

section rw
variable {Frame2 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma kernel_approx_reindex {Φ Φ' : Z → T → T → LaurentPoly} (H : kernelApprox Frame2 h i k c Φ Φ') (r : Z' → Z) :
    kernelApprox Frame2 h i k c (fun z => Φ (r z)) fun z => Φ' (r z) :=
  ((kernelApprox.weighted_sum2 (m := 0) (A := Unit) (T' := Unit) H (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => IsSign.one2.f670928) fun _ _ _ => by simp).reindex_endpoints (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma kernel_approx_diagonal {f f' : Z → LaurentPoly} (H : kernelApprox Frame2 h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    kernelApprox Frame2 h i k c (fun z (a b : T) => f z * indicator2 (a = b)) fun z a b => f' z * indicator2 (a = b) :=
  ((kernelApprox.weighted_sum2 (m := 0) (A := Unit) (T' := T) H (fun _ a b _ => indicator2 (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (IsSign.indicator2 _).f670928) fun _ _ _ => by simpa using norm_indicator_le_one _).reindex_endpoints
    (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma matrix_rank_add_le2 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rho_mono (Frame2 : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : Frame2.ρ h i ≤ Frame2.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

lemma combine_half_identity_approximations {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, IsNearInteger (2 * k₀ / 2 ^ s) (indicator2 (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : IsCompatible2 s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, IsNearInteger (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : IsCompatible2 s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, IsNearInteger (2 * r / 2 ^ s) (indicator2 (x = y) / 2) (A x y) := by
  obtain ⟨D₁, r₁, a₁, c₁⟩ := h₁
  obtain ⟨D₂, r₂, a₂, c₂⟩ := h₃
  have hr' : (k₀ : ℚ) + k₁ + 1 + k₂ ≤ r := by exact_mod_cast hr
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast matrix_rank_add_le2 D₁ D₂
    linarith
  · have h2 : (r : ℚ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (k₁ : ℚ) + k₂ ≤ 2 ^ r := by linarith [(Nat.cast_nonneg k₀ : (0 : ℚ) ≤ k₀)]
    calc |D₁ x y + D₂ x y| ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) :=
          (abs_add_le _ _).trans (add_le_add (a₁ x y) (a₂ x y))
      _ = (k₁ + k₂) * 2 ^ (h + 1) := by ring
      _ ≤ 2 ^ r * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by ring
  · have c := ((((h₀ x y).trans (c₁ x y)).trans ((h₂ x y).add_right2 _)).trans
      ((c₂ x y).add_right2 _)).add_right2 (-A₄ x y)
    have e : (2 * k₀ / 2 ^ s + 2 * k₁ / 2 ^ s + 1 / 2 ^ s + 2 * k₂ / 2 ^ s : ℚ) ≤ 2 * r / 2 ^ s := by
      rw [← add_div, ← add_div, ← add_div]
      gcongr
      linarith
    convert c.mono e using 1
    · ring
    · rw [Matrix.add_apply]; ring

lemma no_low_rank_half_identity_approx {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, IsNearInteger (2 * r / 2 ^ s) (indicator2 (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (auxiliary_structure_of_components : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have acc' : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
  have h1 := card_le_rank_mul_of_close_half_id A ha fun x y => (hc x y).mono (by
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℚ) ≤ r * 2 ^ n := by positivity
    linarith)
  rw [hX, Nat.log_pow one_lt_two] at h1
  rw [hX, le_div_iff₀ (by positivity)] at hA
  have h2 : A.rank * 2 ^ Δ ≤ R * 2 ^ n := by exact_mod_cast hA
  have h3 : 2 ^ n * 2 ^ Δ ≤ 2 ^ n * (R * (h + r + n + 9)) :=
    calc 2 ^ n * 2 ^ Δ ≤ A.rank * (h + 1 + r + n + 8) * 2 ^ Δ := Nat.mul_le_mul_right _ h1
      _ = A.rank * 2 ^ Δ * (h + r + n + 9) := by ring
      _ ≤ R * 2 ^ n * (h + r + n + 9) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
  exact auxiliary_structure_of_components.not_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))

end
end AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
