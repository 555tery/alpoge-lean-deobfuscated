/- Reading edition
Studies the trace form tr(XYXZ) on real matrices, proving expansion, positivity against
Hodge structures, and invariance under integral symplectic conjugation, used to derive a
lifting statement for congruence subgroups.
-/

import P.SpecialSubvarieties.R.ReflectionLiftsToSpinConjugation

set_option autoImplicit false
noncomputable section
namespace Siegel4.Determinant3
open Matrix Complex Siegel2
open Siegel4.Uniformity2 (bilinearForm cone2 intMatrixAction IsStabilizing)
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
namespace N

def traceQuadForm (X Y Z : MatrixFamily g ℝ) : ℝ := (X * Y * X * Z).trace
theorem biquadraticEval_add_add (X Y Z : MatrixFamily g ℝ) : traceQuadForm X (Y + Z) (Y + Z) = traceQuadForm X Y Y + 2 * traceQuadForm X Z Y + traceQuadForm X Z Z := by
  have : (X * Y * X * Z).trace = (X * Z * X * Y).trace := by
    rw [mul_assoc (X * Y), trace_mul_comm, ← mul_assoc]
  simp only [traceQuadForm, mul_add, add_mul, trace_add, this]
  ring
theorem isInfinitesimallySymplectic_add_smul {Y Z : MatrixFamily g ℝ} (a : IsInfinitesimallySymplectic Y) (b : IsInfinitesimallySymplectic Z) (t : ℝ) : IsInfinitesimallySymplectic (Y + t • Z) := by
  unfold IsInfinitesimallySymplectic at *
  rw [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add, a, b,
    smul_zero, add_zero]
section
variable (l1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {Y Z : MatrixFamily g ℝ} (a : IsInfinitesimallySymplectic Y)
include l1 h a
theorem conj_transpose_eq_complexStructure_mul : (extendModuli τ)⁻¹ * Yᵀ * extendModuli τ = hcLe2 τ * Y * hcLe2 τ := by
  have s := ((l1 g).1 τ h).1
  rw [show (extendModuli τ)⁻¹ = -(hcLe2 τ * J _ ℝ) from inv_eq_right_inv (by
    rw [extendModuli, neg_mul_neg, mul_assoc, ← mul_assoc (hcLe2 τ), s, neg_one_mul, mul_neg, J_squared, neg_neg]), extendModuli]
  unfold IsInfinitesimallySymplectic at a
  linear_combination (norm := noncomm_ring) hcLe2 τ * J (Fin g) ℝ * a * hcLe2 τ - hcLe2 τ * J_squared (Fin g) ℝ * Y * hcLe2 τ
theorem trace_hodge_conj_eq_biquadraticEval : (Yᵀ * extendModuli τ * Y * (extendModuli τ)⁻¹).trace = traceQuadForm (hcLe2 τ) Y Y := by
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, conj_transpose_eq_complexStructure_mul l1 h a, traceQuadForm]
theorem biquadraticEval_pos (n : Y ≠ 0) : 0 < traceQuadForm (hcLe2 τ) Y Y := by
  have p := ((l1 g).1 τ h).2.2.1
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := Y.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_hodge_conj_eq_biquadraticEval l1 h a] at this
theorem biquadraticEval_nonneg : 0 ≤ traceQuadForm (hcLe2 τ) Y Y := by
  obtain rfl | n := eq_or_ne Y 0
  exacts [by simp [traceQuadForm], (biquadraticEval_pos l1 h a n).le]
theorem abs_trace_le_quadratic_sum (b : IsInfinitesimallySymplectic Z) : 2 * |(Z * Y).trace| ≤ traceQuadForm (hcLe2 τ) Y Y + traceQuadForm (hcLe2 τ) Z Z := by
  obtain ⟨s, c, -⟩ := (l1 g).1 τ h
  have k : IsInfinitesimallySymplectic (hcLe2 τ * Z * hcLe2 τ) := by
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (hcLe2 τ)ᵀ * Zᵀ * c - (hcLe2 τ)ᵀ * b * hcLe2 τ + c * Z * hcLe2 τ
  have e : hcLe2 τ * (hcLe2 τ * Z * hcLe2 τ) * hcLe2 τ = Z := by
    linear_combination (norm := noncomm_ring) s * Z * hcLe2 τ * hcLe2 τ - Z * s
  have p := fun t => biquadraticEval_nonneg l1 h (isInfinitesimallySymplectic_add_smul a k t)
  simp only [biquadraticEval_add_add] at p
  simp only [traceQuadForm, mul_smul_comm, smul_mul_assoc, e, trace_smul, smul_eq_mul, trace_mul_comm Z (_ * _)] at p ⊢
  rcases abs_cases (Z * Y).trace with x | x <;> linarith [p 1, p (-1)]
end

def intToRealMatrix : MatrixFamily g ℤ →+* MatrixFamily g ℝ := (Int.castRingHom ℝ).mapMatrix
theorem toR_castMatrix (A : MatrixFamily g ℤ) : toR (intToRat A) = intToRealMatrix A := by ext; simp [toR, intToRat, intToRealMatrix]
theorem castMatrix_inv_mul (δ : SubFamily g) : intToRealMatrix δ⁻¹.1 * intToRealMatrix δ.1 = 1 := by
  rw [← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact map_one _
def ad (δ : SubFamily g) : MatrixFamily g ℝ →ₐ[ℝ] MatrixFamily g ℝ :=
  .ofLinearMap (.mulRight ℝ (intToRealMatrix δ⁻¹.1) ∘ₗ .mulLeft ℝ (intToRealMatrix δ.1))
    ((congrArg (· * _) (mul_one _)).trans (mul_eq_one_comm.1 (castMatrix_inv_mul δ))) fun A B => (Determinant3.D.conj_mul_conj (castMatrix_inv_mul δ) A B).symm
theorem adjoint_eq_conj (δ : SubFamily g) (Y : MatrixFamily g ℝ) : ad δ Y = intToRealMatrix δ.1 * Y * intToRealMatrix δ⁻¹.1 := rfl
theorem trace_ad (δ : SubFamily g) (Y : MatrixFamily g ℝ) : (ad δ Y).trace = Y.trace := by
  rw [adjoint_eq_conj, trace_mul_comm, ← mul_assoc, castMatrix_inv_mul, one_mul]
theorem biquadraticEval_ad (δ : SubFamily g) (X Y Z : MatrixFamily g ℝ) : traceQuadForm (ad δ X) (ad δ Y) (ad δ Z) = traceQuadForm X Y Z := by
  simp only [traceQuadForm, ← map_mul, trace_ad]
theorem isInfinitesimallySymplectic_ad (δ : SubFamily g) {Y : MatrixFamily g ℝ} (a : IsInfinitesimallySymplectic Y) : IsInfinitesimallySymplectic (ad δ Y) := by
  have s := congrArg intToRealMatrix (SymplecticGroup.mem_iff'.1 δ.2)
  rw [map_mul, map_mul, show intToRealMatrix (J (Fin g) ℤ) = J (Fin g) ℝ from map_J _ _, show intToRealMatrix δ.1ᵀ = (intToRealMatrix δ.1)ᵀ from rfl] at s
  have i := mul_eq_one_comm.1 (castMatrix_inv_mul δ)
  have j := congrArg transpose i
  unfold IsInfinitesimallySymplectic at *
  rw [transpose_mul, transpose_one] at j
  rw [adjoint_eq_conj, transpose_mul, transpose_mul]
  generalize intToRealMatrix δ⁻¹.1 = b at *
  generalize intToRealMatrix δ.1 = r at *
  linear_combination (norm := noncomm_ring) bᵀ * a * b + bᵀ * Yᵀ * s * b + bᵀ * s * Y * b
    - bᵀ * Yᵀ * rᵀ * J (Fin g) ℝ * i - j * J (Fin g) ℝ * r * Y * b
theorem complexStructure_action (gramBounds : GramDeterminantBounds) (δ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : hcLe2 (act2 δ.1 τ) = ad δ (hcLe2 τ) := by
  rw [(gramBounds g).1, (((gramBounds g).2.2.2 _ ((gramBounds g).2.1 δ).1).2 τ h).2.1, toR_castMatrix, inv_eq_left_inv (castMatrix_inv_mul δ), adjoint_eq_conj]
variable (K : GaussianFiltrationData Q g)
theorem exists_integral_multiple_coordinate : ∃ (D : ℕ) (C : Fin m → MatrixFamily g ℤ), 0 < D ∧ ∀ i, intToRealMatrix (C i) = (D : ℝ) • K.coordinateMap ℝ (Pi.single i 1) := by
  let q := fun p : Fin m × SymplecticIndex g × SymplecticIndex g => K.c p.1 p.2.1 p.2.2
  choose k hk using fun p => Finset.dvd_prod_of_mem (fun p => (q p).den) (Finset.mem_univ p)
  refine ⟨_, fun i => .of fun a b => k (i, a, b) * (q (i, a, b)).num,
    Finset.prod_pos fun p (_ : p ∈ Finset.univ) => (q p).den_pos, fun i => Matrix.ext fun a b => ?_⟩
  rw [hk (i, a, b), GaussianFiltrationData.coordinateMap, Fintype.linearCombination_apply_single, one_smul]
  change ((_ * _ : ℤ) : ℝ) = _ * (q (i, a, b) : ℝ)
  rw [Int.cast_mul, ← Rat.cast_intCast (q _).num, ← Rat.mul_den_eq_num]
  push_cast; ring
theorem lift_of_adjoint_eq (δ : SubFamily g) (h : SquareMatrix2 m ℤ) (e : ∀ v, ad δ (K.coordinateMap ℝ v) = K.coordinateMap ℝ (castMatrix ℝ h *ᵥ v)) : K.Lift (intToRat δ.1) h 1 := fun v => by
  have c : ∀ v, toR (K.coordinateMap ℚ v) = K.coordinateMap ℝ fun i => v i := fun v => Matrix.ext fun _ _ => by
    simp [toR, GaussianFiltrationData.coordinateMap, Fintype.linearCombination_apply, Matrix.sum_apply]
  have t : ∀ A B : MatrixFamily g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) ?_
  change toR _ = toR _
  rw [one_smul, t, t, c, c, toR_castMatrix, show (fun i => ((castMatrix ℚ h *ᵥ v) i : ℝ)) = castMatrix ℝ h *ᵥ fun i => v i from
    funext fun i => by simp [castMatrix, mulVec, dotProduct], ← e, adjoint_eq_conj, mul_assoc, castMatrix_inv_mul, mul_one]
end N
open N

theorem liftingProperty_of_algebraicity (l1 : coefficientNorm2) (gramBounds : GramDeterminantBounds) (alg : ThetaAlgebraicityFromTorsion) (auxBound9 : AlgebraicityConditions) : CongruenceLiftingProperty := by
  intro m g Q K N hN2 z hz
  obtain ⟨-, q0, al, -⟩ := alg m g Q K
  obtain ⟨p1, p2, -⟩ := auxBound9 m g Q K
  have sp := fun v => ((al ℝ).2.1 v).1
  have tr := fun v w => (((al ℝ).2.1 v).2 w).2.1
  have hSandwichInRange : ∀ z ∈ K.periodDomain, ∀ v, ∃ w, hcLe2 (K.toSiegel3 z) * K.coordinateMap ℝ v * hcLe2 (K.toSiegel3 z) = K.coordinateMap ℝ w := fun z h v =>
    let ⟨_, _, _, _, e⟩ := (p1 z h.1).2.2.2
    ⟨_, by rw [(p2 z h).2.1, e, ← map_neg]⟩
  clear al p1 alg auxBound9
  obtain ⟨D, C, hD, hC⟩ := exists_integral_multiple_coordinate K
  obtain ⟨N₂, hN⟩ := exists_nat_gt (∑ i, traceQuadForm (hcLe2 (K.toSiegel3 z)) (K.coordinateMap ℝ (Pi.single i 1)) (K.coordinateMap ℝ (Pi.single i 1)))
  have hKPos := K.pos
  refine ⟨2 * g * D ^ 2 * Q.det.natAbs ^ 2 * (N * (N₂ + 1)), by positivity, fun δ c ⟨z', hz', hZRel⟩ => ?_⟩
  choose X hX using c
  have hDeltaExpansion : intToRealMatrix δ.1 = 1 + (2 * g * D ^ 2 * Q.det ^ 2 * (N * (N₂ + 1)) : ℝ) • intToRealMatrix (.of X) := by
    rw [← sub_eq_iff_eq_add', ← map_one intToRealMatrix, ← map_sub]
    ext i j
    refine (congrArg (Int.cast : ℤ → ℝ) (hX i j)).trans ?_
    simp [intToRealMatrix]
  obtain ⟨V, hV⟩ : ∃ V : SquareMatrix2 m ℤ, ∀ i j, (Q * V) i j = -Q.det ^ 2 * (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace :=
    ⟨-Q.det • (Q.adjugate * .of fun i j => (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace), fun i j => by
      rw [Matrix.mul_smul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
      simp only [Matrix.smul_apply, of_apply, smul_eq_mul]; ring⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + (N * (N₂ + 1) : ℤ) • V := ⟨_, rfl⟩
  let y := (ad δ).toLinearMap ∘ₗ K.coordinateMap ℝ - K.coordinateMap ℝ ∘ₗ (castMatrix ℝ M).mulVecLin
  have hy : ∀ v, ad δ (K.coordinateMap ℝ v) = y v + K.coordinateMap ℝ (castMatrix ℝ M *ᵥ v) := fun v => (sub_add_cancel _ _).symm
  clear_value y
  have hYProp : ∀ v, IsInfinitesimallySymplectic (y v) := fun v => by simpa [hy] using isInfinitesimallySymplectic_add_smul (isInfinitesimallySymplectic_ad δ (sp v)) (sp (castMatrix ℝ M *ᵥ v)) (-1)
  have h0 : ∀ i j, (K.coordinateMap ℝ (Pi.single i 1) * y (Pi.single j 1)).trace = 0 := fun i j => by
    have a := congrArg (Int.castRingHom ℝ) (hV i j)
    rw [map_mul, AddMonoidHom.map_trace] at a
    change _ = _ * (intToRealMatrix _).trace at a
    have b : ∀ Y, ad δ Y = Y + (intToRealMatrix δ.1 * Y - Y * intToRealMatrix δ.1) * intToRealMatrix δ⁻¹.1 := fun Y => by
      rw [sub_mul, mul_assoc Y, mul_eq_one_comm.1 (castMatrix_inv_mul δ), mul_one, add_sub_cancel, adjoint_eq_conj]
    rw [eq_sub_of_add_eq (hy _).symm, b, hDeltaExpansion, add_mul 1, mul_add (K.coordinateMap ℝ _) 1, one_mul, mul_one, add_sub_add_left_eq_sub,
      mul_sub, mul_add (K.coordinateMap ℝ _), trace_sub, trace_add, tr, tr, mulVec_mulVec, ← Determinant3.D.intCastMatrix_mul2, hM, mul_add Q, mul_one, Matrix.mul_smul Q]
    simp only [map_mul, map_sub, hC, mul_smul_comm, smul_mul_assoc, ← smul_sub, trace_smul, smul_eq_mul, eq_intCast,
      castMatrix, mulVec_single_one, single_one_dotProduct, col_apply, map_apply, Matrix.add_apply, Matrix.smul_apply] at a ⊢
    push_cast at a ⊢
    linear_combination 2 * g * (N * (N₂ + 1)) * a
  have h1 : ∀ w v, (K.coordinateMap ℝ w * y v).trace = 0 := fun w v => by
    rw [pi_eq_sum_univ' v, map_sum, pi_eq_sum_univ' w, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, h0,
      smul_zero, Finset.sum_const_zero]
  have h2 : ∀ v w, (y v * y w).trace = -2 * g * v ⬝ᵥ castMatrix ℝ (Q - Mᵀ * Q * M) *ᵥ w := fun v w => by
    have := trace_ad δ (K.coordinateMap ℝ v * K.coordinateMap ℝ w)
    rw [map_mul, hy, hy, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm _ (K.coordinateMap ℝ _), h1,
      h1, tr, tr, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    rw [show castMatrix ℝ (Q - Mᵀ * Q * M) = castMatrix ℝ Q - castMatrix ℝ (Mᵀ * Q * M) by ext; simp [castMatrix], Determinant3.D.intCastMatrix_mul2, Determinant3.D.intCastMatrix_mul2, sub_mulVec,
      dotProduct_sub, show castMatrix ℝ Mᵀ = (castMatrix ℝ M)ᵀ from rfl]
    linarith
  have s := (p2 z hz).1
  have s' := (p2 z' hz').1
  have e' : hcLe2 (K.toSiegel3 z') = ad δ (hcLe2 (K.toSiegel3 z)) := hZRel ▸ complexStructure_action gramBounds δ s
  have h3 : ∀ w v, traceQuadForm (hcLe2 (K.toSiegel3 z')) (K.coordinateMap ℝ w) (y v) = 0 := fun w v =>
    (hSandwichInRange z' hz' w).elim fun u e => by rw [traceQuadForm, e, h1]
  have h4 : ∀ i, traceQuadForm (hcLe2 (K.toSiegel3 z')) (y (Pi.single i 1)) (y (Pi.single i 1)) < N₂ := fun i => by
    refine lt_of_le_of_lt ?_ ((Finset.single_le_sum (fun i _ => biquadraticEval_nonneg l1 s (sp _)) (Finset.mem_univ i)).trans_lt hN)
    rw [← biquadraticEval_ad δ (hcLe2 (K.toSiegel3 z)), ← e', hy, biquadraticEval_add_add, h3]
    linarith [biquadraticEval_nonneg l1 s' (sp (castMatrix ℝ M *ᵥ Pi.single i 1))]
  have h5 : Q - Mᵀ * Q * M = 0 := Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (m := N₂ + 1) ⟨N * (-(Vᵀ * Q * M + Q * V)) i j, ?_⟩ ?_
    · rw [show Q - Mᵀ * Q * M = (N * (N₂ + 1) : ℤ) • -(Vᵀ * Q * M + Q * V) by
        nth_rewrite 1 [hM]
        rw [transpose_add, transpose_one, transpose_smul, add_mul, add_mul, one_mul]
        nth_rewrite 1 [hM]
        simp only [mul_add, mul_one, mul_smul_comm, smul_mul_assoc]
        module, Matrix.smul_apply, smul_eq_mul]
      ring
    · have := abs_trace_le_quadratic_sum l1 s' (hYProp (Pi.single j 1)) (hYProp (Pi.single i 1))
      rw [h2, mulVec_single_one, single_one_dotProduct, col_apply, castMatrix, map_apply, abs_mul, abs_mul, abs_neg, abs_two,
        Nat.abs_cast] at this
      have g1 : (1 : ℝ) ≤ g := by exact_mod_cast hKPos
      have : |(((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)| < N₂ + 1 := by
        nlinarith [h4 i, h4 j, abs_nonneg (((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)]
      exact_mod_cast this
  have hMatrixCriterion := lift_of_adjoint_eq K δ M fun v => by
    obtain ⟨u, e⟩ := hSandwichInRange z hz v
    have a := congrArg (fun Y => (ad δ Y * y v).trace) e
    simp only [map_mul, ← e', hy, mul_add, add_mul, trace_add, h1, h2, h5] at a
    rw [hy, by_contra fun n : y v ≠ 0 => (biquadraticEval_pos l1 s' (hYProp v) n).ne' (by
      have b := h3 (castMatrix ℝ M *ᵥ v) v
      rw [traceQuadForm] at b ⊢
      rw [b] at a
      simpa [castMatrix] using a), zero_add]
  rw [sub_eq_zero] at h5
  have d := congrArg det h5
  rw [det_mul, det_mul, det_transpose, mul_right_comm, eq_comm, mul_eq_right₀ q0] at d
  obtain ⟨h, rfl⟩ := (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ d)
  have t : ∀ δ : SubFamily g, intToRat δ⁻¹.1 * intToRat δ.1 = 1 := fun δ => by
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨h, ⟨h5.symm, Set.Subset.antisymm ?_ fun w hw => ⟨intMatrixAction h⁻¹ w, ((p2 w hw).2.2.2.2 δ⁻¹ h⁻¹
    (Determinant3.D.lift_inv hMatrixCriterion (one_mul 1) (mul_eq_one_comm.1 (t δ)) (t δ) h.mul_inv)).1, ?_⟩⟩, fun i j => ?_, hMatrixCriterion⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ((p2 w hw).2.2.2.2 δ h hMatrixCriterion).1
  · change castMatrix ℂ _ *ᵥ castMatrix ℂ _ *ᵥ w = w
    rw [mulVec_mulVec, ← Determinant3.D.intCastMatrix_mul2, h.mul_inv, Determinant3.D.intCastMatrix_one, one_mulVec]
  · rw [hM, add_sub_cancel_left]
    exact (dvd_mul_right _ _).mul_right _

end Siegel4.Determinant3
