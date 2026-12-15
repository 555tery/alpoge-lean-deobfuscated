/- Reading edition
Combines chart regularity, closed point specialization and determinant evaluation of
logarithmic differential wedges to obtain the stated reduction for top forms.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module MvPolynomial SmoothProjModel

private theorem regularAt_of_specializes {X : Scheme.{0}} [IsIntegral X] {x x' : X}
    (h : x ⤳ x') {y : X.functionField} (hy : IsRegularAt2 x' y) : IsRegularAt2 x y := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(X.presheaf.stalkSpecializes h).hom c, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf _ h c

private theorem regularAt_iff_mem_stalk_range {X : Scheme.{0}} [IsIntegral X] (x : X)
    (y : X.functionField) :
    IsRegularAt2 x y ↔ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  (RingHom.mem_range).symm

private theorem IsRegularAt2.mul' {X : Scheme.{0}} [IsIntegral X] {x : X}
    {y z : X.functionField} (hy : IsRegularAt2 x y) (hz : IsRegularAt2 x z) :
    IsRegularAt2 x (y * z) := by
  rw [regularAt_iff_mem_stalk_range] at *
  exact mul_mem hy hz

variable {k : Type} [Field k] {V : SmoothProjModel k}

private theorem regularAt_base_scalar {b : Fin (V.M + 1)} {x : V.X} (hx : x ∈ (V.chart2 b).1) (c : k) :
    IsRegularAt2 x (algebraMap k V.K c) :=
  (V.regularIff b _).2 (Subalgebra.algebraMap_mem _ c) x hx

variable [NumberField k]

private theorem cone_coord_div_eq (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) :
    V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j =
      V.coord ⟨i / 2, by have := i.isLt; omega⟩ / V.coord ⟨j / 2, by have := j.isLt; omega⟩ *
        algebraMap k V.K ((θ : k) ^ (i.val % 2) / (θ : k) ^ (j.val % 2)) := by
  have h0 := V.coordNeZero 0
  simp only [thetaInterleavedCoords, interleaveWithTheta, map_div₀, map_pow]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ h0, div_mul_div_comm]

private theorem regularAt_theta_coord_ratio (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.chart2 ⟨j / 2, by have := j.isLt; omega⟩).1) :
    IsRegularAt2 x (V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j) := by
  rw [cone_coord_div_eq]
  exact ((V.mem_chart_iff2 _ x).1 hx _).mul' (regularAt_base_scalar hx _)

private theorem regularAt_theta_chart (θ : 𝓞 k) (j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.chart2 ⟨j / 2, by have := j.isLt; omega⟩).1)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) :
    IsRegularAt2 x (aeval (fun i => V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j) g) := by
  rw [regularAt_iff_mem_stalk_range]
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_intCast]; exact intCast_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp ((regularAt_iff_mem_stalk_range _ _).1 (regularAt_theta_coord_ratio θ i j hx))

private theorem eval_log_wedge_eq_logJacobian {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    {shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)} {E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K}
    (hE : IsDetPairing shiftDerivation E) (u : Fin n → K) :
    E (exteriorPower.ιMulti K n fun i => (u i)⁻¹ • KaehlerDifferential.D k K (u i)) =
      (Matrix.of fun i j => shiftDerivation j (u i) / u i).det := by
  rw [AlternatingMap.map_smul_univ, map_smul, hE, smul_eq_mul, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem top_form_log_reduction : TopFormLogReduction := by
  intro hCS exists_closed_specialization hLAuxiliary2 k _ _ V D hD d E hE a ω hω j q
  obtain ⟨x, hx, hreg⟩ := hCS k V D d j q
  have hj : j.val / 2 < V.M + 1 := by have : j.val < 2 * V.M + 1 + 1 := j.isLt; omega
  obtain ⟨x', hx', hxx', hClosed4⟩ := exists_closed_specialization k V x (V.chart2 ⟨j / 2, hj⟩).1 hx
  obtain ⟨T, c, u, hc, hu, hsum⟩ := hLAuxiliary2 k V D hD a ω hω x' ⟨j / 2, hj⟩ hClosed4 hx'
  have hθ : algebraMap k V.K (d.θ : k) ≠ 0 := (map_ne_zero _).2 (by exact_mod_cast d.hThetaNe3)
  refine ⟨T, fun τ => algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ, fun τ _ => u τ,
    fun τ => ?_, fun τ _ i => ?_, ?_⟩
  · rw [hreg]
    exact (regularAt_base_scalar hx _).mul' (regularAt_of_specializes hxx' (hc τ))
  · obtain ⟨hNonzero, hUnitPow, hoff⟩ := hu τ i
    have hf := regularAt_theta_chart d.θ j hx'
    refine ⟨hNonzero, fun j' => ⟨1, (hreg _).2 ?_, (hreg _).2 ?_⟩⟩ <;> rw [pow_one]
    · exact regularAt_of_specializes hxx' ((hf (d.g j')).mul' hUnitPow)
    · exact regularAt_of_specializes hxx' (hoff _ (hf (d.g j')) fun z hz hDV =>
        d.gensVanish j' z hDV j (hz.mem_open (V.chart2 ⟨j / 2, hj⟩).1.isOpen hx'))
  · have hEPrime : (V.coord 0 / V.coord ⟨j / 2, hj⟩) ^ a * E ω =
        ∑ τ, c τ * (Matrix.of fun i l => d.shiftDerivation l (u τ i) / u τ i).det := by
      have h := congrArg E hsum
      rw [map_smul, smul_eq_mul, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, smul_eq_mul, eval_log_wedge_eq_logJacobian hE]
    have h0 := V.coordNeZero 0
    have hb := V.coordNeZero ⟨j / 2, hj⟩
    change E ω / V.thetaInterleavedCoords d.θ j ^ a =
      ∑ τ, algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ *
        ∏ _e : Fin 1, (Matrix.of fun i l => d.shiftDerivation l (u τ i) / u τ i).det
    simp only [Fin.prod_univ_one, mul_assoc, ← Finset.mul_sum, ← hEPrime, thetaInterleavedCoords, interleaveWithTheta, map_inv₀,
      map_pow]
    field_simp
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

end ArithmeticCore.V.SchemeSetting2
