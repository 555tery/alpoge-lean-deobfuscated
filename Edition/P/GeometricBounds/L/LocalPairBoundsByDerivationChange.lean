/- Reading edition
Combines valuation bounds for logarithmic derivatives with determinant identities for
changes of derivations to obtain the local pair bound from divisorial frames.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.C.ConeValuationsAndCoefficientDescent

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace local_pair_bound_from_frames2

section
variable {K Ω : Type} [Field K] [Field Ω]

theorem valuation_eq_one_of_mem_of_inv_mem3 {O : ValuationSubring Ω} {x : Ω} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have a := (O.valuation_le_one_iff x).2 h1
  have b := (O.valuation_le_one_iff _).2 h2
  refine le_antisymm a ?_
  calc (1 : O.ValueGroup) = O.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ hx, map_one]
    _ = O.valuation x * O.valuation x⁻¹ := map_mul _ _ _
    _ ≤ O.valuation x * 1 := mul_le_mul_right b _
    _ = O.valuation x := mul_one _

theorem mem_and_inv_mem_of_valuation_one {O : ValuationSubring Ω} {x : Ω} (h : O.valuation x = 1) :
    x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    simp at h
  · rw [map_inv₀, h, inv_one]

theorem sum_derivation_apply8 [CharZero Ω] {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ Ω Ω) (x : Ω) :
    (∑ k ∈ s, D k) x = ∑ k ∈ s, D k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, ih]

theorem valuation_eval_le_of_coeff_le (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω} (hw : O.valuation w = 1)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M) :
    O.valuation (P.eval₂ f w) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow, hw, one_pow, mul_one]
  exact hM i

theorem valuation_deriv_eval_le [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (P : Polynomial K) {M : O.ValueGroup} (hM : ∀ i, O.valuation (f (P.coeff i)) ≤ M)
    (hM' : ∀ i, O.valuation (D (f (P.coeff i))) ≤ M) :
    O.valuation (D (P.eval₂ f w)) ≤ M := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hD]
  refine Valuation.map_add_le _ ?_ ?_
  · have hi : O.valuation (i : Ω) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O i)
    have h1 : O.valuation (i • w ^ (i - 1) • (c * w)) ≤ 1 := by
      rw [nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, map_pow, hw, one_pow, one_mul,
        mul_one]
      exact mul_le_one' hi hc
    rw [smul_eq_mul, map_mul]
    calc _ ≤ O.valuation (f (P.coeff i)) * 1 := mul_le_mul_right h1 _
      _ ≤ M := by rw [mul_one]; exact hM i
  · rw [smul_eq_mul, map_mul, map_pow, hw, one_pow, one_mul]
    exact hM' i

theorem le_of_valuation_mul_le_valuation_mul {O : ValuationSubring Ω} {z : Ω} (hz : z ≠ 0) {A B : O.ValueGroup}
    (h : O.valuation z * A ≤ O.valuation z * B) : A ≤ B := by
  have hWitness : O.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  have := mul_le_mul_right h (O.valuation z)⁻¹
  rwa [inv_mul_cancel_left₀ hWitness, inv_mul_cancel_left₀ hWitness] at this

theorem mul_deriv_div_eq_sub [CharZero Ω] (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0) :
    z * D (y / z) = D y - y / z * D z := by
  obtain ⟨q, rfl⟩ : ∃ q, y = q * z := ⟨y / z, by rw [div_mul_cancel₀ _ hz]⟩
  rw [mul_div_assoc, div_self hz, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem valuation_deriv_div_le_self [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω} (hz : z ≠ 0)
    (hy : O.valuation (D y) ≤ O.valuation y) (hz' : O.valuation (D z) ≤ O.valuation z) :
    O.valuation (D (y / z)) ≤ O.valuation (y / z) := by
  have hyEq5 : O.valuation y = O.valuation (y / z) * O.valuation z := by
    rw [← map_mul, div_mul_cancel₀ _ hz]
  refine le_of_valuation_mul_le_valuation_mul hz ?_
  rw [← map_mul, mul_deriv_div_eq_sub D hz, mul_comm (O.valuation z), ← hyEq5]
  refine Valuation.map_sub_le _ hy ?_
  rw [map_mul, hyEq5]
  exact mul_le_mul_right hz' _

theorem valuation_deriv_div_le_one [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω) {y z : Ω}
    (hz : z ≠ 0)
    (hzAux2 : O.valuation z = 1) (hyz : O.valuation (y / z) ≤ 1)
    (hy : O.valuation (D y) ≤ 1) (hz' : O.valuation (D z) ≤ 1) :
    O.valuation (D (y / z)) ≤ 1 := by
  have : O.valuation (z * D (y / z)) ≤ 1 := by
    rw [mul_deriv_div_eq_sub D hz]
    refine Valuation.map_sub_le _ hy ?_
    rw [map_mul]
    exact mul_le_one' hyz hz'
  rwa [map_mul, hzAux2, one_mul] at this

theorem exists_eval_div_of_mem_closure (f : K →+* Ω) (w : Ω) {ξ : Ω}
    (h : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    ∃ P Q : Polynomial K, ξ = P.eval₂ f w / Q.eval₂ f w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 h
  have hle : Subring.closure (insert w (Set.range f)) ≤ (Polynomial.eval₂RingHom f w).range := by
    rw [Subring.closure_le]
    rintro x (rfl | ⟨c, rfl⟩)
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C c, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem valuation_det_le_one (O : ValuationSubring Ω) {m : ℕ} (M : Matrix (Fin m) (Fin m) Ω)
    (h : ∀ i j, O.valuation (M i j) ≤ 1) : O.valuation M.det ≤ 1 := by
  rw [O.valuation_le_one_iff]
  let M' : Matrix (Fin m) (Fin m) O := fun i j => ⟨M i j, (O.valuation_le_one_iff _).1 (h i j)⟩
  have hM : M = O.subtype.mapMatrix M' := by ext i j; rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

theorem valuation_log_deriv_le_one_on_closure [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (D (f y)) ≤ O.valuation (f y))
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := exists_eval_div_of_mem_closure f w hξ
  have hPolyBound4 : ∀ P : Polynomial K, O.valuation (D (P.eval₂ f w)) ≤ O.valuation (P.eval₂ f w) :=
    fun P => valuation_deriv_eval_le O f hw D hc hD P (hg P) fun i => (hf _).trans (hg P i)
  by_cases hQ : Q.eval₂ f w = 0
  · simp [hQ]
  have := valuation_deriv_div_le_self O D hQ (hPolyBound4 P) (hPolyBound4 Q)
  set ξ := P.eval₂ f w / Q.eval₂ f w
  rw [map_div₀]
  by_cases h0 : O.valuation ξ = 0
  · rw [h0, div_zero]
    exact zero_le
  · calc O.valuation (D ξ) / O.valuation ξ ≤ O.valuation ξ / O.valuation ξ := by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left this _
      _ = 1 := div_self h0

theorem valuation_log_deriv_le_one_of_unit [CharZero Ω] (O : ValuationSubring Ω) (f : K →+* Ω) {w : Ω}
    (hw : O.valuation w = 1)
    (hg : ∀ (P : Polynomial K) i, O.valuation (f (P.coeff i)) ≤ O.valuation (P.eval₂ f w))
    (D : Derivation ℚ Ω Ω) {c : Ω} (hc : O.valuation c ≤ 1) (hD : D w = c * w)
    (hf : ∀ y, O.valuation (f y) ≤ 1 → O.valuation (D (f y)) ≤ 1)
    {ξ : Ω} (hξ : ξ ∈ Subfield.closure (insert w (Set.range f))) (h1 : O.valuation ξ = 1) :
    O.valuation (D ξ / ξ) ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := exists_eval_div_of_mem_closure f w hξ
  have hQ : Q.eval₂ f w ≠ 0 := by
    intro h
    rw [h, div_zero, map_zero] at h1
    exact zero_ne_one h1
  have hQNeZero : Q ≠ 0 := by
    rintro rfl
    exact hQ (Polynomial.eval₂_zero _ _)
  obtain ⟨k, hk, hmax⟩ := Q.support.exists_max_image (fun i => O.valuation (f (Q.coeff i)))
    (Polynomial.nonempty_support_iff.2 hQNeZero)
  have hd : Q.coeff k ≠ 0 := Polynomial.mem_support_iff.1 hk
  have hfd : f (Q.coeff k) ≠ 0 := (map_ne_zero f).2 hd
  have hMulAux : O.valuation (f (Q.coeff k)) ≠ 0 := (Valuation.ne_zero_iff _).2 hfd
  have hRealization : ∀ S : Polynomial K, (Polynomial.C (Q.coeff k)⁻¹ * S).eval₂ f w =
      (f (Q.coeff k))⁻¹ * S.eval₂ f w := by
    intro S
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_inv₀]
  have hXi : P.eval₂ f w / Q.eval₂ f w = (Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w /
      (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w := by
    rw [hRealization, hRealization, mul_div_mul_left _ _ (inv_ne_zero hfd)]
  rw [hXi] at h1 ⊢
  have hDenPos : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * Q).coeff i)) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hi : i ∈ Q.support
    · calc _ ≤ (O.valuation (f (Q.coeff k)))⁻¹ * O.valuation (f (Q.coeff k)) :=
            mul_le_mul_right (hmax i hi) _
        _ = 1 := inv_mul_cancel₀ hMulAux
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, map_zero, mul_zero]
      exact zero_le
  have hQLower : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w) = 1 := by
    refine le_antisymm (valuation_eval_le_of_coeff_le O f hw _ hDenPos) ?_
    have := hg (Polynomial.C (Q.coeff k)⁻¹ * Q) k
    rwa [Polynomial.coeff_C_mul, inv_mul_cancel₀ hd, map_one, map_one] at this
  have hRhoMem8 : (Polynomial.C (Q.coeff k)⁻¹ * Q).eval₂ f w ≠ 0 := by
    intro h
    rw [h, map_zero] at hQLower
    exact zero_ne_one hQLower
  have hP1 : O.valuation ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) = 1 := by
    rw [← div_mul_cancel₀ ((Polynomial.C (Q.coeff k)⁻¹ * P).eval₂ f w) hRhoMem8, map_mul, h1, hQLower,
      one_mul]
  have hPc : ∀ i, O.valuation (f ((Polynomial.C (Q.coeff k)⁻¹ * P).coeff i)) ≤ 1 :=
    fun i => hP1 ▸ hg _ i
  have hDBound3 := valuation_deriv_eval_le O f hw D hc hD _ hPc fun i => hf _ (hPc i)
  have hDAux7 := valuation_deriv_eval_le O f hw D hc hD _ hDenPos fun i => hf _ (hDenPos i)
  rw [map_div₀, h1, div_one]
  exact valuation_deriv_div_le_one O D hRhoMem8 hQLower h1.le hDBound3 hDAux7

end

section
variable {n : ℕ} {X Y : DifferentialField n} (ι : Y.K →+* X.K) (R : EulerExtension X) (a : X.K)

abbrev baseFieldEmbedding : Y.K →+* R.Ω := (algebraMap X.K R.Ω).comp ι

def mappedLogDerivative (k : Fin n) : R.Ω := algebraMap X.K R.Ω (X.D k a / a)

def liftedDerivations3 (c : Matrix (Fin n) (Fin n) Y.K) : Fin (n + 1) → Derivation ℚ R.Ω R.Ω :=
  Fin.cons (α := fun _ => Derivation ℚ R.Ω R.Ω) (R.D 0) fun j =>
    ∑ k, baseFieldEmbedding ι R (c j k) • (R.D k.succ - mappedLogDerivative R a k • R.D 0)

def change (c : Matrix (Fin n) (Fin n) Y.K) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.Ω :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → R.Ω) (Fin.cons (α := fun _ => R.Ω) 1 0)
    fun j => Fin.cons (α := fun _ => R.Ω) (-∑ k, baseFieldEmbedding ι R (c j k) * mappedLogDerivative R a k)
      fun k => baseFieldEmbedding ι R (c j k))

theorem changed_derivation_succ_apply (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (x : R.Ω) :
    liftedDerivations3 ι R a c j.succ x = ∑ k, baseFieldEmbedding ι R (c j k) * (R.D k.succ x - mappedLogDerivative R a k * R.D 0 x) := by
  simp only [liftedDerivations3, Fin.cons_succ, sum_derivation_apply8, Derivation.smul_apply, Derivation.sub_apply,
    smul_eq_mul]

theorem det_change_eq_map_det (c : Matrix (Fin n) (Fin n) Y.K) : (change ι R a c).det = baseFieldEmbedding ι R c.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, RingHom.map_det]
  simp [change, Matrix.submatrix, RingHom.mapMatrix_apply, Matrix.map]

theorem log_deriv_matrix_eq_change_mul (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    (Matrix.of fun i l => liftedDerivations3 ι R a c i (ξ l) / ξ l) =
      change ι R a c * Matrix.of fun i l => R.D i (ξ l) / ξ l := by
  ext i l
  induction i using Fin.cases with
  | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, change, liftedDerivations3]
  | succ j =>
    rw [Matrix.of_apply, changed_derivation_succ_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [change, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
    rw [Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem log_jacobian_change (c : Matrix (Fin n) (Fin n) Y.K) (ξ : Fin (n + 1) → R.Ω) :
    placeVolumeSum (liftedDerivations3 ι R a c) ξ = baseFieldEmbedding ι R c.det * placeVolumeSum R.D ξ := by
  unfold placeVolumeSum
  rw [log_deriv_matrix_eq_change_mul, Matrix.det_mul, det_change_eq_map_det]

theorem derivation_apply_eq_sum_repr_mul (F : Derivation ℚ Y.K Y.K) (y : Y.K) : F y = ∑ k, Y.D.repr F k * Y.D k y := by
  conv_lhs => rw [← Y.D.sum_repr F]
  rw [sum_derivation_apply8]
  simp [Derivation.smul_apply]

def derivationCoordMatrix (E : Fin n → Derivation ℚ Y.K Y.K) : Matrix (Fin n) (Fin n) Y.K :=
  Matrix.of fun j k => Y.D.repr (E j) k

theorem log_jacobian_eq_det_repr_mul (E : Fin n → Derivation ℚ Y.K Y.K) (v : Fin n → Y.K) :
    placeVolumeSum E v = (derivationCoordMatrix E).det * placeVolumeSum Y.D v := by
  unfold placeVolumeSum
  rw [← Matrix.det_mul]
  congr 1
  ext j i
  simp [Matrix.mul_apply, derivationCoordMatrix, derivation_apply_eq_sum_repr_mul (E j), Finset.sum_div, mul_div_assoc]

end

end local_pair_bound_from_frames2

theorem local_pair_bound_from_frames2 : DerivationComparisonReduction := by
  intro hML hSubsetF n X Y ι R a O hτ ha hG hDivEq2
  have hD : ∀ k y, ι (Y.D k y) = X.D k (ι y) := ((hML n X).1 Y ι hτ).1
  obtain ⟨hw1, hTransport⟩ := hG
  have coneMetricMatrix : ∀ (P : Polynomial Y.K) i, O.valuation (local_pair_bound_from_frames2.baseFieldEmbedding ι R (P.coeff i)) ≤
      O.valuation (P.eval₂ (local_pair_bound_from_frames2.baseFieldEmbedding ι R) (R.u * algebraMap X.K R.Ω a)) := by
    intro P i
    have := hTransport (P.map ι) i
    rwa [Polynomial.coeff_map, Polynomial.aeval_def, Polynomial.eval₂_map] at this
  have e0 : ∀ x : X.K, R.D 0 (algebraMap X.K R.Ω x) = 0 := R.euler.2
  have e1 : ∀ (k : Fin n) (x : X.K),
      R.D k.succ (algebraMap X.K R.Ω x) = algebraMap X.K R.Ω (X.D k x) :=
    fun k => (R.extend k).2
  have hw0 : R.D 0 (R.u * algebraMap X.K R.Ω a) = 1 * (R.u * algebraMap X.K R.Ω a) := by
    rw [Derivation.leibniz, e0, R.euler.1, smul_eq_mul, smul_eq_mul]
    ring
  have hws : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n),
      local_pair_bound_from_frames2.liftedDerivations3 ι R a c j.succ (R.u * algebraMap X.K R.Ω a) =
        0 * (R.u * algebraMap X.K R.Ω a) := by
    intro c j
    rw [local_pair_bound_from_frames2.changed_derivation_succ_apply, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : local_pair_bound_from_frames2.mappedLogDerivative R a k * algebraMap X.K R.Ω a =
        algebraMap X.K R.Ω (X.D k a) := by
      rw [local_pair_bound_from_frames2.mappedLogDerivative, ← map_mul, div_mul_cancel₀ _ ha]
    rw [Derivation.leibniz, Derivation.leibniz, e0, e1, (R.extend k).1, R.euler.1, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (-(local_pair_bound_from_frames2.baseFieldEmbedding ι R (c j k) * R.u)) * hk
  have hfNeZero2 : ∀ y, R.D 0 (local_pair_bound_from_frames2.baseFieldEmbedding ι R y) = 0 := fun y => e0 (ι y)
  have hFrameEstimate : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (j : Fin n) (y : Y.K),
      local_pair_bound_from_frames2.liftedDerivations3 ι R a c j.succ (local_pair_bound_from_frames2.baseFieldEmbedding ι R y) =
        local_pair_bound_from_frames2.baseFieldEmbedding ι R (∑ k, c j k * Y.D k y) := by
    intro c j y
    rw [local_pair_bound_from_frames2.changed_derivation_succ_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfNeZero2, mul_zero, sub_zero, map_mul]
    simp only [local_pair_bound_from_frames2.baseFieldEmbedding, RingHom.comp_apply, e1, hD]
  obtain ⟨⟨E, u, hENondeg, hE⟩, ⟨E', u', hNondeg11, hu', hEPrime⟩⟩ := hSubsetF n Y _ hDivEq2
  have hComponent : ∀ (F : Fin n → Derivation ℚ Y.K Y.K) (j : Fin n) (y : Y.K),
      ∑ k, local_pair_bound_from_frames2.derivationCoordMatrix F j k * Y.D k y = F j y := by
    intro F j y
    rw [local_pair_bound_from_frames2.derivation_apply_eq_sum_repr_mul (F j) y]
    rfl
  have key : ∀ (c : Matrix (Fin n) (Fin n) Y.K) (v : Fin n → Y.K) (ξ : Fin (n + 1) → R.Ω),
      c.det * placeVolumeSum Y.D v = 1 →
      (∀ i l, O.valuation (local_pair_bound_from_frames2.liftedDerivations3 ι R a c i (ξ l) / ξ l) ≤ 1) →
      O.valuation (placeVolumeSum R.D ξ) ≤
        O.valuation (algebraMap X.K R.Ω (ι (placeVolumeSum Y.D v))) := by
    intro c v ξ hc hEntryBound
    have h1 := local_pair_bound_from_frames2.log_jacobian_change ι R a c ξ
    have h2 : placeVolumeSum R.D ξ = local_pair_bound_from_frames2.baseFieldEmbedding ι R (placeVolumeSum Y.D v) *
        placeVolumeSum (local_pair_bound_from_frames2.liftedDerivations3 ι R a c) ξ := by
      rw [h1, ← mul_assoc, ← map_mul, mul_comm (placeVolumeSum Y.D v), hc, map_one, one_mul]
    have h3 : O.valuation (placeVolumeSum (local_pair_bound_from_frames2.liftedDerivations3 ι R a c) ξ) ≤ 1 := by
      unfold placeVolumeSum
      exact local_pair_bound_from_frames2.valuation_det_le_one O _ fun i l => hEntryBound i l
    rw [h2, map_mul]
    calc _ ≤ O.valuation (local_pair_bound_from_frames2.baseFieldEmbedding ι R (placeVolumeSum Y.D v)) * 1 :=
          mul_le_mul_right h3 _
      _ = _ := mul_one _
  refine ⟨u, u', fun i => ?_, fun ξ hξ => ⟨?_, fun h1 => ?_⟩⟩
  · obtain ⟨h0, hm, hinv⟩ := local_pair_bound_from_frames2.mem_and_inv_mem_of_valuation_one (hu' i)
    refine local_pair_bound_from_frames2.valuation_eq_one_of_mem_of_inv_mem3 ((map_ne_zero
        (local_pair_bound_from_frames2.baseFieldEmbedding ι R)).2 h0)
      (ValuationSubring.mem_comap.1 hm) ?_
    have := ValuationSubring.mem_comap.1 hinv
    rwa [map_inv₀] at this
  · refine key (local_pair_bound_from_frames2.derivationCoordMatrix E) u ξ ?_ fun i l => ?_
    · rw [← local_pair_bound_from_frames2.log_jacobian_eq_det_repr_mul, hENondeg]
    induction i using Fin.cases with
    | zero =>
      refine local_pair_bound_from_frames2.valuation_log_deriv_le_one_on_closure O _ hw1 coneMetricMatrix (R.D 0) (c :=
          1) (by simp) hw0 (fun y => ?_)
        (hξ l)
      rw [hfNeZero2, map_zero]
      exact zero_le
    | succ j =>
      refine local_pair_bound_from_frames2.valuation_log_deriv_le_one_on_closure O _ hw1 coneMetricMatrix _ (c :=
          0) (by simp) (hws _ j) (fun y => ?_)
        (hξ l)
      rw [hFrameEstimate, hComponent]
      by_cases hy : y = 0
      · simp [hy]
      have h := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hE j y))
      rw [map_div₀, map_div₀] at h
      have hWitness : O.valuation (local_pair_bound_from_frames2.baseFieldEmbedding ι R y) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
      calc _ = O.valuation (local_pair_bound_from_frames2.baseFieldEmbedding ι R (E j y)) /
              O.valuation (local_pair_bound_from_frames2.baseFieldEmbedding ι R y) * O.valuation
                  (local_pair_bound_from_frames2.baseFieldEmbedding ι R y) :=
            (div_mul_cancel₀ _ hWitness).symm
        _ ≤ 1 * O.valuation (local_pair_bound_from_frames2.baseFieldEmbedding ι R y) := mul_le_mul_left h _
        _ = _ := one_mul _
  · refine key (local_pair_bound_from_frames2.derivationCoordMatrix E') u' ξ ?_ fun i l => ?_
    · rw [← local_pair_bound_from_frames2.log_jacobian_eq_det_repr_mul, hNondeg11]
    induction i using Fin.cases with
    | zero =>
      refine local_pair_bound_from_frames2.valuation_log_deriv_le_one_of_unit O _ hw1 coneMetricMatrix (R.D 0) (c := 1) (by simp) hw0
        (fun y _ => ?_) (hξ l) (h1 l)
      rw [hfNeZero2, map_zero]
      exact zero_le
    | succ j =>
      refine local_pair_bound_from_frames2.valuation_log_deriv_le_one_of_unit O _ hw1 coneMetricMatrix _ (c := 0) (by simp) (hws _ j)
        (fun y hy => ?_) (hξ l) (h1 l)
      rw [hFrameEstimate, hComponent]
      have hm : y ∈ O.comap (local_pair_bound_from_frames2.baseFieldEmbedding ι R) :=
        ValuationSubring.mem_comap.2 ((O.valuation_le_one_iff _).1 hy)
      exact (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hEPrime j y hm))

end ArithmeticCore.MilnorWood2.Cone
