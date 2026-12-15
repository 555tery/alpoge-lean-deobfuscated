/- Reading edition
Combines coordinate choices based on the size of 1 − y with explicit formulas for identity
permutation orbit rows to establish an archimedean determinant bound.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms

section
variable {L : Type} [Field L]

theorem max_neg_sub_max_eq_neg (t : ℝ) : max (-t) 0 - max t 0 = -t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem local_bound_of_half_le_abs_one_sub (selectedCoordinates : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : 1 / 2 ≤ selectedCoordinates (1 - y)) :
    localContribution (fun z => -Real.log (selectedCoordinates z)) y + Real.log (selectedCoordinates y) ≤ Real.log 2 := by
  have hb : 0 < selectedCoordinates (1 - y) := selectedCoordinates.pos (sub_ne_zero.mpr (Ne.symm h1))
  have hlog : -Real.log 2 ≤ Real.log (selectedCoordinates (1 - y)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [inv_eq_one_div]; exact h)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := max_neg_sub_max_eq_neg (Real.log (selectedCoordinates y))
  show max (-Real.log (selectedCoordinates y)) 0 + max (-Real.log (selectedCoordinates (1 - y))) 0 - max (- -Real.log (selectedCoordinates y)) 0 +
    Real.log (selectedCoordinates y) ≤ Real.log 2
  rw [neg_neg]
  have : max (-Real.log (selectedCoordinates (1 - y))) 0 ≤ Real.log 2 := max_le (by linarith) h2.le
  linarith

theorem local_bound_of_abs_one_sub_lt_half (selectedCoordinates : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : selectedCoordinates (1 - y) < 1 / 2) :
    localContribution (fun z => -Real.log (selectedCoordinates z)) y + Real.log (selectedCoordinates (1 - y)) ≤ Real.log 2 := by
  have hb : 0 < selectedCoordinates (1 - y) := selectedCoordinates.pos (sub_ne_zero.mpr (Ne.symm h1))
  have hTriangle : (1 : ℝ) ≤ selectedCoordinates y + selectedCoordinates (1 - y) := by
    have e : y + (1 - y) = 1 := by ring
    have := selectedCoordinates.add_le y (1 - y)
    rwa [e, selectedCoordinates.map_one] at this
  have hlb : Real.log (selectedCoordinates (1 - y)) < 0 := Real.log_neg hb (by linarith)
  have hla : -Real.log 2 < Real.log (selectedCoordinates y) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by rw [inv_eq_one_div]; linarith)
  have hm := max_neg_sub_max_eq_neg (Real.log (selectedCoordinates y))
  show max (-Real.log (selectedCoordinates y)) 0 + max (-Real.log (selectedCoordinates (1 - y))) 0 - max (- -Real.log (selectedCoordinates y)) 0 +
    Real.log (selectedCoordinates (1 - y)) ≤ Real.log 2
  rw [neg_neg, max_eq_left (by linarith : (0 : ℝ) ≤ -Real.log (selectedCoordinates (1 - y)))]
  linarith

theorem exists_archimedean_coordinate (selectedCoordinates : AbsoluteValue L ℝ) {N : L} (hN : N ≠ 0) {y : L} (hy : y ≠ 0)
    (h1 : y ≠ 1) :
    ∃ u : Fin 3, coordinateTransform2 u y ≠ 0 ∧ coordinateDerivative u y ≠ 0 ∧
      localContribution (fun z => -Real.log (selectedCoordinates z)) y - (Real.log 2 - Real.log (selectedCoordinates N)) ≤
        Real.log (selectedCoordinates (N * coordinateDerivative u y / coordinateTransform2 u y)) := by
  have ha : 0 < selectedCoordinates y := selectedCoordinates.pos hy
  have hb' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hn : 0 < selectedCoordinates N := selectedCoordinates.pos hN
  have c0 : coordinateTransform2 (0 : Fin 3) y = y := rfl
  have d0 : coordinateDerivative (0 : Fin 3) y = 1 := rfl
  have c1 : coordinateTransform2 (1 : Fin 3) y = 1 - y := rfl
  have d1 : coordinateDerivative (1 : Fin 3) y = -1 := rfl
  by_cases h : 1 / 2 ≤ selectedCoordinates (1 - y)
  · refine ⟨0, by rw [c0]; exact hy, by rw [d0]; exact one_ne_zero, ?_⟩
    rw [c0, d0, mul_one, map_div₀, Real.log_div hn.ne' ha.ne']
    have := local_bound_of_half_le_abs_one_sub selectedCoordinates h1 h
    linarith
  · push_neg at h
    refine ⟨1, by rw [c1]; exact hb', by rw [d1]; exact neg_ne_zero.mpr one_ne_zero, ?_⟩
    have e : N * -1 / (1 - y) = -(N / (1 - y)) := by ring
    rw [c1, d1, e, AbsoluteValue.map_neg, map_div₀, Real.log_div hn.ne' (selectedCoordinates.pos hb').ne']
    have := local_bound_of_abs_one_sub_lt_half selectedCoordinates h1 h
    linarith

def identityOrbitIndex {d : ℕ} (u : Fin 3) (i : Fin d) : OrbitIndex d :=
  ⟨1, u, i, ⟨0, Nat.factorial_pos d⟩, false⟩

theorem identity_orbit_base_eq {d : ℕ} (ζ : L) (x : Fin d → L) (u : Fin 3) (i : Fin d) :
    (identityOrbitIndex u i).base_proof ζ x = (d.factorial : L) * coordinateTransform2 u (x i) := by
  simp [identityOrbitIndex, OrbitIndex.base_proof]

theorem identity_orbit_derivative_eq {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) :
    (identityOrbitIndex u i).orbitDerivativeRow ζ x g = ((d.factorial : L) * coordinateDerivative u (x i)) • g i := by
  ext k
  simp [identityOrbitIndex, OrbitIndex.orbitDerivativeRow, Finset.sum_apply, mul_assoc]

theorem identity_orbit_log_row_eq {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) (hN : (d.factorial : L) ≠ 0) (hu : coordinateTransform2 u (x i) ≠ 0) :
    ((d.factorial : L) / (identityOrbitIndex u i).base_proof ζ x) • (identityOrbitIndex u i).orbitDerivativeRow ζ x g =
      ((d.factorial : L) * coordinateDerivative u (x i) / coordinateTransform2 u (x i)) • g i := by
  rw [identity_orbit_base_eq, identity_orbit_derivative_eq, smul_smul]
  congr 1
  field_simp

end

theorem archimedean_determinant_bound : ArchimedeanOrbitDeterminantBound := by
  intro L _ _ d s ζ x g A selectedCoordinates hx hDetAux4
  have hN : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  choose u hu0 hu1 hu using fun a : Fin s => exists_archimedean_coordinate selectedCoordinates hN (hx (A a)).1 (hx (A a)).2
  set c : Fin s → L := fun a => (d.factorial : L) * coordinateDerivative (u a) (x (A a)) / coordinateTransform2 (u a) (x (A a))
    with hc
  have hc0 : ∀ a, c a ≠ 0 := fun a => div_ne_zero (mul_ne_zero hN (hu1 a)) (hu0 a)
  have hJac : jacobian5 ζ x g (fun a => identityOrbitIndex (u a) (A a)) =
      (∏ a, c a) * (Matrix.of fun a => g (A a)).det := by
    unfold jacobian5
    have hM : (Matrix.of fun a => ((d.factorial : L) / (identityOrbitIndex (u a) (A a)).base_proof ζ x) •
        (identityOrbitIndex (u a) (A a)).orbitDerivativeRow ζ x g) = Matrix.diagonal c * Matrix.of fun a => g (A a) := by
      ext a k
      rw [Matrix.of_apply, identity_orbit_log_row_eq ζ x g (u a) (A a) hN (hu0 a), Matrix.diagonal_mul]
      simp [hc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  have hProdBound : (∏ a, c a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hc0 a
  refine ⟨fun a => identityOrbitIndex (u a) (A a), fun a => ⟨rfl, fun h => by simp [identityOrbitIndex] at h⟩, ?_, ?_⟩
  · rw [hJac]; exact mul_ne_zero hProdBound hDetAux4
  · rw [hJac, map_mul, map_prod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun a _ => (selectedCoordinates.pos (hc0 a)).ne') (selectedCoordinates.pos hDetAux4).ne',
      Real.log_prod fun a _ => (selectedCoordinates.pos (hc0 a)).ne']
    have hs : ∑ a, (localContribution (fun y => -Real.log (selectedCoordinates y)) (x (A a)) -
        (Real.log 2 - Real.log (selectedCoordinates ((d.factorial : ℕ) : L)))) ≤ ∑ a, Real.log (selectedCoordinates (c a)) :=
      Finset.sum_le_sum fun a _ => hu a
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith

end ArithmeticCore.UniformSelection.PolyNorms
