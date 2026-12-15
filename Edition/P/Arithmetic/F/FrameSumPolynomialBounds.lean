/- Reading edition
Defines integer polynomials representing root of unity weighted frame sums, verifies their
evaluation, and bounds degree and coefficient norm by factorial powers, giving eventual
smallness of frame values.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial

def fourMulFactorialCube (d : ℕ) : ℕ := 4 * d.factorial ^ 3

section
variable {d : ℕ}

def coordinateTransformPoly (u : Fin 3) (i : Fin d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  ![X (some (i, false)), 1 - X (some (i, false)), X (some (i, true))] u

def frameValuePoly (b : OrbitIndex d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  (∑ j ∈ Finset.range d.factorial, X none ^ (j * (b.permIndex2 : ℕ)) * coordinateTransformPoly b.coord ((b.perm ^ j) b.start)) +
    if b.shift then 1 else 0

theorem aeval_coordPoly {K : Type} [Field K] (ζ : K) (x : Fin d → K) (u : Fin 3) (i : Fin d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (coordinateTransformPoly u i) =
      coordinateTransform2 u (x i) := by
  fin_cases u <;> simp [coordinateTransformPoly, coordinateTransform2]

theorem aeval_frameValuePoly {K : Type} [Field K] (ζ : K) (x : Fin d → K) (b : OrbitIndex d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (frameValuePoly b) =
      b.base_proof ζ x := by
  cases h : b.shift <;> simp [frameValuePoly, OrbitIndex.base_proof, h, aeval_coordPoly]

theorem totalDegree_coordPoly_le (u : Fin 3) (i : Fin d) : (coordinateTransformPoly u i).totalDegree ≤ 1 := by
  fin_cases u
  · simp [coordinateTransformPoly, totalDegree_X]
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · simp [coordinateTransformPoly, totalDegree_X]

theorem coeffL1Norm_coordPoly_le (u : Fin 3) (i : Fin d) : coeffNatAbsSum5 (coordinateTransformPoly u i) ≤ 2 := by
  have hX : ∀ v : Option (Fin d × Bool), coeffNatAbsSum5 (X v : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := fun v => by
    rw [X, coeff_l1_norm_monomial]; rfl
  fin_cases u
  · simp [coordinateTransformPoly, hX]
  · show coeffNatAbsSum5 (1 - X (some (i, false))) ≤ 2
    rw [sub_eq_add_neg]
    refine (coeff_l1_norm_add_le _ _).trans ?_
    rw [coeff_l1_norm_neg, coeff_l1_norm_one, hX]
  · simp [coordinateTransformPoly, hX]

theorem totalDegree_frameValuePoly_le (b : OrbitIndex d) : (frameValuePoly b).totalDegree ≤ d.factorial ^ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)) ?_)
  · have hj' : j < d.factorial := Finset.mem_range.1 hj
    have hk : (b.permIndex2 : ℕ) < d.factorial := b.permIndex2.2
    have hjk : j * (b.permIndex2 : ℕ) < d.factorial * d.factorial := Nat.mul_lt_mul'' hj' hk
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_coordPoly_le b.coord ((b.perm ^ j) b.start)
    have h2 : (X none ^ (j * (b.permIndex2 : ℕ)) : MvPolynomial (Option (Fin d × Bool)) ℤ).totalDegree ≤ j * (b.permIndex2 : ℕ) :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    rw [sq]
    omega
  · split_ifs <;> simp

theorem coeffL1Norm_frameValuePoly_le (b : OrbitIndex d) : coeffNatAbsSum5 (frameValuePoly b) ≤ 3 * d.factorial := by
  have hX : coeffNatAbsSum5 (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := by rw [X, coeff_l1_norm_monomial]; rfl
  have hPointwise : ∀ j, coeffNatAbsSum5 (X none ^ (j * (b.permIndex2 : ℕ)) * coordinateTransformPoly b.coord ((b.perm ^ j) b.start)) ≤ 2 := fun j =>
    (coeff_l1_norm_mul_le _ _).trans (by
      have := (coeff_l1_norm_pow_le (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) (j * (b.permIndex2 : ℕ)))
      rw [hX, one_pow] at this
      nlinarith [coeffL1Norm_coordPoly_le b.coord ((b.perm ^ j) b.start)])
  have hsum : coeffNatAbsSum5 (∑ j ∈ Finset.range d.factorial,
      X none ^ (j * (b.permIndex2 : ℕ)) * coordinateTransformPoly b.coord ((b.perm ^ j) b.start)) ≤ 2 * d.factorial :=
    (coeff_l1_norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hPointwise j).trans (by simp [mul_comm]))
  have hc : coeffNatAbsSum5 (if b.shift then (1 : MvPolynomial (Option (Fin d × Bool)) ℤ) else 0) ≤ 1 := by
    split_ifs <;> simp [coeff_l1_norm_one, coeff_l1_norm_zero]
  have hpos := d.factorial_pos
  refine (coeff_l1_norm_add_le _ _).trans ?_
  omega

theorem three_mul_le_two_pow_two_mul (n : ℕ) : 3 * n ≤ 2 ^ (2 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
  rw [pow_mul', sq]
  nlinarith [h2, Nat.le_mul_self n]

theorem small_frameValuePoly (b : OrbitIndex d) : Small2 2 (fourMulFactorialCube d) (frameValuePoly b) := by
  have hpos := d.factorial_pos
  have hIneq2 : d.factorial ^ 2 ≤ 4 * d.factorial ^ 3 := by
    rw [pow_succ]; nlinarith [Nat.zero_le (d.factorial ^ 2)]
  refine ⟨(totalDegree_frameValuePoly_le b).trans hIneq2, (coeffL1Norm_frameValuePoly_le b).trans
    ((three_mul_le_two_pow_two_mul _).trans (Nat.pow_le_pow_right (by norm_num) ?_))⟩
  unfold fourMulFactorialCube
  nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem small_frameValuePoly_pow (b : OrbitIndex d) : Small2 2 (fourMulFactorialCube d) (frameValuePoly b ^ d.factorial) := by
  have hpos := d.factorial_pos
  refine ⟨(totalDegree_pow _ _).trans ?_, (coeff_l1_norm_pow_le _ _).trans ?_⟩
  · have h := Nat.mul_le_mul_left d.factorial (totalDegree_frameValuePoly_le b)
    unfold fourMulFactorialCube
    nlinarith [Nat.zero_le (d.factorial ^ 3)]
  · refine (Nat.pow_le_pow_left ((coeffL1Norm_frameValuePoly_le b).trans (three_mul_le_two_pow_two_mul _)) _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold fourMulFactorialCube
    nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem Small2.mono19 {σ : Type} {P : MvPolynomial σ ℤ} {m n : ℕ} (h : Small2 2 m P) (hmn : m ≤ n) :
    Small2 2 n P :=
  ⟨h.1.trans hmn, h.2.trans (Nat.pow_le_pow_right (by norm_num) hmn)⟩

end

theorem frame_poly_bounds_eventually : HoldsEventually BoundedBlockPolynomials :=
  ⟨fourMulFactorialCube, fun _ _ hG d b => ⟨frameValuePoly b, frameValuePoly b ^ d.factorial, (small_frameValuePoly b).mono19 (hG d),
    (small_frameValuePoly_pow b).mono19 (hG d), fun K _ ζ x =>
      ⟨aeval_frameValuePoly ζ x b, by rw [map_pow, aeval_frameValuePoly]; rfl⟩⟩⟩

end ArithmeticCore.UniformSelection.PolyNorms
