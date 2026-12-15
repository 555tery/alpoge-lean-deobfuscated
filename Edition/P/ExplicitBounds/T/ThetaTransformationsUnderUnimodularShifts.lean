/- Reading edition
Shows how Siegel-space theta constants transform under integral unimodular conjugation Ω ↦
UᵀΩU and symmetric integral translations Ω ↦ Ω+B, using integrality of rational
characteristic vectors and diagonal parity.
-/

import Mathlib.Data.Rat.Star
import P.ExplicitBounds.T.ThetaConeSymmetriesAndPartialInversion

open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def isIntegerVector (x : Fin g → ℚ) : Prop := ∀ i, ∃ k : ℤ, x i = k

theorem mem_integerLattice_iff {a : RationalCoordinatePair (Fin g)} :
    a ∈ integerLattice2 (Fin g) ↔ isIntegerVector a.1 ∧ isIntegerVector a.2 := by
  rw [mem_lattice_iff_exists_int_pair]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun i => ⟨l.1 i, rfl⟩, fun i => ⟨l.2 i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v hWitness using h2
    exact ⟨(u, v), Prod.ext (funext hu) (funext hWitness)⟩

theorem isIntegerVector_intMatrix_mulVec (A : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℚ} (h : isIntegerVector x) :
    isIntegerVector (A.map Int.cast *ᵥ x) := by
  choose u hu using h
  exact fun i => ⟨∑ j, A i j * u j, by simp [mulVec, dotProduct, hu]⟩

theorem isIntegerVector_add {x y : Fin g → ℚ} (h : isIntegerVector x) (h' : isIntegerVector y) :
    isIntegerVector (x + y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a + b, by simp [e, e']⟩

theorem isIntegerVector_sub {x y : Fin g → ℚ} (h : isIntegerVector x) (h' : isIntegerVector y) :
    isIntegerVector (x - y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a - b, by simp [e, e']⟩

theorem map_intCast_mul7 {R : Type} [CommRing R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    ((A * B).map Int.cast : Matrix _ _ R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem intCast_mul_eq_one_of_mul_eq_one {R : Type} [CommRing R] {A B : Matrix (Fin g) (Fin g) ℤ}
    (h : A * B = 1) :
    (A.map Int.cast * B.map Int.cast : Matrix _ _ R) = 1 := by
  rw [← map_intCast_mul7, h, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem isIntegerVector_iff_mulVec_of_inverse {A B : Matrix (Fin g) (Fin g) ℤ} (h : B * A = 1) {x : Fin g →
    ℚ} :
    isIntegerVector x ↔ isIntegerVector (A.map Int.cast *ᵥ x) := by
  refine ⟨isIntegerVector_intMatrix_mulVec A, fun k => ?_⟩
  have := isIntegerVector_intMatrix_mulVec B k
  rwa [mulVec_mulVec, intCast_mul_eq_one_of_mul_eq_one h, one_mulVec] at this

theorem ofReal_intMatrix_mulVec (A : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℚ) :
    complexifyVector (fun i => ((A.map Int.cast *ᵥ x : Fin g → ℚ) i : ℝ)) = A.map Int.cast *ᵥ
      complexifyVector fun i => x i := by
  funext i; simp [complexifyVector, mulVec, dotProduct]

theorem siegel_unimodular_conj (s : IsPeriodMatrix Ω) {U W : Matrix (Fin g) (Fin g) ℤ}
    (h : W * U = 1) :
    IsPeriodMatrix ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, s.1.eq, Matrix.mul_assoc]
  · have e : ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
        (U.map Int.cast : Matrix _ _ ℝ)ᴴ * Ω.map Complex.im * U.map Int.cast := by
      ext i j
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [e]
    refine s.2.conjTranspose_mul_mul_same fun x y k => ?_
    have := congrArg ((W.map Int.cast : Matrix _ _ ℝ) *ᵥ ·) k
    simpa only [mulVec_mulVec, intCast_mul_eq_one_of_mul_eq_one h, one_mulVec] using this

theorem riemannTheta_unimodular_conj {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (z : Fin g → ℂ) :
    thetaSeries3 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ((U.map Int.cast)ᵀ *ᵥ z) = thetaSeries3 Ω
      z := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨(U *ᵥ ·), (W *ᵥ ·),
    fun x => by simp only [mulVec_mulVec, h, one_mulVec],
    fun x => by simp only [mulVec_mulVec, h', one_mulVec]⟩
  unfold thetaSeries3
  rw [← e.tsum_eq (fun l : Fin g → ℤ =>
    expPiI ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)))]
  refine tsum_congr fun l => ?_
  have k : (fun i => (e l i : ℂ)) = U.map Int.cast *ᵥ fun i => (l i : ℂ) := by
    funext i; simp [e, mulVec, dotProduct]
  rw [k, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
    dotProduct_mulVec, vecMul_transpose]

theorem thetaChar_unimodular_conj {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1)
    (h' : U * W = 1)
    (a : RationalCoordinatePair (Fin g)) : theta7 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (rationalToRealPair a) =
      theta7 Ω (rationalToRealPair (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have k : periodMap ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (rationalToRealPair a) =
    (U.map Int.cast)ᵀ *ᵥ
      periodMap Ω (rationalToRealPair (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
    simp only [periodMap, rationalToRealPair, ofReal_intMatrix_mulVec]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map (M := U),
      intCast_mul_eq_one_of_mul_eq_one h2, one_mulVec]
  unfold theta7
  rw [k, riemannTheta_unimodular_conj h h', dotProduct_mulVec, vecMul_transpose]
  simp only [rationalToRealPair, ofReal_intMatrix_mulVec]

theorem thetaNull_unimodular_transform (d : 2 ∣ r) (z : r ≠ 0) (s : IsPeriodMatrix Ω)
    {U : Matrix (Fin g) (Fin g) ℤ} (u : IsUnit U) :
    IsPeriodMatrix ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ∧
      ∃ M, IsThetaConeSymmetry M ∧ thetaValueVector r ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) = M
        (thetaValueVector r Ω) := by
  obtain ⟨W, h', h⟩ := isUnit_iff_exists.1 u
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  refine ⟨siegel_unimodular_conj s h, ?_⟩
  obtain ⟨M, m, k⟩ := exists_symmetry_of_theta_transform d z (fun a : RationalCoordinatePair (Fin g) =>
    (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) (fun _ => 0)
    (fun a a' m => by
      simp only [mem_integerLattice_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul, ← mulVec_smul,
        ← isIntegerVector_iff_mulVec_of_inverse h, ← isIntegerVector_iff_mulVec_of_inverse h2])
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact nsmul_mem (zero_mem _) _)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => ⟨_, 1, siegel_unimodular_conj s h, one_ne_zero, fun a => by
      simp [thetaChar_unimodular_conj h h', exp_pi_i_zero]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by
    simp [thetaChar_unimodular_conj h h', exp_pi_i_zero]).trans (one_smul _ _)⟩

theorem quadForm_eq_diag_add_even {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm)
    (l : Fin g → ℤ) :
    ∃ k : ℤ, l ⬝ᵥ B *ᵥ l = l ⬝ᵥ B.diag + 2 * k := by
  have : ((l ⬝ᵥ B *ᵥ l - l ⬝ᵥ B.diag : ℤ) : ZMod 2) = 0 := by
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    have ad : ∀ x : ZMod 2, x + x = 0 := by decide
    have e : ∑ p : Fin g × Fin g, (if p.1 = p.2 then 0 else
        (l p.1 : ZMod 2) * (B p.1 p.2 * l p.2)) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p k e => k ?_) (by simp) (by simp)
      · by_cases q : p.1 = p.2
        · simp [q]
        · simp only [Prod.fst_swap, Prod.snd_swap, ite_eq_right q, ite_eq_right (Ne.symm q)]
          rw [b.apply p.1 p.2]
          convert ad _ using 2
          ring
      · exact ite_eq_left (congrArg Prod.snd e)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    simp only [dotProduct, mulVec, Int.cast_sub, Int.cast_sum, Int.cast_mul, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, sub_eq_iff_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j k => (ite_eq_right (Finset.ne_of_mem_erase k).symm).symm
    · rw [mul_left_comm, sq, mul_comm]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact ⟨k, by push_cast at e; linarith⟩

theorem siegel_add_symm_int (s : IsPeriodMatrix Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    IsPeriodMatrix (Ω + B.map Int.cast) := by
  refine ⟨s.1.add (b.map _), ?_⟩
  convert s.2 using 1
  ext i j
  simp

theorem riemannTheta_add_symm_int {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (z : Fin g → ℂ) :
    thetaSeries3 (Ω + B.map Int.cast) z = thetaSeries3 Ω (z + fun i => (B i i : ℂ) / 2) := by
  unfold thetaSeries3
  refine tsum_congr fun l => ?_
  obtain ⟨k, e⟩ := quadForm_eq_diag_add_even b l
  have e' : (fun i => (l i : ℂ)) ⬝ᵥ B.map Int.cast *ᵥ (fun i => (l i : ℂ)) =
      (fun i => (l i : ℂ)) ⬝ᵥ (2 • fun i => (B i i : ℂ) / 2) + 2 * k := by
    have := congrArg (Int.cast : ℤ → ℂ) e
    simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, diag_apply,
      Int.cast_ofNat] at this
    simp only [dotProduct, mulVec, map_apply, this, two_smul, Pi.add_apply, add_halves]
  rw [add_mulVec, dotProduct_add, dotProduct_add, e', smul_add, dotProduct_add, dotProduct_add,
    ← mul_one (expPiI (_ + (_ + _))), ← exp_pi_i_two_mul_int k, ← exp_pi_i_add]
  congr 1
  ring

theorem thetaChar_add_symm_int {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm)
    (a : RationalCoordinatePair (Fin g)) :
    theta7 (Ω + B.map Int.cast) (rationalToRealPair a) = expPiI ((-(a.1 ⬝ᵥ fun i =>
      (B i i : ℚ) / 2) : ℚ) : ℂ) *
      theta7 Ω (rationalToRealPair (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) := by
  have k : periodMap Ω (rationalToRealPair (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i =>
    (B i i : ℚ) / 2)) =
      periodMap (Ω + B.map Int.cast) (rationalToRealPair a) + fun i => (B i i : ℂ) / 2 := by
    funext i
    simp [periodMap, rationalToRealPair, complexifyVector, mulVec, dotProduct, add_mul,
      Finset.sum_add_distrib, add_assoc]
  unfold theta7
  rw [k, riemannTheta_add_symm_int b, ← mul_assoc, ← exp_pi_i_add, dotProduct_add]
  congr 2
  simp [rationalToRealPair, complexifyVector, dotProduct]

theorem thetaNull_symm_int_translate (d : 2 ∣ r) (z : r ≠ 0) (s : IsPeriodMatrix Ω)
    {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    IsPeriodMatrix (Ω + B.map Int.cast) ∧ ∃ M, IsThetaConeSymmetry M ∧
      thetaValueVector r (Ω + B.map Int.cast) = M (thetaValueVector r Ω) := by
  refine ⟨siegel_add_symm_int s b, ?_⟩
  obtain ⟨M, m, k⟩ := exists_symmetry_of_theta_transform d z (fun a : RationalCoordinatePair (Fin g) =>
    (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2))
    (fun a => -(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2))
    (fun a a' m => by
      simp only [mem_integerLattice_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      refine and_congr_right fun h => ?_
      have h' := isIntegerVector_intMatrix_mulVec B h
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, smul_add, ← mulVec_smul]
      exact ⟨isIntegerVector_add h', fun k => by simpa using isIntegerVector_sub k h'⟩)
    (mem_integerLattice_iff.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨B i i, by simp; ring⟩⟩)
    (fun a h => by
      obtain ⟨t, rfl⟩ := d
      choose u hu using (mem_integerLattice_iff.1 h).1
      refine ⟨-∑ i, t * u i * B i i, ?_⟩
      simp only [dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hu, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring)
    (fun Ω s => ⟨_, 1, siegel_add_symm_int s b, one_ne_zero, fun a => by
      rw [thetaChar_add_symm_int b, one_mul]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by rw [thetaChar_add_symm_int b, one_mul]).trans (one_smul _ _)⟩

theorem thetaNull_rescaled_transform_exists (d : 2 ∣ r) (z : r ≠ 0) (s : IsPeriodMatrix Ω)
    (i : Fin g) : ∃ (Ω' : _) (c : ℂ) (M : _), IsPeriodMatrix Ω' ∧ IsThetaConeSymmetry M ∧
    ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ thetaValueVector r Ω' = c • M (thetaValueVector r Ω) := by
  have e : ∀ a : RationalCoordinatePair (Fin g), rationalToRealPair (Function.update a.1 i (a.2 i),
    Function.update a.2 i (-a.1 i)) =
      (Function.update (rationalToRealPair a).1 i ((rationalToRealPair a).2 i),
        Function.update (rationalToRealPair a).2 i (-(rationalToRealPair a).1 i)) := by
    intro a
    ext j <;> by_cases q : j = i <;> simp [rationalToRealPair, q]
  obtain ⟨M, m, k⟩ := exists_symmetry_of_theta_transform d z (fun a : RationalCoordinatePair (Fin g) =>
    (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))) (fun _ => 0)
    (fun a a' m => by
      simp only [mem_integerLattice_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · simpa [q] using h2 i
        · simpa [q] using h1 j
        · obtain ⟨t, e⟩ := h1 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h2 j
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · obtain ⟨t, e⟩ := h2 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h1 j
        · simpa [q] using h1 i
        · simpa [q] using h2 j)
    (mem_integerLattice_iff.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => by
      obtain ⟨Ω', c, s', -, c0, k⟩ := exists_partial_theta_inversion s i
      exact ⟨Ω', c, s', c0, fun a => by simp [k, e, exp_pi_i_zero]⟩)
  obtain ⟨Ω', c, s', c1, c0, k'⟩ := exists_partial_theta_inversion s i
  exact ⟨Ω', c, M, s', m, c1, c0, k Ω Ω' c s fun a => by simp [k', e, exp_pi_i_zero]⟩

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end
