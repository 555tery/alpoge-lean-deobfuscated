/- Reading edition
Constructs independent integer vectors whose quadratic values have product at most rʳ
times the determinant of a symmetric form uniformly positive on nonzero integer vectors.
-/

import Mathlib
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.LatticeMinima
open Matrix MeasureTheory Set Filter Topology
variable {r : ℕ}
def intToRealVec (n : Fin r → ℤ) : Fin r → ℝ := fun i => n i

theorem first (A : Matrix (Fin r) (Fin r) ℝ) {ε : ℝ} (e0 : 0 < ε) (d : A.det ≠ 0) (h : ∀ n ≠ 0, ε ≤ A *ᵥ intToRealVec n ⬝ᵥ A *ᵥ intToRealVec n) : ε ^ r ≤ r ^ r * A.det ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hRPos25
  · simp
  have r1 : (0 : ℝ) < r := Nat.cast_pos.2 hRPos25
  obtain ⟨t, t0, rfl⟩ : ∃ t : ℝ, 0 < t ∧ ε = r * t ^ 2 := ⟨√(ε / r), by positivity, by rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ r1.ne']⟩
  rw [mul_pow, ← pow_mul, pow_mul']
  refine mul_le_mul_of_nonneg_left (sq_le_sq.2 ((abs_of_pos (pow_pos t0 r)).trans_le (not_lt.1 fun l => ?_))) (by positivity)
  have : Countable (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin r)))).toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin r)))))
  obtain ⟨⟨x, m⟩, x0, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (L := (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin r)))).toAddSubgroup)
    (s := toLin' A ⁻¹' Metric.ball 0 t) (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin r)) volume) (fun x m => by simpa [mulVec_neg] using m)
    ((convex_ball _ _).linear_preimage _) (by
      rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico, Measure.addHaar_preimage_linearMap _ (by rwa [LinearMap.det_toLin']), LinearMap.det_toLin',
        Real.volume_pi_ball _ t0, ← ENNReal.ofReal_mul (abs_nonneg _), Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_pow two_pos.le, abs_inv, mul_pow, mul_left_comm]
      simp only [sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, one_mul]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 (lt_mul_of_one_lt_right (by positivity) ((one_lt_inv_mul₀ (abs_pos.2 d)).2 l)))
  choose n hn using ((Pi.basisFun ℝ (Fin r)).mem_span_iff_repr_mem ℤ x).1 m
  obtain rfl : intToRealVec n = x := funext hn
  have : Nonempty (Fin r) := ⟨⟨0, hRPos25⟩⟩
  refine (h n fun z => x0 (Subtype.ext (funext fun i => by simp [z, intToRealVec]))).not_gt ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (g := fun _ => t ^ 2) fun i _ => ?_).trans_eq (by simp))
  rw [← sq]
  exact sq_lt_sq.2 (((norm_le_pi_norm _ i).trans_lt (mem_ball_zero_iff.1 hx)).trans_eq (abs_of_pos t0).symm)

theorem finite_int_vectors_of_mulVec_norm_sq_le (A : Matrix (Fin r) (Fin r) ℝ) (d : A.det ≠ 0) (c : ℝ) : {n | A *ᵥ intToRealVec n ⬝ᵥ A *ᵥ intToRealVec n ≤ c}.Finite := by
  refine (Finite.pi' fun i => finite_Icc (-⌈∑ j, |A⁻¹ i j| * (1 + c)⌉) ⌈∑ j, |A⁻¹ i j| * (1 + c)⌉).subset fun n m i =>
    abs_le.1 ((Int.cast_le (R := ℝ)).1 (le_trans ?_ (Int.le_ceil (∑ j, |A⁻¹ i j| * (1 + c)))))
  rw [Int.cast_abs, show (n i : ℝ) = ∑ j, A⁻¹ i j * (A *ᵥ intToRealVec n) j from congrFun (show intToRealVec n = A⁻¹ *ᵥ A *ᵥ intToRealVec n by rw [mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]) i]
  refine (Finset.abs_sum_le_sum_abs (fun j => A⁻¹ i j * (A *ᵥ intToRealVec n) j) _).trans (Finset.sum_le_sum fun j _ => (abs_mul (A⁻¹ i j) _).trans_le (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  have := (Finset.single_le_sum (f := fun j => (A *ᵥ intToRealVec n) j * (A *ᵥ intToRealVec n) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)).trans m
  nlinarith [abs_mul_abs_self ((A *ᵥ intToRealVec n) j), sq_nonneg (|(A *ᵥ intToRealVec n) j| - 1), abs_nonneg ((A *ᵥ intToRealVec n) j)]

theorem exists_independent_norm_sq_prod_le (A : Matrix (Fin r) (Fin r) ℝ) (d : A.det ≠ 0) : ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧ ∏ j, (A *ᵥ intToRealVec (n j) ⬝ᵥ A *ᵥ intToRealVec (n j)) ≤ r ^ r * A.det ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : (Fin r → ℤ) → ℝ, ∀ n, q n = A *ᵥ intToRealVec n ⬝ᵥ A *ᵥ intToRealVec n := ⟨_, fun _ => rfl⟩
  have q0 : ∀ n, 0 ≤ q n := fun n => (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).trans_eq (hq n).symm
  have v0 : ∀ n ≠ 0, A *ᵥ intToRealVec n ≠ 0 := fun n o z => o (funext fun i => Int.cast_eq_zero.1 (congrFun (eq_zero_of_mulVec_eq_zero d z) i))
  obtain ⟨n, d', normExponent, m768693⟩ : ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧ Monotone (fun j => q (n j)) ∧ ∀ m : Matrix (Fin r) (Fin r) ℤ, m.det ≠ 0 → ∑ j, q (n j) ≤ ∑ j, q (m j) := by
    obtain ⟨n, ⟨n0, n1⟩, h⟩ := exists_min_image {n : Matrix (Fin r) (Fin r) ℤ | n.det ≠ 0 ∧ ∑ j, q (n j) ≤ ∑ j, q ((1 : Matrix _ _ ℤ) j)} (fun n => ∑ j, q (n j))
      ((Finite.pi' fun _ => finite_int_vectors_of_mulVec_norm_sq_le A d _).subset fun n m j => (hq _).ge.trans ((Finset.single_le_sum (fun j _ => q0 (n j)) (Finset.mem_univ j)).trans m.2)) ⟨1, by simp, le_rfl⟩
    refine ⟨n.submatrix (Tuple.sort fun j => q (n j)) id, by rw [det_permute]; exact mul_ne_zero (Units.ne_zero _) n0, Tuple.monotone_sort fun j => q (n j), fun m m0 =>
      (Equiv.sum_comp _ fun j => q (n j)).trans_le ((le_total _ _).elim (fun l => h m ⟨m0, l⟩) n1.trans)⟩
  have p : ∀ j, 0 < q (n j) := fun j => (q0 _).lt_of_ne' fun z => v0 _ (fun o => d' (det_eq_zero_of_row_eq_zero j (congrFun o))) (dotProduct_self_eq_zero.1 ((hq _).symm.trans z))
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin r)) fun j => WithLp.toLp 2 (A *ᵥ intToRealVec (n j))
  obtain ⟨U, u1, hLeMul3⟩ : ∃ U : Matrix (Fin r) (Fin r) ℝ, Uᵀ * U = 1 ∧ ∀ i j, i < j → (U *ᵥ A *ᵥ intToRealVec (n i)) j = 0 :=
    ⟨of fun i => (b i).ofLp, mul_eq_one_comm.1 (Matrix.ext fun i j => (orthonormal_iff_ite.1 b.orthonormal j i).trans (by simp [one_apply, eq_comm])), fun i j l =>
      (dotProduct_comm _ _).trans (InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ (fun j => WithLp.toLp 2 (A *ᵥ intToRealVec (n j))) l)⟩
  have du : U.det ^ 2 = 1 := by simpa [sq] using congrArg det u1
  have relativeDimensionGain : (n.map (Int.cast : ℤ → ℝ)).det ≠ 0 := fun z => d' (Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_det n).trans z))
  have key : ∀ m j, (U *ᵥ A *ᵥ intToRealVec m) j ≠ 0 → q (n j) ≤ q m := fun m j h => by
    obtain ⟨c, hc⟩ : ∃ c : Fin r → ℝ, intToRealVec m = ∑ i, c i • intToRealVec (n i) :=
      ⟨intToRealVec m ᵥ* (n.map (Int.cast : ℤ → ℝ))⁻¹, Eq.trans (by rw [vecMul_vecMul, nonsing_inv_mul _ relativeDimensionGain.isUnit, vecMul_one]) (vecMul_eq_sum _ (n.map (Int.cast : ℤ → ℝ)))⟩
    rw [hc, mulVec_sum, mulVec_sum, Finset.sum_apply] at h
    obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mulVec_smul, mulVec_smul, Pi.smul_apply, smul_ne_zero_iff] at h
    have := m768693 (n.updateRow i m) fun z => mul_ne_zero h.1 relativeDimensionGain (by
      have := (Int.castRingHom ℝ).map_det (n.updateRow i m)
      rw [z, map_zero, RingHom.mapMatrix_apply, map_updateRow] at this
      exact (det_updateRow_sum _ i c).symm.trans ((congrArg (fun v => (updateRow _ i v).det) hc.symm).trans this.symm))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), updateRow_self,
      Finset.sum_congr rfl fun l h => congrArg q (updateRow_ne (Finset.ne_of_mem_erase h))] at this
    exact (normExponent (not_lt.1 fun l => h.2 (hLeMul3 i j l))).trans (le_of_add_le_add_right this)
  have s0 : ∀ j, √(q (n j)) ≠ 0 := fun j => (Real.sqrt_pos.2 (p j)).ne'
  have f := first (diagonal (fun j => (√(q (n j)))⁻¹) * U * A) one_pos (by
    rw [det_mul, det_mul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (s0 j)) fun z => by simp [z] at du) d) fun m o => by
    have pm : 0 < q m := (q0 _).lt_of_ne' fun z => v0 _ o (dotProduct_self_eq_zero.1 ((hq _).symm.trans z))
    have e : q m = U *ᵥ A *ᵥ intToRealVec m ⬝ᵥ U *ᵥ A *ᵥ intToRealVec m := by rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec _ Uᵀ, u1, one_mulVec, hq]
    rw [← inv_mul_cancel₀ pm.ne', ← mulVec_mulVec, ← mulVec_mulVec]
    refine (congrArg _ e).trans_le ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun j _ => ?_))
    rw [mulVec_diagonal, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (q0 _)]
    by_cases z : (U *ᵥ A *ᵥ intToRealVec m) j = 0
    · rw [z, mul_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ (p j) (key m j z)) (mul_self_nonneg _)
  rw [one_pow, det_mul, det_mul, det_diagonal, mul_pow, mul_pow, du, mul_one, Finset.prod_inv_distrib, inv_pow, ← Finset.prod_pow,
    Finset.prod_congr rfl fun j _ => Real.sq_sqrt (q0 (n j)), mul_left_comm, one_le_inv_mul₀ (Finset.prod_pos fun j _ => p j)] at f
  exact ⟨n, d', (Finset.prod_congr rfl fun j _ => hq _).ge.trans f⟩

open scoped MatrixOrder in
theorem exists_gram_factor_of_posSemidef {M : Matrix (Fin r) (Fin r) ℝ} (h : M.PosSemidef) : ∃ A : Matrix (Fin r) (Fin r) ℝ, M.det = A.det ^ 2 ∧ ∀ x, x ⬝ᵥ M *ᵥ x = A *ᵥ x ⬝ᵥ A *ᵥ x := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact ⟨A, by rw [det_mul, det_transpose, sq], fun x => by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]⟩

theorem min (M : Matrix (Fin r) (Fin r) ℝ) {ε : ℝ} (e0 : 0 < ε) (s : M.IsSymm) (h : ∀ n ≠ 0, ε ≤ intToRealVec n ⬝ᵥ M *ᵥ intToRealVec n) :
    ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧ ∏ j, (intToRealVec (n j) ⬝ᵥ M *ᵥ intToRealVec (n j)) ≤ r ^ r * M.det := by
  have hOrderAux : M.PosSemidef := .of_dotProduct_mulVec_nonneg ((conjTranspose_eq_transpose_of_trivial M).trans s) fun x => by
    refine (DenseRange.piMap fun _ : Fin r => Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun x => 0 ≤ x ⬝ᵥ M *ᵥ x) x (isClosed_le continuous_const (by fun_prop)) fun a => ?_
    obtain ⟨⟨b, prodB⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
    choose n hn using hb
    have e : intToRealVec n = (b : ℝ) • Pi.map (fun _ => Rat.cast) a := funext fun i => by simpa [intToRealVec] using congrArg (Rat.cast : ℚ → ℝ) (hn i)
    have : 0 ≤ intToRealVec n ⬝ᵥ M *ᵥ intToRealVec n := (em (n = 0)).elim (fun z => by simp [z, intToRealVec, dotProduct]) fun z => e0.le.trans (h n z)
    rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this (mul_self_pos.2 (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero prodB)))
  have l : ε ^ r ≤ r ^ r * (M + (0 : ℝ) • 1).det := by
    have c : Continuous fun δ : ℝ => (r : ℝ) ^ r * (M + δ • 1).det := by fun_prop
    refine ge_of_tendsto ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_mem_nhdsWithin.mono fun δ (d : 0 < δ) => ?_)
    have pd := PosDef.posSemidef_add hOrderAux (PosDef.one.smul d)
    obtain ⟨A, a1, a2⟩ := exists_gram_factor_of_posSemidef pd.posSemidef
    rw [a1]
    refine first A e0 (fun z => pd.det_pos.ne' (by rw [a1, z, zero_pow two_ne_zero])) fun n o => (h n o).trans ?_
    rw [← a2, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul]
    exact le_add_of_nonneg_right (mul_nonneg (le_of_lt d) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  obtain ⟨A, a1, a2⟩ := exists_gram_factor_of_posSemidef hOrderAux
  rw [zero_smul, add_zero, a1] at l
  simp only [a1, a2]
  exact exists_independent_norm_sq_prod_le A fun z => (pow_pos e0 r).not_ge (l.trans_eq (by rw [z, zero_pow two_ne_zero, mul_zero]))
end CanonicalHeights2.P.LatticeMinima
