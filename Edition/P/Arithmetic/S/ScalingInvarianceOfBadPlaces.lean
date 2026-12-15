/- Reading edition
Proves that the bad-place condition and its logarithmic conductor are unchanged under
nonzero scaling and nonnegative, then assembles these into a homogeneous vanishing
statement for specialized points.
-/

import P.Arithmetic.H.HeightBoundReductionChain

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.BadPlaceScaling

section Point

variable {K F : Type} [Field K] [Field F]

theorem val_eq_map_of_mem (z : RationalPoint2 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

theorem mem_and_val_add (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_map_of_mem z hx, val_eq_map_of_mem z hy, val_eq_map_of_mem z (z.A.add_mem hx hy)]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem mem_and_val_mul (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_map_of_mem z hx, val_eq_map_of_mem z hy, val_eq_map_of_mem z (z.A.mul_mem hx hy)]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem val_one2 (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_eq_map_of_mem z z.A.one_mem]
  exact map_one z.φ

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem algebra_map_mem_of_val_eq (z : RationalPoint2 K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) (a : k) :
    algebraMap k K a ∈ z.A := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact z.A.zero_mem
  · by_contra h
    have hWitness := hk a
    simp only [RationalPoint2.val, h, ↓reduceDIte] at hWitness
    exact ha ((map_eq_zero_iff _ (algebraMap k F).injective).mp hWitness.symm)

theorem mem_and_val_aeval2 {σ : Type} (z : RationalPoint2 K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (x : σ → K) (hx : ∀ i, x i ∈ z.A) (P : MvPolynomial σ k) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval (fun i => z.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨algebra_map_mem_of_val_eq z hk a, hk a⟩
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hP.1 hQ.1, by rw [mem_and_val_add z hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨z.A.mul_mem hP.1 (hx i), by rw [mem_and_val_mul z hP.1 (hx i), hP.2]⟩

end Point

theorem aeval_smul_of_homogeneous8 {k σ S : Type} [Field k] [CommRing S] [Algebra k S] {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) (r : S) (x : σ → S) : aeval (r • x) P = r ^ n * aeval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y)
  {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem badPlace_smul_iff (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) (w : FinitePlace F) :
    Δ.IsExceptionalPlace (r • y) w ↔ Δ.IsExceptionalPlace y w := by
  have hw : 0 < w r := FinitePlace.pos_iff.mpr hr
  have key : ∀ j, (⨆ l, w (aeval (r • y) (Δ.eqn j l))) / (⨆ b, w ((r • y) b)) ^ Δ.deg j =
      (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j := by
    intro j
    have h1 : ∀ l, w (aeval (r • y) (Δ.eqn j l)) = w r ^ Δ.deg j * w (aeval y (Δ.eqn j l)) :=
        fun l => by
      rw [aeval_smul_of_homogeneous8 (Δ.homogeneous j l), map_mul, map_pow]
    have h2 : ∀ b, w ((r • y) b) = w r * w (y b) := fun b => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [h1, h2]
    rw [← Real.mul_iSup_of_nonneg (pow_nonneg hw.le _), ← Real.mul_iSup_of_nonneg hw.le, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hw.ne')]
  simp only [WeightedEquationSystem.IsExceptionalPlace, key]

theorem badLogConductor_smul (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) :
    Δ.exceptionalPlaceLogSum (r • y) = Δ.exceptionalPlaceLogSum y := by
  unfold WeightedEquationSystem.exceptionalPlaceLogSum
  congr 1
  funext w
  rw [badPlace_smul_iff Δ y hr w]

theorem badLogConductor_nonneg (y : Fin (Y.M + 1) → F) : 0 ≤ Δ.exceptionalPlaceLogSum y :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

end ArithmeticCore.ImportedLogarithmicSpecialAck.BadPlaceScaling

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open BadPlaceScaling

theorem vanishing_assembly : ProjectiveHeightTransferStep := by
  intro hap exists_generators k K _ _ _ _ Y Δ p m e τ f q c hFiberSum hq ε hε
  by_cases hc : c = 0
  · refine ⟨1, 0, isHomogeneous_one _ _, by simp, fun d => ⟨0, fun F _ _ _ _ y hy _ => ?_⟩⟩
    have h0 : (fun i => aeval y (q i)) = 0 :=
      funext fun i => hy.2 (q i) e (hq i).1 (by rw [(hq i).2, hc, zero_mul])
    rw [h0, Height.logHeight_zero, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (badLogConductor_nonneg Δ y)
  classical
  obtain ⟨G₀, hG₀⟩ := hap k K Y Δ p m τ f hFiberSum ε hε
  obtain ⟨G, g, hGPrime2, hGNe, hG⟩ := exists_generators k K Y (G₀ ∪ {c, c⁻¹} ∪ Finset.univ.image f)
  refine ⟨G, g, hGPrime2, hGNe, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d
  refine ⟨C, fun F _ _ _ hd y hy hYAlgOfSize => ?_⟩
  obtain ⟨z, hzBound3, hSizeBound18, hzx⟩ := hG F y hy hYAlgOfSize
  have hMemA : c ∈ z.A := hzBound3 c (by simp)
  have hInvMem15 : c⁻¹ ∈ z.A := hzBound3 _ (by simp)
  have hfA : ∀ i, f i ∈ z.A := fun i => hzBound3 _ (by simp)
  have hxA : ∀ i, Y.x i ∈ z.A := fun i => (hzx i).1
  set t := y 0
  have hYY : y = t • fun i => z.val (Y.x i) := funext fun i => (hzx i).2
  have hTNeZero : t ≠ 0 := by
    intro h0
    apply hy.1
    rw [hYY, h0, zero_smul]
  have hInput5 : z.val c ≠ 0 := by
    intro h
    have hWitness := mem_and_val_mul z hMemA hInvMem15
    rw [mul_inv_cancel₀ hc, val_one2, h, zero_mul] at hWitness
    exact one_ne_zero hWitness
  have hEvalY : (fun i => aeval y (q i)) = (t ^ e * z.val c) • fun i => z.val (f i) := by
    funext i
    rw [hYY, aeval_smul_of_homogeneous8 (hq i).1, ← (mem_and_val_aeval2 z hSizeBound18 Y.x hxA (q i)).2, (hq i).2,
      mem_and_val_mul z hMemA (hfA i), Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hEvalY, Height.logHeight_smul_eq_logHeight _ (mul_ne_zero (pow_ne_zero _ hTNeZero) hInput5), hYY,
    badLogConductor_smul Δ _ hTNeZero]
  exact hC F hd z (fun a ha => hzBound3 a (by simp [ha])) hSizeBound18

end ArithmeticCore.ImportedLogarithmicSpecialAck
