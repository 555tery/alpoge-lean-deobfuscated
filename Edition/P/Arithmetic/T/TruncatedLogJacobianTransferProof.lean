/- Reading edition
Proves the truncated log Jacobian transfer statement using valuation ring homomorphism
rules, multiplicativity of place norms, and divisibility monotonicity of factorial bounds.
-/

module
public import P.Arithmetic.T.TruncatedLogJacobianShiftBound
public import P.Arithmetic.S.ShiftedJacobianSizeBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2
open TruncatedLogJacobianTransfer


section Value
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private theorem val_eq_map_of_mem {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold RationalPoint2.val
  simp only [ha, ↓reduceDIte]

private theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_map_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_add_of_mem3 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [val_eq_map_of_mem z ha, val_eq_map_of_mem z hc, val_eq_map_of_mem z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_mul_of_mem6 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_map_of_mem z ha, val_eq_map_of_mem z hc, val_eq_map_of_mem z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_map_of_mem z z.A.one_mem]
  exact map_one z.φ

private theorem val_prod_of_mem2 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, val_eq_map_of_mem z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (val_eq_map_of_mem z (hf i)).symm

end Value

section Norms
variable (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F)
include hL

private theorem norm_prod2 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem bound_le_bound_of_dvd {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

end Norms

private theorem factorial_pow_dvd_factorial_mul3 (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem log_jacobian_mul_prod_eq (P : Pair) (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    P.logJacobian2 u * ∏ i, u i = jacobianDet4 P.shiftDerivation u := by
  have h : (Matrix.of fun i j => P.shiftDerivation j (u i)) = Matrix.of fun i j => u i * (P.shiftDerivation j (u i) / u i) := by
    ext i j
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_column u (Matrix.of fun i j => P.shiftDerivation j (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [jacobianDet4, h, h', Pair.logJacobian2, mul_comm]

theorem truncated_log_jacobian_transfer_holds : TruncatedLogJacobianTransfer := by
  intro hL G G' hG hS hT g P T s t b hP hD hs ht hb hO F _ _ z w hz hBounded3
  obtain ⟨hFBound2, hF2, hsum, hbs, htSpec, hFormula⟩ := algOfSize_shift_bounds hG hS hP hD hs ht hb
  set g₁ := G^[3] g
  have hgLeG1 : g ≤ g₁ := hG.1.le_growth_iterate 3 g
  have hGg1Le : G g₁ ≤ G' g := by omega
  have hgen : ContainsAlgebraicElementsOfSize (G g₁) (independentParameterFieldOfPair P T hP.2.1).y z := fun f hf =>
    hz f ((show AlgOfSize2 (G g₁) (P.x ∘ T) f from hf).elim fun H hH =>
      ⟨H, hH.1, ⟨hH.2.1.1.trans hGg1Le, hH.2.1.2.trans (Nat.pow_le_pow_right (by norm_num) hGg1Le)⟩, hH.2.2⟩)
  have hNormBound26 : ∀ j, w.norm (z.val (t j)) ≤ w.bound (factorialPNat g₁) := fun j =>
    (hBounded3 j).trans (bound_le_bound_of_dvd hL w (by simpa [factorialPNat] using Nat.factorial_dvd_factorial hgLeG1))
  obtain ⟨I, hI⟩ := hT (independentParameterFieldOfPair P T hP.2.1) g₁ (Fin s) (Fin P.n → Fin s) t _ hFBound2 hF2 hO F z w hgen hNormBound26
  set J := jacobianDet4 P.shiftDerivation (t ∘ I) with hIndexJ
  set y : Fin P.n → F := fun i => z.val (t (I i))
  have hLamBound2 := (hL F).1 w
  have hLogTwo3 := (hL F).2.1 w
  have hScaleEq : b ∈ z.A := hz b hbs
  have htA : ∀ j, t j ∈ z.A := fun j => hz _ (htSpec j)
  have hExists5 : J ∈ z.A := hz _ (hFormula I ∅).2.1
  have hNotMem2 : 1 ≤ w.bound (factorialPNat (G g₁)) * w.norm (z.val b * z.val J) := by
    rw [← val_mul_of_mem6 z hScaleEq hExists5]
    exact hI
  have hValMulNe : z.val b * z.val J ≠ 0 := fun h0 => by
    rw [h0, ((hLamBound2 0 0).2.2.2.1).2 rfl, mul_zero] at hNotMem2
    exact absurd hNotMem2 (by norm_num)
  have hzJ : z.val J ≠ 0 := right_ne_zero_of_mul hValMulNe
  have hJNonneg : J ≠ 0 := fun h0 => hzJ (by rw [h0, val_zero2])
  have hPos12 : ∀ i, t (I i) ≠ 0 := fun i h0 => hJNonneg (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  have hLogA : P.logJacobian2 (t ∘ I) ∈ z.A := by
    have h := (hFormula I ∅).2.2
    have he : shift t I ∅ = t ∘ I := funext fun i => by simp [shift]
    rw [he] at h
    exact hz _ h
  have hy0 : ∀ i, y i ≠ 0 := by
    have hProdBound : z.val J = z.val (P.logJacobian2 (t ∘ I)) * ∏ i, y i := by
      have hpAux2 : (∏ i, (t ∘ I) i) ∈ z.A := z.A.prod_mem fun i _ => htA (I i)
      rw [hIndexJ, ← log_jacobian_mul_prod_eq P (t ∘ I) hPos12, val_mul_of_mem6 z hLogA hpAux2,
        val_prod_of_mem2 z (t ∘ I) fun i => htA _]
      rfl
    have h := hzJ
    rw [hProdBound] at h
    exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  obtain ⟨S, hS1, hS2⟩ := exists_shift_weighted_dist_le hL w y (z.val J) (z.val b) (factorialPNat g) (factorialPNat (G g₁))
    (fun i => hBounded3 (I i)) hy0 hNotMem2
  set u := shift t I S with hu
  have hUAux : ∀ i, u i ∈ z.A := fun i => hz _ ((hFormula I S).1 i)
  have hVal2 : ∀ i, z.val (u i) = if i ∈ S then 1 + y i else y i := by
    intro i
    simp only [hu, shift]
    split_ifs
    · rw [val_add_of_mem3 z z.A.one_mem (htA _), val_one2]
    · rfl
  have hu0 : ∀ i, u i ≠ 0 := by
    intro i h0
    have h := hVal2 i
    rw [h0, val_zero2] at h
    split_ifs at h with hi
    · exact hS1 i hi h.symm
    · exact hy0 i h.symm
  have hJac : jacobianDet4 P.shiftDerivation u = J := by
    rw [hIndexJ, jacobianDet4, jacobianDet4]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hu, shift, Function.comp_apply]
    split_ifs <;> simp
  have hAux : P.logJacobian2 u * ∏ i, u i = J := (log_jacobian_mul_prod_eq P u hu0).trans hJac
  have hLogNonneg : P.logJacobian2 u ≠ 0 := fun h0 => hJNonneg (by rw [← hAux, h0, zero_mul])
  have hAEstimate3 : P.logJacobian2 u ∈ z.A := hz _ (hFormula I S).2.2
  have hzu : ∏ i, z.val (u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [hVal2 i]
    split_ifs with hi
    · exact hS1 i hi
    · exact hy0 i
  have hLogJac : z.val (P.logJacobian2 u) = z.val J / ∏ i, z.val (u i) := by
    rw [eq_div_iff hzu, ← val_prod_of_mem2 z _ hUAux, ← val_mul_of_mem6 z hAEstimate3 (z.A.prod_mem fun i _ => hUAux i), hAux]
  have hnorm : w.norm (z.val (P.logJacobian2 u)) =
      w.norm (z.val J) / ∏ i, w.norm (if i ∈ S then 1 + y i else y i) := by
    rw [hLogJac, div_eq_mul_inv, (hLamBound2 _ _).1, (hLamBound2 _ 0).2.1, norm_prod2 hL w, ← div_eq_mul_inv]
    simp only [hVal2]
  have hLocalTerm : nonUnitLogNorm w (z.val ∘ u) = nonUnitLogNorm w fun i => if i ∈ S then 1 + y i else y i := by
    congr 1
    exact funext hVal2
  have hdvd : ((factorialPNat g ^ (P.n + 1) * factorialPNat (G g₁) : ℕ+) : ℕ) ∣ (factorialPNat (G' g) : ℕ) := by
    rw [PNat.mul_coe, PNat.pow_coe]
    simp only [factorialPNat, PNat.mk_coe]
    refine (mul_dvd_mul_right (factorial_pow_dvd_factorial_mul3 g (P.n + 1)) _).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
    linarith
  have hB : Real.log (w.bound (factorialPNat g ^ (P.n + 1) * factorialPNat (G g₁))) ≤
      Real.log (w.bound (factorialPNat (G' g))) :=
    Real.log_le_log (zero_lt_one.trans_le (hLogTwo3 _ 1).1) (bound_le_bound_of_dvd hL w hdvd)
  refine ⟨u, (hFormula I S).1, hLogNonneg, ?_⟩
  rw [hnorm, hLocalTerm]
  linarith

end ArithmeticCore.Complete2
