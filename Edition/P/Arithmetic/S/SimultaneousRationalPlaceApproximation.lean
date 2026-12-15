/- Reading edition
Combines determinant, residue, box, and Jacobian estimates to obtain a common nonzero
rational multiplier and place-dependent rational corrections satisfying simultaneous local
bounds.
-/

import P.Arithmetic.R.RationalDenominatorPlaceBounds
import P.Arithmetic.L.LogJacobianAlgebraicSizeEstimates

noncomputable section

namespace ArithmeticCore.TangentBounds.LocalRowLiftBound

open StatementData Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor)
open Fintype (card)

theorem exists_rational_scale_and_local_corrections {G G' : ℕ → ℕ} (hS : BlockRowDetFormula) (hP : AbcCriteria.stages2.ProductFormulaProperties) (hL : Lift G G') (hSizeAux5 : Size2.BoxEstimates G)
    (hV : PlaceResidueProperties G) (hC : ChartLiftStatement G) (X : GaussianRayAgreement) (A : AbsoluteFrame X) (Φ : Finset X.K) (g : ℕ) (J : ℝ)
    (hR : X.Admissible4 g (G' g) J) (hΦ : X.RepresentsWithOpposite g Φ) (k : Fin X.m) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
      placeNorm w (t * X.row A.shiftDerivation f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w := by
  classical
  have hG : Good G := hL.1
  have hAtomCount2 : Sized2 g X.toDerivationFrame X.y X.c X.w := hR.1
  have hy : AlgebraicIndependent ℚ X.y := hAtomCount2.indep
  have hClosed4 := hAtomCount2.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hClosed4
  have hms : X.m + X.s ≤ g := by omega
  have hγ : card X.γ ≤ g := by omega
  have hMAux8 := hSizeAux5.1
  have hResult2 := hSizeAux5.2.1
  have hDerivationAux := hSizeAux5.2.2.2.2.2.2.2.1
  have hDSpec : X.D = fun a => A.shiftDerivation (Fin.natAdd X.m a) := funext fun a => (A.vertical a).symm
  have hΦs : ∀ f ∈ Φ, AlgOfSize2 (g + 2) X.y f := fun f hf => HeightBoundAssembly.alg_of_size_mono2 (hΦ.1.2 f hf) (by omega)
  have hcs : ∀ i, AlgOfSize2 (g + 2) X.y (X.c (X.j i)) := fun i =>
    HeightBoundAssembly.alg_of_size_mono2 (Compatibility.TowerPlaceSumComparison.alg_of_size_parameter X.y (Sum.inl i)) (by omega)
  have hfr : ∀ f ∈ Φ, ∀ I : Fin X.s → Φ, ∀ i, AlgOfSize2 (g + 2) X.y (eventual_base_mem X k f (Subtype.val ∘ I) i) := by
    intro f hf I i
    refine Fin.addCases (motive := fun i => AlgOfSize2 (g + 2) X.y (eventual_base_mem X k f (Subtype.val ∘ I) i))
      (fun i => ?_) (fun b => ?_) i
    · by_cases h : i = k
      · rw [h, updated_append_at_replaced]
        exact hΦs f hf
      · rw [updated_append_at_other h]
        exact hcs i
    · rw [updated_append_at_tail]
      exact hΦs _ (I b).2
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = G (G (G (g + 2))) + (X.m + X.s) + card ((Fin X.s → Φ) × Φ) := ⟨_, rfl⟩
  have hCardFormula : card ((Fin X.s → Φ) × Φ) = Φ.card ^ X.s * Φ.card := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have h6 : g₁ ≤ G^[6] g := by
    rw [hg₁, hCardFormula]
    exact jacobian_size_le_sixth_iterate hG hΦ.1.1 (by omega) hms
  have h3g : g + 2 ≤ G (G (G (g + 2))) := hG.le_growth_iterate 3 (g + 2)
  have h7 : G g₁ ≤ G^[7] g := hG.growth_le_step h6
  have hAuxBound : G (G g₁) ≤ G^[8] g := hG.growth_le_step h7
  have hg1LeG : g₁ < G g₁ := hG.lowerTail g₁
  have hGLePow : G g₁ < G (G g₁) := hG.lowerTail (G g₁)
  have hRSpec13 : X.Admissible4 (G g₁) (G (G g₁)) J :=
    HeightBoundAssembly.GaussianRayAgreement.locally_realizable_mono2 X hR (by omega) (hL.le hAuxBound (by norm_num))
  have hVSpec11 := (hV X (G g₁) J).2 hRSpec13
  have hmem : ∀ x, AlgOfSize2 (G g₁) X.y x → x ∈ X.z.A := fun x hx =>
    hRSpec13.2.2.2 x (HeightBoundAssembly.alg_of_size_mono2 hx hGLePow.le)
  have hInd2 : ∀ x, AlgOfSize2 (G (G (G (g + 2)))) X.y x → AlgOfSize2 (G g₁) X.y x := fun x hx =>
    HeightBoundAssembly.alg_of_size_mono2 hx (by omega)
  have hTwoLe2 : G (G (g + 2)) ≤ G (G (G (g + 2))) := (hG.lowerTail _).le
  have hEntryBound : ∀ r {x : X.K}, AlgOfSize2 (g + 2) X.y x → A.shiftDerivation r x / x ∈ X.z.A := fun r x hx =>
    hmem _ (hInd2 _ (HeightBoundAssembly.alg_of_size_mono2 (alg_of_size_log_derivative2 A hMAux8 hDerivationAux hy hms r hx) hTwoLe2))
  have hDivMem2 : ∀ a {x : X.K}, AlgOfSize2 (g + 2) X.y x → X.D a x / x ∈ X.z.A := fun a x hx => by
    rw [← A.vertical a]
    exact hEntryBound _ hx
  let B := {p : (Fin X.s → Φ) × Φ // logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k p.2 (Subtype.val ∘ p.1)) ≠ 0}
  let u : B → Fin (X.m + X.s) → X.K := fun p => eventual_base_mem X k p.1.2 (Subtype.val ∘ p.1.1)
  have hB : card B ≤ card ((Fin X.s → Φ) × Φ) := Fintype.card_subtype_le _
  have hlj : ∀ p : B, AlgOfSize2 g₁ X.y (logJacobianDet (⇑A.shiftDerivation) (u p)) := fun p =>
    HeightBoundAssembly.alg_of_size_mono2 (alg_of_size_shift_derivation_determinant A hG hMAux8 hDerivationAux hResult2 hy hms (fun r => r) (u p)
      (by simp only [Fintype.card_fin]; exact hms) (hfr _ p.1.2.2 p.1.1)) (by omega)
  obtain ⟨ψ, S, 𝒢, hFew, hSSub2, hContract, hz⟩ := hC g₁ X.toDerivationFrame (Fin X.m ⊕ Fin X.s) X.γ X.ι X.y X.c X.w
    (HeightBoundAssembly.GaussianRayAgreement.size_mono24 X hR.1 (by omega)) X.K A.fgTop (RingHom.id X.K) (X.m + X.s) A.shiftDerivation X.T rfl B u
    (by omega) (fun p i => HeightBoundAssembly.alg_of_size_mono2 (hfr _ p.1.2.2 p.1.1 i) (by omega)) fun p => ⟨p.2, hlj p⟩
  obtain ⟨hψ, hBounded3⟩ := hz ℚ X.z fun f hf => hmem f (hFew.2 f hf)
  have hVal2 : ∀ x, AlgOfSize2 (G g₁) X.y x → x ≠ 0 → X.z.val x ≠ 0 := fun x hx h0 => (hVSpec11 x hx).1 h0
  have hcBound3 : ∀ i, AlgOfSize2 (G g₁) X.y (X.c (X.j i)) := fun i => hInd2 _ (HeightBoundAssembly.alg_of_size_mono2 (hcs i) h3g)
  have hcSpec : ∀ i, X.z.val (X.c (X.j i)) ≠ 0 := fun i => hVal2 _ (hcBound3 i) (hy.ne_zero (Sum.inl i))
  have hci : ∀ i, X.z.val (X.c (X.j i))⁻¹ ≠ 0 := fun i => by
    rw [(HeightBoundAssembly.val_inv_properties X.z X.isLocal (hmem _ (hcBound3 i)) (hcSpec i)).2]
    exact inv_ne_zero (hcSpec i)
  obtain ⟨isChartPlace, hNatDegEq⟩ : ∃ x : ℚ, x = ∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨Lower2, hSumBound7⟩ : ∃ x : ℚ, x = ∏ a ∈ S, ((X.z.val a).den : ℚ) := ⟨_, rfl⟩
  have hProdNeZero2 : isChartPlace ≠ 0 := by
    rw [hNatDegEq]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  have hLowerPos2 : Lower2 ≠ 0 := by
    rw [hSumBound7]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (X.z.val a).den_nz
  obtain ⟨t, htDef2⟩ : ∃ x : ℚ, x = X.z.val ψ * isChartPlace * Lower2 := ⟨_, rfl⟩
  have hOneLe30 : 1 ≤ G' g := hL.le (i := 1) (show 1 ≤ G^[1] g from Nat.one_le_of_lt (hG.lowerTail g)) (by norm_num)
  have hP0 : (0 : ℝ) < G' g := by exact_mod_cast hOneLe30
  have hPJ : (G' g : ℝ) ≤ J := hR.2.2.1.1
  have hRatioNonneg11 : 0 ≤ J / G' g := div_nonneg (hP0.le.trans hPJ) hP0.le
  have hCoeffBound3 : ∀ c : X.γ, ht (X.z.val (X.c c)) ≤ J / G' g := fun c => by
    rw [le_div_iff₀ hP0, mul_comm]
    exact hR.2.2.1.2 c
  have hSumLe3 : ∑ c, ht (X.z.val (X.c c)) ≤ g * (J / G' g) := by
    calc ∑ c, ht (X.z.val (X.c c)) ≤ ∑ _c : X.γ, J / G' g := Finset.sum_le_sum fun c _ => hCoeffBound3 c
      _ = card X.γ * (J / G' g) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (J / G' g) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) hRatioNonneg11
  have hCardS : S.card ≤ G g₁ := (Finset.card_le_card hContract).trans hFew.1
  have hσ : ∑ a ∈ S, ht (X.z.val a) ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) := by
    have hS1 : ∀ a ∈ S, ht (X.z.val a) ≤ G (G g₁) * (1 + g * (J / G' g)) := fun a haS =>
      ((hVSpec11 a (hFew.2 a (hContract haS))).2.2 (hSSub2 a haS)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc ∑ a ∈ S, ht (X.z.val a) ≤ ∑ _a ∈ S, G (G g₁) * (1 + g * (J / G' g)) := Finset.sum_le_sum hS1
      _ = S.card * (G (G g₁) * (1 + g * (J / G' g))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCardS)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hRatioNonneg11)))
  have hgBound6 : g + 1 ≤ G^[8] g := (by omega : g + 1 ≤ g + 8).trans (hG.add_le_iterate 8 g)
  have hQAux6 : (g + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by
    have hSeven := hG.up h7 (show 7 ≤ 8 by norm_num)
    have hScaleEstimate2 := hG.val_prod_le_add hSeven hAuxBound
    have hEntry2 := hG.val_prod_le_add hScaleEstimate2 (hG.up hgBound6 (show 8 ≤ 8 + 1 by norm_num))
    have hPowEq := hG.val_add_le (hG.up hSeven (show 8 ≤ 8 + 1 + 1 by norm_num)) hEntry2
    have hBlockUpperRight := hG.val_prod_le_add (hG.up hgBound6 (show 8 ≤ 8 + 1 + 1 + 1 by norm_num)) hPowEq
    exact hL.le hBlockUpperRight (by norm_num)
  have hQ : ((g : ℝ) + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by exact_mod_cast hQAux6
  have hinfty : (G g₁ : ℝ) * Real.exp (∑ a ∈ S, ht (X.z.val a)) ≤ Real.exp (J / (g + 1)) :=
    mul_exp_le_exp_div (G g₁) (G (G g₁)) g (G' g) J _ (by omega) hP0 hPJ hσ hQ
  refine ⟨t, by rw [htDef2]; exact mul_ne_zero (mul_ne_zero hψ hProdNeZero2) hLowerPos2, fun w => ?_⟩
  haveI : Nonempty (Fin X.s → Φ) := ⟨fun b => ⟨X.T b, (hΦ.2.2 b).1⟩⟩
  obtain ⟨PolynomialImageBound, hIm⟩ := Finite.exists_max fun I : Fin X.s → Φ => placeNorm w (X.z.val (logJacobianDet X.D (Subtype.val ∘ I)))
  obtain ⟨I, hI⟩ : ∃ I : Fin X.s → X.K, I = Subtype.val ∘ PolynomialImageBound := ⟨_, rfl⟩
  have hIs : ∀ b, AlgOfSize2 (g + 2) X.y (I b) := fun b => by
    rw [hI]
    exact hΦs _ (PolynomialImageBound b).2
  have hPosVal : X.z.val (logJacobianDet X.D I) = (verticalLogJacobianMatrix X I).det := val_vertical_logJacobian_eq_det fun a b => hDivMem2 a (hIs b)
  have hT0 : X.z.val (logJacobianDet X.D X.T) ≠ 0 := by
    refine hVal2 _ ?_ (vertical_logJacobian_T_ne_zero fun b => hΦ.2.1 _ (hΦ.2.2 b).1)
    rw [hDSpec]
    exact hInd2 _ (alg_of_size_shift_derivation_determinant A hG hMAux8 hDerivationAux hResult2 hy hms (Fin.natAdd X.m) X.T
      (by simp only [Fintype.card_fin]; omega) fun b => hΦs _ (hΦ.2.2 b).1)
  have hJNonneg : X.z.val (logJacobianDet X.D I) ≠ 0 := by
    intro h0
    have h1 : placeNorm w (X.z.val (logJacobianDet X.D X.T)) ≤ placeNorm w (X.z.val (logJacobianDet X.D I)) := by
      rw [hI]
      exact hIm fun b => ⟨X.T b, (hΦ.2.2 b).1⟩
    have h2 : 0 < placeNorm w (X.z.val (logJacobianDet X.D X.T)) := by
      rw [← hP.1]
      exact (stageFactor w).pos hT0
    have h3 : placeNorm w (0 : ℚ) = 0 := by
      rw [← hP.1]
      exact map_zero _
    rw [h0, h3] at h1
    linarith
  have hDetAux4 : IsUnit (verticalLogJacobianMatrix X I).det := isUnit_iff_ne_zero.2 (by rw [← hPosVal]; exact hJNonneg)
  obtain ⟨rk, hrk⟩ : ∃ v : Fin X.s → ℚ, v = fun b => X.row A.shiftDerivation (I b) (Fin.castAdd X.s k) := ⟨_, rfl⟩
  obtain ⟨c₀, hc0Def2⟩ : ∃ v : Fin X.s → ℚ, v = -(rk ᵥ* (verticalLogJacobianMatrix X I)⁻¹) := ⟨_, rfl⟩
  have hWitness : c₀ ᵥ* verticalLogJacobianMatrix X I = -rk := by
    rw [hc0Def2, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hDetAux4, Matrix.vecMul_one]
  have hc₀ : ∀ b, X.row A.shiftDerivation (I b) (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D (I b) a = 0 := by
    intro b
    have h := congrFun hWitness b
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, verticalLogJacobianMatrix, Matrix.of_apply, hrk] at h
    linarith
  refine ⟨fun a => t * c₀ a, fun f hf => ?_⟩
  obtain ⟨secondDifference, hLeftInv3⟩ : ∃ x : ℚ, x = X.row A.shiftDerivation f (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D f a :=
    ⟨_, rfl⟩
  have hExp : t * X.row A.shiftDerivation f (Fin.castAdd X.s k) + ∑ a, t * c₀ a * X.row X.D f a = t * secondDifference := by
    rw [hLeftInv3, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  beta_reduce
  rw [hExp, ← hP.1]
  have hFamily5 : ∀ i, AlgOfSize2 (g + 2) X.y (eventual_base_mem X k f I i) := by
    rw [hI]
    exact hfr f hf PolynomialImageBound
  have hvProp : X.z.val (logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f I)) = isChartPlace * X.z.val (logJacobianDet X.D I) * secondDifference := by
    rw [val_logJacobian_eq_det A fun r i => hEntryBound r (hFamily5 i), det_updated_append_factorization A hS k f I c₀ hc₀, hPosVal, ← hLeftInv3, ← hNatDegEq]
  have hpos : 0 < stageFactor w (X.z.val (logJacobianDet X.D I)) := (stageFactor w).pos hJNonneg
  by_cases hB0 : logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f I) = 0
  · have h0 : secondDifference = 0 := by
      rw [hB0, HeightBoundAssembly.val_zero2] at hvProp
      rcases mul_eq_zero.1 hvProp.symm with h | h
      · exact absurd h (mul_ne_zero hProdNeZero2 hJNonneg)
      · exact h
    rw [h0, mul_zero, map_zero]
    exact bound_nonneg4 _ w
  have hBI : logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound)) ≠ 0 := by
    rw [← hI]
    exact hB0
  let p : B := ⟨(PolynomialImageBound, ⟨f, hf⟩), hBI⟩
  obtain ⟨expo, hmw⟩ : ∃ x : ℝ, x = ∏ a ∈ S, max 1 (placeNorm w (X.z.val a)) := ⟨_, rfl⟩
  have hBase4 : ∀ T : Finset X.K, 1 ≤ ∏ a ∈ T, max 1 (placeNorm w (X.z.val a)) := fun T =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun x _ => le_max_left _ _
  have hm1 : 1 ≤ expo := by
    rw [hmw]
    exact hBase4 S
  have ha : ∀ a ∈ S, stageFactor w (X.z.val a) ≤ expo := by
    intro a haS
    rw [hP.1, hmw, ← Finset.mul_prod_erase S (fun x => max 1 (placeNorm w (X.z.val x))) haS]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (hBase4 _))
  obtain ⟨e, he0, hinf, hnon⟩ := hBounded3 (stageFactor w) expo hm1 ha p
  have heSpec3 : X.z.val (logJacobianDet X.D (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound) ∘ e)) ≠ 0 := he0
  have hArchBound : stageFactor w (X.z.val ψ * X.z.val (logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound)))) ≤
      G g₁ * expo * stageFactor w (X.z.val (logJacobianDet X.D (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound) ∘ e))) := hinf
  have hNonarchProdLeOne : IsNonarchimedean (stageFactor w) →
      stageFactor w (X.z.val ψ * X.z.val (logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound)))) ≤
        expo * stageFactor w (X.z.val (logJacobianDet X.D (eventual_base_mem X k f (Subtype.val ∘ PolynomialImageBound) ∘ e))) := hnon
  rw [← hI] at heSpec3 hArchBound hNonarchProdLeOne
  have hcol : ∀ b, ∃ q : Φ, eventual_base_mem X k f I (e b) = q := by
    intro b
    refine Fin.addCases (motive := fun i => e b = i → ∃ q : Φ, eventual_base_mem X k f I i = q)
      (fun i hi => ?_) (fun b' _ => ⟨PolynomialImageBound b', by rw [updated_append_at_tail, hI]; rfl⟩) (e b) rfl
    by_cases hik : i = k
    · rw [hik]
      exact ⟨⟨f, hf⟩, updated_append_at_replaced k f I⟩
    · refine (heSpec3 ?_).elim
      rw [vertical_logJacobian_eq_zero_of_base A (eventual_base_mem X k f I ∘ e) b i (by rw [Function.comp_apply, hi, updated_append_at_other hik]),
        HeightBoundAssembly.val_zero2]
  choose I' hI' using hcol
  have hcomp : eventual_base_mem X k f I ∘ e = Subtype.val ∘ I' := funext fun b => hI' b
  have hJ' : stageFactor w (X.z.val (logJacobianDet X.D (eventual_base_mem X k f I ∘ e))) ≤ stageFactor w (X.z.val (logJacobianDet X.D I)) := by
    rw [hcomp, hP.1, hP.1, hI]
    exact hIm I'
  have auxiliaryBlockCompatibility : t * secondDifference * X.z.val (logJacobianDet X.D I) =
      Lower2 * (X.z.val ψ * X.z.val (logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f I))) := by
    rw [hvProp, htDef2]
    ring
  have hA : stageFactor w (t * secondDifference) * stageFactor w (X.z.val (logJacobianDet X.D I)) =
      stageFactor w Lower2 * stageFactor w (X.z.val ψ * X.z.val (logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f I))) := by
    rw [← map_mul, ← map_mul, auxiliaryBlockCompatibility]
  have hProdBound : stageFactor w Lower2 * expo ≤ ∏ a ∈ S, bound (ht (X.z.val a)) w := by
    rw [hSumBound7, hmw, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg ((stageFactor w).nonneg _) (zero_le_one.trans (le_max_left _ _)))
      fun a _ => ?_
    rw [hP.1]
    exact den_mul_max_placeNorm_le_bound w (X.z.val a)
  have hm0 : 0 ≤ expo := zero_le_one.trans hm1
  rcases w with _ | q
  · have h1 : stageFactor none (t * secondDifference) * stageFactor none (X.z.val (logJacobianDet X.D I)) ≤
        G g₁ * (stageFactor none Lower2 * expo) * stageFactor none (X.z.val (logJacobianDet X.D I)) := by
      rw [hA]
      calc stageFactor none Lower2 * stageFactor none (X.z.val ψ * X.z.val (logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f I)))
          ≤ stageFactor none Lower2 * (G g₁ * expo * stageFactor none (X.z.val (logJacobianDet X.D I))) :=
            mul_le_mul_of_nonneg_left (hArchBound.trans (mul_le_mul_of_nonneg_left hJ'
              (mul_nonneg (Nat.cast_nonneg _) hm0))) ((stageFactor none).nonneg _)
        _ = G g₁ * (stageFactor none Lower2 * expo) * stageFactor none (X.z.val (logJacobianDet X.D I)) := by ring
    calc stageFactor none (t * secondDifference) ≤ G g₁ * (stageFactor none Lower2 * expo) := le_of_mul_le_mul_right h1 hpos
      _ ≤ G g₁ * ∏ a ∈ S, bound (ht (X.z.val a)) none := mul_le_mul_of_nonneg_left hProdBound (Nat.cast_nonneg _)
      _ = G g₁ * Real.exp (∑ a ∈ S, ht (X.z.val a)) := by rw [prod_bound_eq_bound_sum]; rfl
      _ ≤ bound (J / (g + 1)) none := hinfty
  · have h1 : stageFactor (some q) (t * secondDifference) * stageFactor (some q) (X.z.val (logJacobianDet X.D I)) ≤
        stageFactor (some q) Lower2 * expo * stageFactor (some q) (X.z.val (logJacobianDet X.D I)) := by
      rw [hA]
      calc stageFactor (some q) Lower2 * stageFactor (some q) (X.z.val ψ * X.z.val (logJacobianDet (⇑A.shiftDerivation) (eventual_base_mem X k f I)))
          ≤ stageFactor (some q) Lower2 * (expo * stageFactor (some q) (X.z.val (logJacobianDet X.D I))) :=
            mul_le_mul_of_nonneg_left ((hNonarchProdLeOne (hP.2.1 q)).trans (mul_le_mul_of_nonneg_left hJ' hm0))
              ((stageFactor (some q)).nonneg _)
        _ = stageFactor (some q) Lower2 * expo * stageFactor (some q) (X.z.val (logJacobianDet X.D I)) := by ring
    calc stageFactor (some q) (t * secondDifference) ≤ stageFactor (some q) Lower2 * expo := le_of_mul_le_mul_right h1 hpos
      _ ≤ ∏ a ∈ S, bound (ht (X.z.val a)) (some q) := hProdBound
      _ = bound (J / (g + 1)) (some q) := by rw [prod_bound_eq_bound_sum]; rfl

end ArithmeticCore.TangentBounds.LocalRowLiftBound
