/- Reading edition
Combines box estimates, covering and frame hypotheses, and growth bounds to obtain a
specialised polynomial height estimate with a reduced height coefficient.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta.Field ArithmeticCore.V.importedCharts
open Fintype (card)

variable {G G' : ℕ → ℕ}

private theorem lt_growth (hG : Good G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem growth_iterate_mono13 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') :=
      Function.id_le_iterate_of_id_le (f := G) (fun x => (lt_growth hG x).le) k (G^[i] b')
    _ = G^[i + k] b' := by rw [add_comm i k, Function.iterate_add_apply]

private theorem add_mul_le_growth_iterate_succ (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hAux7 := hG.2 (G^[i] b)
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private theorem bounded_mono110 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t :=
  let ⟨H, hH, hb, hz⟩ := ht
  ⟨H, hH, bounded_mono110 h hb, hz⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x :=
  let ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  ⟨a, b, bounded_mono110 h ha, bounded_mono110 h hb, hNonneg6, hab⟩

private theorem pair_bounded_mono {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {g g' : ℕ} (h : g ≤ g')
    (hP : PairBounded2 g P T) : PairBounded2 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptional_mono h (hP.2.2.1 b),
    fun j => bounded_mono110 h (hP.2.2.2 j)⟩

private theorem val_add_of_mem2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  simp only [RationalPoint2.val, ha, hb, add_mem ha hb, ↓reduceDIte]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem val_mul_of_mem5 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  simp only [RationalPoint2.val, ha, hb, mul_mem ha hb, ↓reduceDIte]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem aeval_mem_and_val_aeval24 {K F ι : Type} [Field K] [Field F] (z : RationalPoint2 K F) (x : ι → K)
    (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun l => z.val (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : (a : K) ∈ z.A := intCast_mem z.A a
    rw [show aeval x (C a) = (a : K) by simp,
      show aeval (fun l => z.val (x l)) (C a) = (a : F) by simp]
    refine ⟨ha, ?_⟩
    simp only [RationalPoint2.val, ha, ↓reduceDIte]
    rw [show (⟨(a : K), ha⟩ : z.A) = (a : z.A) by ext; simp, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add, val_add_of_mem2 z hp.1 hp'.1, hp.2, hp'.2]
    exact ⟨add_mem hp.1 hp'.1, rfl⟩
  | mul_X p l hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, val_mul_of_mem5 z hp.1 (hx l), hp.2]
    exact ⟨mul_mem hp.1 (hx l), rfl⟩

private theorem mul_growth_add_mul_le_lift (hGG' : Lift G G') {g d m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    m * G (G g + d) + (m + 2) * R ≤ G' (g + d) := by
  have hG := hGG'.1
  have h1 : G g ≤ G^[1] (g + d) := growth_iterate_mono13 hG (i := 1) (j := 1) le_rfl (by omega)
  have h0 : g + d ≤ G^[1] (g + d) := growth_iterate_mono13 hG (i := 0) (by omega) le_rfl
  have h3 := (add_mul_le_growth_iterate_succ hG h1 (show d ≤ G^[1] (g + d) by omega)).1
  have h4 : G (G g + d) ≤ G^[3] (g + d) := by
    rw [Function.iterate_succ_apply']; exact hG.1 h3
  have h5 : m ≤ G^[3] (g + d) :=
    (show m ≤ G^[0] (g + d) by simp; omega).trans (growth_iterate_mono13 hG (by omega) le_rfl)
  have h6 := (add_mul_le_growth_iterate_succ hG h5 h4).2
  have h7 : m + 2 ≤ G^[1] (g + d) := by
    have := hG.2 (g + d)
    have : g + d + 2 ≤ (g + d + 2) ^ (g + d + 2) := Nat.le_self_pow (by omega) _
    simp only [Function.iterate_one]; omega
  have hAuxBound := (add_mul_le_growth_iterate_succ hG h7 (hR.trans h1)).2
  have hGrowth := (add_mul_le_growth_iterate_succ hG h6
    (hAuxBound.trans (growth_iterate_mono13 hG (show 1 + 1 ≤ 4 by omega) le_rfl))).1
  exact hGrowth.trans ((growth_iterate_mono13 hG (show 4 + 1 ≤ 99 by omega) le_rfl).trans (hGG'.2 _))

private theorem mul_recip_growth_add_one_le_recip (hG : Good G) {g m : ℕ} (hm : m ≤ g) :
    (m : ℝ) * (1 / (G g + 1)) ≤ 1 / (g + 1) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : m * (g + 1) ≤ G g + 1 := by nlinarith [hG.2 g]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem specialised_height_of_frame_bounds : DualPeriodHeightOfChartBounds := by
  intro hsum hCount G G' hGG' hGrowthAux3 hScale4 hcover hframe g P T m k N f 𝒞 p q hDual hBControl h𝒞 hp
    hpq F _ _ y hy
  classical
  have hG := hGG'.1
  obtain ⟨hAlgSizeOf, hGrowthProp, -, -, -, -, -, -, hGSize, -⟩ := hGrowthAux3
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hlift : ∀ i, i ≤ 99 → ∀ e, e ≤ G^[i] g → e ≤ G' g := fun i hi e he =>
    he.trans ((growth_iterate_mono13 hG hi le_rfl).trans (hGG'.2 g))
  obtain ⟨hStepError, hSqrtNonneg2, hfin⟩ := hCount P F y
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hh := logHeight_nonneg y
  have hZeroTerm : (fun i => aeval y (p i)) = 0 → logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := fun h0 => by
    rw [h0, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) hSqrtNonneg2
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := by positivity
    have : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    linarith
  by_cases h0 : ∀ i, aeval P.x (p i) = 0
  · exact .inr (hZeroTerm (funext fun i => hy _ (h0 i)))
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hf₀ : f i₀ ≠ 0 := fun h => hi₀ (by rw [← hpq, h, mul_zero])
  obtain ⟨n, R, u, mappedFamily, hnR, hMappedMem, hMemR6, hR, hu, hIndexJ, hb⟩ :=
    hcover g P T m k N f 𝒞 (fun h => hf₀ (congrFun h i₀)) hBControl hDual h𝒞
  have hgLe : g ≤ G g := (lt_growth hG g).le
  obtain ⟨secondFamily2, hSecondFamily2, hfr⟩ := hframe (G g) P T (Fin n) u (pair_bounded_mono hgLe hBControl) hDual
    (by simp only [Fintype.card_fin]; omega) (fun β i => quot_of_size_mono hgLe (hu β i)) hIndexJ
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hBControl.2.1 }
  have hxScale : ∀ l, AlgOfSize2 g E.y (P.x l) := hBControl.2.2.1
  have hpx : AlgOfSize2 (G g) E.y (aeval P.x (p i₀)) :=
    (hGrowthProp E g (Fin (P.M + 1))).1 P.x _ hxScale
      ⟨p i₀, 1, hp i₀, by simp [Bounded2, Nat.one_le_two_pow], by simp, by simp⟩
  have hInvSize3 : AlgOfSize2 (G^[2] g) E.y (f i₀)⁻¹ :=
    (hAlgSizeOf E (G g) _ _ (hMappedMem.2 _ (hMemR6 i₀)) (hMappedMem.2 _ (hMemR6 i₀))).2.2.2.1
  have hqs : AlgOfSize2 (G^[3] g) E.y q := by
    rw [(eq_div_iff hf₀).2 (hpq i₀), div_eq_mul_inv]
    exact (hAlgSizeOf E (G^[2] g) _ _
      (exceptional_mono (growth_iterate_mono13 hG (i := 1) (by omega) le_rfl) hpx) hInvSize3).2.1
  set 𝒢 := insert q (mappedFamily ∪ secondFamily2) with h𝒢
  have hFewOpt : IsAdmissible8 (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have a1 : mappedFamily.card ≤ G^[2] g :=
        hMappedMem.1.trans (growth_iterate_mono13 hG (i := 1) (by omega) le_rfl)
      have a2 : secondFamily2.card ≤ G^[2] g := hSecondFamily2.1
      have a3 : 1 ≤ G^[3] g := (Nat.zero_le g).trans_lt (lt_growth hG g) |>.trans_le
        (growth_iterate_mono13 hG (i := 1) (by omega) le_rfl)
      have hMulLeftLe : _ ≤ G^[3] g := (add_mul_le_growth_iterate_succ hG a1 a2).1
      have hMulRightLe : _ ≤ G^[4] g := (add_mul_le_growth_iterate_succ hG hMulLeftLe a3).1
      calc 𝒢.card ≤ (mappedFamily ∪ secondFamily2).card + 1 := Finset.card_insert_le _ _
        _ ≤ mappedFamily.card + secondFamily2.card + 1 := by gcongr; exact Finset.card_union_le _ _
        _ ≤ G^[4] g := hMulRightLe
        _ ≤ G^[5] g := growth_iterate_mono13 hG (by omega) le_rfl
    · intro x hx
      simp only [h𝒢, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact exceptional_mono (growth_iterate_mono13 hG (by omega) le_rfl) hqs
      · exact exceptional_mono (growth_iterate_mono13 hG (i := 1) (by omega) le_rfl) (hMappedMem.2 x hx)
      · exact exceptional_mono (growth_iterate_mono13 hG (i := 2) (by omega) le_rfl) (hSecondFamily2.2 x hx)
  have product_le_saturatedFamily : E.StructuralData (G^[5] g) P.x := by
    have hT : P.n ≤ P.M + 1 := by
      simpa using Fintype.card_le_of_injective T (Function.Injective.of_comp hBControl.2.1.injective)
    have : P.M + 1 ≤ G^[5] g :=
      (show P.M + 1 ≤ G^[1] g by have := lt_growth hG g; have := hBControl.1; simp; omega).trans
        (growth_iterate_mono13 hG (by omega) le_rfl)
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => exceptional_mono ((lt_growth hG g).le.trans ?_) (hxScale l)⟩
    exact growth_iterate_mono13 hG (i := 1) (by omega) le_rfl
  obtain ⟨h, hBoundAux5, hxh, hPoint4⟩ := hScale4 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢 product_le_saturatedFamily P.auxProof hFewOpt
  by_cases hyh : aeval y h = 0
  ·
    obtain ⟨H, hH, hErrorBound, hHeightEq3⟩ := hGSize E (G (G^[5] g)) (Fin (P.M + 1)) P.x T h rfl
      (fun l => exceptional_mono (hgLe.trans (growth_iterate_mono13 hG (i := 1) (by omega) le_rfl
        |>.trans (le_of_lt (lt_growth hG _)))) (hxScale l)) hBoundAux5 hxh
    refine .inl ⟨H, hH, bounded_mono110 (hlift 7 (by omega) _ ?_) hErrorBound, hHeightEq3 F y hy hyh⟩
    simp only [← Function.iterate_succ_apply' G]; exact le_rfl
  obtain ⟨z, hGeneratorsMem2, hzx⟩ := hPoint4 F y hy hyh
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  have hz₁ : ∀ x ∈ mappedFamily, x ∈ z.A := fun x hx => hGeneratorsMem2 x (by simp [h𝒢, hx])
  have hz₂ : ∀ x ∈ secondFamily2, x ∈ z.A := fun x hx => hGeneratorsMem2 x (by simp [h𝒢, hx])
  rcases hfr F z hz₂ with hex | hfr
  · refine .inl (exceptional_mono (hlift 2 (by omega) _ le_rfl) ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, hJ7, huZ, hg, archChart, hLoc2, hloc⟩ := hb F z hz₁
  rw [hzy] at hg hloc
  refine .inr ?_
  have hVal2 : (fun i => aeval y (p i)) = z.val q • fun i => z.val (f i) := by
    funext i
    have := (aeval_mem_and_val_aeval24 z P.x (fun l => (hzx l).1) (p i)).2
    rw [hzy] at this
    rw [← this, ← hpq, val_mul_of_mem5 z (hGeneratorsMem2 q (by simp [h𝒢])) (hz₁ _ (hMemR6 i))]
    rfl
  by_cases hzEq2 : z.val q = 0
  · exact hZeroTerm (by rw [hVal2, hzEq2, zero_smul])
  rw [hVal2, logHeight_smul_eq_logHeight _ hzEq2]
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hS := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.logJacobian2 (u a))) (fun a i => z.val (u a i)) (IsBadFinitePlace P y) archChart hLoc2
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) hJ7 huZ (hfin hg) hloc
  have hSumEq : ∑ l : Fin m, placeLogSum (fun β => z.val (P.logJacobian2 (u β)))
      (fun β i => z.val (u β i)) (archChart l) (hLoc2 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (G g + 1) : ℝ) * logHeight y +
          G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (archChart l) (hLoc2 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε := mul_le_mul_of_nonneg_right (mul_recip_growth_add_one_le_recip hG hm) hh
  have hC : ((m * G (G g + finrank ℚ F) + (m + 2) * R : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast mul_growth_add_mul_le_lift hGG' hm (hnR.trans' (by omega))
  push_cast at hC
  have hLogBound3 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans
    (by linarith)
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hGAux : (0 : ℝ) ≤ m * G (G g + finrank ℚ F) := by positivity
  have ha : (m : ℝ) * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      m * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F :=
    le_mul_of_one_le_right (mul_nonneg hGAux (by linarith)) hD1
  have hb : ((m : ℝ) + 2) * finrank ℚ F * Real.log R ≤
      ((m : ℝ) + 2) * R * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := by
    have : Real.log R ≤ R * (1 + Real.log |(discr F : ℝ)|) :=
      hLogBound3.trans (le_mul_of_one_le_right (by positivity) hL)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (m + 2) * finrank ℚ F)]
  have hc := mul_le_mul_of_nonneg_right hC
    (by positivity : (0 : ℝ) ≤ (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F)
  rw [hStepError, div_le_iff₀ hD]
  have e : ∀ S : ℝ, (m * (S / finrank ℚ F) + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F = m * S +
      (k + 1 / (g + 1) : ℝ) * logHeight y +
        G' (g + finrank ℚ F) * ((1 + Real.log |(discr F : ℝ)|) * finrank ℚ F) := fun S => by
    field_simp
  rw [e]
  nlinarith

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
