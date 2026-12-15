/- Reading edition
Combines finite place hypotheses and intermediate system estimates using monotonicity of
size bounds and control of products by a growth function.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Module ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticModel

private theorem self_lt_apply2 {G : ℕ → ℕ} (h : ArithmeticCore.V.Vojta.Good G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h.2 b)

private theorem mul_le_growth_of_le2 {G : ℕ → ℕ} (h : ArithmeticCore.V.Vojta.Good G) {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y ≤ G b :=
  calc x * y ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

private theorem iterate_le_iterate10 {G : ℕ → ℕ} (h : ArithmeticCore.V.Vojta.Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (Function.id_le_iterate_of_id_le (fun c => (self_lt_apply2 h c).le) k b)

private theorem bounded_mono209 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem exceptional_mono {e e' : ℕ} {σ K : Type} [CommRing K] {t : σ → K} (h : Exceptional2 e t)
    (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, ht⟩ := h
  exact ⟨H, hH, bounded_mono209 hb he, ht⟩

private theorem algOfSize_mono52 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x :=
  exceptional_mono h hg

private theorem size_mono32 {Q : System} {g g' : ℕ} (h : Q.Size2 g) (hg : g ≤ g') : Q.Size2 g' :=
  ⟨h.1.trans hg, fun i => ⟨bounded_mono209 (h.2 i).1 hg, fun S => ⟨bounded_mono209 ((h.2 i).2 S).1 hg,
    bounded_mono209 ((h.2 i).2 S).2 hg⟩⟩⟩

private theorem hasPointExpansion_mono2 {n g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n →
    K} (h : HasBoundedFieldGenerators g z) (hg : g ≤ g') :
    HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => algOfSize_mono52 (hw l) hg, hgen⟩

private theorem gradedFamily_mono6 {n r s s' : ℕ} {X : DifferentialField n} {e : Fin r → X.K} (h : X.StructuralData s e) (hs : s ≤ s') :
    X.StructuralData s' e :=
  ⟨h.1.trans hs, fun i => algOfSize_mono52 (h.2 i) hs⟩

private theorem locallyRealizable_mono9 {Q : System} {n s s' : ℕ} {X : DifferentialField n} {x : Fin Q.N →
    X.K} (h : Q.HasBoundedFrameAndFormRoots X s x)
    (hs : s ≤ s') : Q.HasBoundedFrameAndFormRoots X s' x := by
  obtain ⟨hQ, homogeneous_eq_span_variable_pow, ⟨hPoint4, hSplit7, hc, hp₀, hτ⟩, hz⟩ := h
  refine ⟨size_mono32 hQ hs, hasPointExpansion_mono2 homogeneous_eq_span_variable_pow hs, ⟨hPoint4, hSplit7,
      hc.trans (by exact_mod_cast hs), hp₀, hτ⟩,
    fun z hz' => ⟨gradedFamily_mono6 (hz z hz').1 hs, fun p hp => ?_⟩⟩
  obtain ⟨a, ha, hPowBound8⟩ := (hz z hz').2 p hp
  exact ⟨a, algOfSize_mono52 ha hs, hPowBound8⟩

private theorem over_mono {n s s' : ℕ} {X : DifferentialField n} {E F : Type} [Field E] [Field F] [Algebra F E] {z : ScaledPoint X.K E}
    (h : X.Over z F s) (hs : s ≤ s') : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := h
  exact ⟨hn.trans hs, hτ, r, w, gradedFamily_mono6 hw hs, hgen, hadj⟩

theorem system_bound_of_growth_transfer : UniformHeightFromModelDescent := by
  intro hP hGM hSM G G' hG hFAuxiliary hExtension3 hMBound8 g Q hQ hL hF F _ _ hdeg x S hPoint4 hS hGood
  obtain ⟨hbase, -, hnz, -⟩ := hL.point F x hPoint4
  obtain ⟨p₀, hp₀, hx₀⟩ := hnz _ hbase
  have hwt : 0 < Q.wt p₀ := hL.weights.2.2 p₀ hp₀
  have hN : Q.N ≤ g := by have := hQ.1; omega
  obtain ⟨s, n, T, hgs, hnN, hTSpec10, hErrorBound3, halg⟩ :=
    hFAuxiliary g Q.N F (fun p => Q.pow x p / Q.pow x p₀) hN
  have hs1 : s ≤ G s := (self_lt_apply2 hG s).le
  have hNotDisc : ¬ Exceptional2 (G (G^[3] s)) fun l => Q.pow x (T l) / Q.pow x p₀ := fun h =>
    hErrorBound3 (exceptional_mono h (by
      rw [← Function.iterate_succ_apply' G 3 s]
      exact iterate_le_iterate10 hG (by norm_num) s))
  obtain ⟨X, E, _, _, _, z, x', hGalois, hDegreeFormula2, hOver5, hRepr2, hRInput, hUpBounds, hForms⟩ :=
    hExtension3 s (G^[3] s) n Q F x p₀ T (size_mono32 hQ hgs) hL hPoint4 hwt hx₀ (hnN.trans (hN.trans hgs))
      (hs1.trans ((self_lt_apply2 hG _).le.trans (self_lt_apply2 hG _).le)) hNotDisc halg
  have := hGalois
  have hSqrtLe4 : G s ≤ G (G s) := (self_lt_apply2 hG (G s)).le
  have hFinrankEBound : finrank ℚ E ≤ G (G s) := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    exact mul_le_growth_of_le2 hG (hdeg.trans (hgs.trans hs1)) hDegreeFormula2
  obtain ⟨a, b, ha, hb, hfin, hle⟩ := hMBound8 (G (G s)) n Q X F E z x' S hL hF (locallyRealizable_mono9 hRInput hSqrtLe4)
    (over_mono hOver5 hSqrtLe4) hFinrankEBound hRepr2 hS hForms fun v hWitness hW => hGM Q F E x (z.val ∘
        x') S hL hUpBounds hGood v hWitness hW
  obtain ⟨E₁, _, _, _, a₁, b₁, ha₁, hb₁, hFinSupp, hle₁⟩ := hSM Q F E x (z.val ∘ x') _ hL hUpBounds ⟨a, b, ha, hb, hfin, hle⟩
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, a₁, b₁, ha₁, hb₁, hFinSupp, hle₁.trans ?_⟩
  have hprime : 0 ≤ primeSum2 S := (hP.1 F S S).1
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hgLe : (g : ℝ) ≤ (G (G s) : ℝ) := by exact_mod_cast hgs.trans (hs1.trans hSqrtLe4)
  have hε : (1 : ℝ) / ((G (G s) : ℕ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB : (G (G (G s)) : ℝ) ≤ (G' g : ℝ) := by
    have : G (G (G s)) ≤ G^[99] s := by
      show G^[3] s ≤ _
      exact iterate_le_iterate10 hG (by norm_num) s
    exact_mod_cast this.trans hTSpec10
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr

end ArithmeticCore.MilnorWood2.Cone
