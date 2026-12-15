/- Reading edition
Establishes ring-evaluation properties of specialization points, countability of finitely
generated fields, and the degree-scaling identity for logarithmic height to deduce the
fixed-degree compatibility statement.
-/

module
public import P.Vojta.S.SharpDiscriminantHeightCompatibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Compatibility.ExceptionalSplitStatement
open NumberField Module StatementData Filter Height

theorem val_eq_apply_of_mem {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem val_one2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_eq_apply_of_mem z (one_mem z.A)]
  exact map_one z.φ

theorem mem_and_val_add {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_apply_of_mem z (add_mem hx hy), val_eq_apply_of_mem z hx, val_eq_apply_of_mem z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem mem_and_val_mul {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_apply_of_mem z (mul_mem hx hy), val_eq_apply_of_mem z hx, val_eq_apply_of_mem z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem countable_of_finite_adjoin_eq_top {K : Type} [Field K] [CharZero K] {M : ℕ} (x : Fin M → K)
    (h : IntermediateField.adjoin ℚ (Set.range x) = ⊤) : Countable K := by
  haveI : Countable (MvPolynomial (Fin M) ℚ) :=
    inferInstanceAs (Countable (AddMonoidAlgebra ℚ (Fin M →₀ ℕ)))
  have hs : Function.Surjective fun p : MvPolynomial (Fin M) ℚ × MvPolynomial (Fin M) ℚ =>
      MvPolynomial.aeval x p.1 / MvPolynomial.aeval x p.2 := by
    intro y
    have hy : y ∈ IntermediateField.adjoin ℚ (Set.range x) := h ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    exact ⟨(p, q), rfl⟩
  exact hs.countable

theorem log_height_eq_finrank_mul_ht3 {F : Type} [Field F] [NumberField F] (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have h : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  unfold ht
  field_simp

end ArithmeticCore.V.AbcCriteria.Compatibility.ExceptionalSplitStatement

namespace ArithmeticCore.V.AbcCriteria.Compatibility
open NumberField Module StatementData Filter Height ExceptionalSplitStatement

theorem log_jacobian_height_bound_reduction : ExceptionalSplitStatement := by
  classical
  intro hComparison37 hVal2 hwAux7 hCoord hle hno d
  unfold LogJacobianHeightBound3
  intro P B _ u hu hJac ε hε
  by_contra hcon
  have key : ∀ (G : Finset P.K) (C : ℝ), ∃ (F : Type) (_ : Field F) (_ : NumberField F) (z : RationalPoint2 P.K F)
      (a : InfinitePlace F → B) (b : FinitePlace F → B), finrank ℚ F = d ∧ (∀ g ∈ G, g ∈ z.A) ∧
      ε * logHeight (fun k => z.val (P.x k)) + (Real.log |(discr F : ℝ)| + C) <
        placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β k => z.val (u β k)) a b := by
    intro G C
    by_contra h
    refine hcon ⟨G, fun d' hd' => ⟨C, fun F _ _ hF z hG _ a b => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hd'
    exact not_lt.mp fun hlt => h ⟨F, _, _, z, a, b, hF.trans hd', hG, hlt⟩
  haveI := countable_of_finite_adjoin_eq_top P.x P.auxProof
  obtain ⟨e, he⟩ := exists_surjective_nat P.K
  choose F instF hFieldInst z a b hIndexWeightEq hG hPowLe using fun i : ℕ => key ((Finset.range (i + 1)).image e) i
  have hd : 0 < d := by
    rw [← hIndexWeightEq 0]
    exact Module.finrank_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem : ∀ y, ∀ᶠ i in (U : Filter ℕ), y ∈ (z i).A := by
    intro y
    obtain ⟨k, rfl⟩ := he y
    exact ((eventually_ge_atTop k).mono fun i hi => hG i _
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))).filter_mono hU
  have hsub : ∀ S : Finset P.K, ∀ᶠ i in (U : Filter ℕ), ∀ g ∈ S, g ∈ (z i).A := fun S =>
    (eventually_all_finset S).2 fun g _ => hmem g
  let J : ℕ → ℝ := fun i => logHeight fun k => (z i).val (P.x k)
  have hJNonneg : ∀ i, 0 ≤ J i := fun i => logHeight_nonneg _
  have hcs : ∀ i, ∑ k, ht ((z i).val (P.x k)) ≤ ((P.M : ℝ) + 1) * (J i / d) := by
    intro i
    have h0 : (fun k => (z i).val (P.x k)) 0 = 1 := by
      simp only [P.x_zero]
      exact val_one2 _
    calc ∑ k, ht ((z i).val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), J i / d := Finset.sum_le_sum fun k _ => by
          unfold ht
          rw [hIndexWeightEq i]
          gcongr
          exact hCoord (F i) P.M (fun k => (z i).val (P.x k)) h0 k
      _ = ((P.M : ℝ) + 1) * (J i / d) := by simp
  have hRingAux : ∀ y : P.K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in (U : Filter ℕ), ht ((z i).val y) ≤ C * (1 + ((P.M : ℝ) + 1) * (J i / d)) := by
    intro y
    obtain ⟨G, C, hC, hGAux8⟩ := hwAux7 P.K (Fin (P.M + 1)) P.x {y} (by
      intro f _
      rw [P.auxProof]
      exact IntermediateField.mem_top)
    refine ⟨C, hC, (hsub G).mono fun i hi => ?_⟩
    exact (hGAux8 (F i) (z i) hi y (Finset.mem_singleton_self y)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hcs i]) hC)
  have hD : ∀ i, 0 ≤ Real.log |(discr (F i) : ℝ)| := fun i =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero (F i)))
  obtain ⟨G, C, hC, hGAux8⟩ := hwAux7 P.K (Fin (P.M + 1)) P.x (Finset.univ.image fun β => P.logJacobian2 (u β)) (by
    intro f _
    rw [P.auxProof]
    exact IntermediateField.mem_top)
  have hLow4 : ∀ᶠ i in (U : Filter ℕ),
      ((i : ℕ) : ℝ) < Fintype.card B * (C * d + C * ((P.M : ℝ) + 1) * J i) := by
    filter_upwards [hsub G] with i hi
    have hFrameEstimate := hle (F i) B (Fin P.n) (fun β => (z i).val (P.logJacobian2 (u β)))
      (fun β k => (z i).val (u β k)) (a i) (b i)
    have hb : ∀ β, logHeight₁ ((z i).val (P.logJacobian2 (u β))) ≤
        d * (C * (1 + ((P.M : ℝ) + 1) * (J i / d))) := by
      intro β
      rw [log_height_eq_finrank_mul_ht3, hIndexWeightEq i]
      exact mul_le_mul_of_nonneg_left ((hGAux8 (F i) (z i) hi _
        (Finset.mem_image_of_mem _ (Finset.mem_univ β))).trans
        (mul_le_mul_of_nonneg_left (by linarith [hcs i]) hC)) (Nat.cast_nonneg d)
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => hb β
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have e1 : (d : ℝ) * (C * (1 + ((P.M : ℝ) + 1) * (J i / d))) = C * d + C * ((P.M : ℝ) + 1) * J i := by
      field_simp
    rw [e1] at hsum
    have := hPowLe i
    have hEpsJBound : 0 ≤ ε * J i := mul_nonneg hε.le (hJNonneg i)
    have := hD i
    linarith
  have hIndexJ : Tendsto J (U : Filter ℕ) atTop := by
    rw [tendsto_atTop]
    intro R
    have hK : 0 ≤ (Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) := by positivity
    filter_upwards [hLow4, (eventually_ge_atTop
      ⌈(Fintype.card B : ℝ) * (C * d) + ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R⌉₊).filter_mono hU]
      with i hi hi'
    have h1 : (Fintype.card B : ℝ) * (C * d) + ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R ≤ i :=
      (Nat.le_ceil _).trans (by exact_mod_cast hi')
    have h2 : ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R <
        ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * J i := by
      nlinarith [hJNonneg i]
    exact (lt_of_mul_lt_mul_left h2 (by positivity)).le
  obtain ⟨𝔸⟩ := hComparison37 U J F hIndexJ
  obtain ⟨-, -, -, -, hinj, -⟩ := hVal2 U J F 𝔸
  have hι : ∀ y : P.K, ∃ t : 𝔸.L, ∀ᶠ i in (U : Filter ℕ), 𝔸.val i t = (z i).val y := by
    intro y
    obtain ⟨C, hC, hCLe12⟩ := hRingAux y
    refine 𝔸.complete (fun i => (z i).val y) (C * (1 + ((P.M : ℝ) + 1) / d)) ?_
    filter_upwards [hCLe12, hIndexJ.eventually_ge_atTop 1] with i h1 h2
    calc ht ((z i).val y) ≤ C * (1 + ((P.M : ℝ) + 1) * (J i / d)) := h1
      _ ≤ C * (J i + ((P.M : ℝ) + 1) * (J i / d)) := by gcongr
      _ = C * (1 + ((P.M : ℝ) + 1) / d) * J i := by ring
  choose modelEmbedding hSumExpand2 using hι
  have h1 : modelEmbedding 1 = 1 := hinj _ _ (by
    filter_upwards [hSumExpand2 1, 𝔸.val_one] with i h h'
    rw [h, h', val_one2])
  have hmul : ∀ y y', modelEmbedding (y * y') = modelEmbedding y * modelEmbedding y' := fun y y' => hinj _ _ (by
    filter_upwards [hSumExpand2 (y * y'), hSumExpand2 y, hSumExpand2 y', 𝔸.val_mul (modelEmbedding y) (modelEmbedding y'), hmem y, hmem y']
      with i h hy hy' hm my hDeltaMem
    rw [h, hm, hy, hy', mem_and_val_mul _ my hDeltaMem])
  have hAdd2 : ∀ y y', modelEmbedding (y + y') = modelEmbedding y + modelEmbedding y' := fun y y' => hinj _ _ (by
    filter_upwards [hSumExpand2 (y + y'), hSumExpand2 y, hSumExpand2 y', 𝔸.val_add (modelEmbedding y) (modelEmbedding y'), hmem y, hmem y']
      with i h hy hy' hm my hDeltaMem
    rw [h, hm, hy, hy', mem_and_val_add _ my hDeltaMem])
  have h0 : modelEmbedding 0 = 0 := by
    have h := hAdd2 0 0
    rw [add_zero] at h
    linear_combination -h
  let ι : P.K →+* 𝔸.L :=
    { toFun := modelEmbedding, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hAdd2 }
  let 𝒰 : SmallHeight.Frames2 P := { B := B, u := u, ne_zero := hu, jacobian_det_ne_zero2 := hJac }
  have hj : ∀ᶠ i in (U : Filter ℕ), ∀ β, 𝔸.val i (modelEmbedding (P.logJacobian2 (u β))) = (z i).val (P.logJacobian2 (u β)) :=
    eventually_all.2 fun β => hSumExpand2 _
  have hu' : ∀ᶠ i in (U : Filter ℕ), ∀ β k, 𝔸.val i (modelEmbedding (u β k)) = (z i).val (u β k) :=
    eventually_all.2 fun β => eventually_all.2 fun k => hSumExpand2 _
  have exists_cubic_dominant : ∀ᶠ i in (U : Filter ℕ), ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
      placeLogSum (fun β => 𝔸.val i (ι (P.logJacobian2 (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b := by
    filter_upwards [hj, hu'] with i e1 e2
    refine ⟨a i, b i, ?_⟩
    have f1 : (fun β => 𝔸.val i (ι (P.logJacobian2 (𝒰.u β)))) = fun β => (z i).val (P.logJacobian2 (u β)) :=
      funext e1
    have f2 : (fun β k => 𝔸.val i (ι (𝒰.u β k))) = fun β k => (z i).val (u β k) :=
      funext fun β => funext (e2 β)
    rw [f1, f2]
    have := hPowLe i
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  exact (hno P 𝒰 d ε hε).elim
    { U := U, J := J, tendsto := hIndexJ, F := F, degree := hIndexWeightEq, 𝔸 := 𝔸, ι := ι, exists_cubic_dominant := exists_cubic_dominant }

end ArithmeticCore.V.AbcCriteria.Compatibility
