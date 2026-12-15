/- Reading edition
Combines integer height estimates, polynomial coefficient bounds and Witt coordinate
renaming to construct a computable bound from two auxiliary estimates.
-/

module

public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

private def JacobianPresentation.mulDelta {ι : Type} [DecidableEq ι] (V : JacobianPresentation ι)
    (D : MvPolynomial ι ℤ) : JacobianPresentation ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  dvd2 := V.dvd2.mul_right D

private theorem JacobianPresentation.is_separating_reduction_mul_delta {ι : Type} [DecidableEq ι]
    {V : JacobianPresentation ι} (hV : V.HasRealization) (D : MvPolynomial ι ℤ) :
    (V.mulDelta D).HasRealization := by
  obtain ⟨d⟩ := hV
  exact ⟨⟨d.expTower, d.memSupport, d.degree, d.degree_pos, d.leading, d.remainder, d.hEquationEq,
    d.hRemainderDegree, d.hEquationVars, d.hLeadingVars, d.denominator, d.hDenominatorVars,
    d.numerator8, d.numeratorVars, d.dependentEqn, d.discriminant, d.hDiscriminantVars,
    d.offset21, d.denominator5, d.derivationLaw, d.hLeadingDvdDelta.mul_right D,
    d.hDenominatorDvdDelta.mul_right D, d.hDiscriminantDvdDelta.mul_right D⟩⟩

private theorem integer_log_height_eval_le {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, ArithmeticCore.integerLogHeight (z l) ≤ B) :
    ArithmeticCore.integerLogHeight (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with hEEq
  have hOneLeE6 : 1 ≤ E := Real.one_le_exp hB
  have hzBound : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold ArithmeticCore.integerLogHeight at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have hMonoBound : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hzBound i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ hOneLeE6 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMonoBound m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hEPowGe : 1 ≤ E ^ D := one_le_pow₀ hOneLeE6
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold ArithmeticCore.integerLogHeight
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hEEq, Real.log_exp]
        ring

private theorem abs_cast_le_exp_of_integer_log_height_le {x : ℤ} {B : ℝ} (h : ArithmeticCore.integerLogHeight x ≤ B) :
    |(x : ℝ)| ≤ Real.exp B := by
  have hpos : 0 < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (Real.log (max 1 |(x : ℝ)|)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem integer_log_height_mul_le7 (x y : ℤ) : ArithmeticCore.integerLogHeight (x * y) ≤ ArithmeticCore.integerLogHeight x + ArithmeticCore.integerLogHeight y := by
  unfold ArithmeticCore.integerLogHeight
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem log_height_linear_combination_le {ι : Type} [Fintype ι] (c z : ι → ℤ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hc : ∀ l, |(c l : ℝ)| ≤ A) (hz : ∀ l, ArithmeticCore.integerLogHeight (z l) ≤ B) :
    ArithmeticCore.integerLogHeight (∑ l, c l * z l) ≤ B + Real.log (1 + Fintype.card ι * A) := by
  set E := Real.exp B with hE
  have hOneLeE6 : 1 ≤ E := Real.one_le_exp hB
  have habs : |((∑ l, c l * z l : ℤ) : ℝ)| ≤ Fintype.card ι * A * E := by
    push_cast
    calc |∑ l, (c l : ℝ) * z l| ≤ ∑ l, |(c l : ℝ) * z l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : ι, A * E := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hc l) (abs_cast_le_exp_of_integer_log_height_le (hz l)) (abs_nonneg _) hA
      _ = Fintype.card ι * A * E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hCardMulNonneg : 0 ≤ (Fintype.card ι : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA
  have hmax : max 1 |((∑ l, c l * z l : ℤ) : ℝ)| ≤ (1 + Fintype.card ι * A) * E :=
    max_le (by nlinarith) (by nlinarith)
  unfold ArithmeticCore.integerLogHeight
  calc Real.log (max 1 |((∑ l, c l * z l : ℤ) : ℝ)|)
        ≤ Real.log ((1 + Fintype.card ι * A) * E) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = B + Real.log (1 + Fintype.card ι * A) := by
        rw [Real.log_mul (by positivity) (by positivity), hE, Real.log_exp]; ring

private theorem card_support_le_of_total_degree_le15 {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {d : ℕ}
    (hd : F.totalDegree ≤ d) : F.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ F.support, ∀ i, m i ≤ d := fun m hm i =>
    (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree F i).trans hd)
  calc F.support.card ≤ (Finset.univ : Finset (σ → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn (fun m i => ⟨min (m i) d, by omega⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    _ = (d + 1) ^ Fintype.card σ := by simp
  intro m hm m' hm' h
  ext i
  have hi := congrArg (fun f : σ → Fin (d + 1) => ((f i : Fin (d + 1)) : ℕ)) h
  simp only at hi
  have h1 := hle m (Finset.mem_coe.1 hm) i
  have h2 := hle m' (Finset.mem_coe.1 hm') i
  omega

private theorem sum_abs_coeff_le_of_size_bounds {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {s : ℕ}
    (hσ : Fintype.card σ ≤ s) (hd : F.totalDegree ≤ s) (hc : ∀ a, |F.coeff a| ≤ s) :
    ∑ m ∈ F.support, |F.coeff m| ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
  calc ∑ m ∈ F.support, |F.coeff m| ≤ F.support.card • (s : ℤ) :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ => hc m
    _ ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]
      have h1 := card_support_le_of_total_degree_le15 F hd
      have h2 : (s + 1) ^ Fintype.card σ ≤ (s + 1) ^ s := Nat.pow_le_pow_right (by omega) hσ
      have h3 : F.support.card * s ≤ (s + 1) ^ s * s := Nat.mul_le_mul_right _ (h1.trans h2)
      exact_mod_cast h3

private theorem abs_coeff_mul_le_sum_abs_coeff_mul {σ : Type} (F G : MvPolynomial σ ℤ) {B : ℤ}
    (hG : ∀ c, |G.coeff c| ≤ B) (a : σ →₀ ℕ) :
    |(F * G).coeff a| ≤ (∑ m ∈ F.support, |F.coeff m|) * B := by
  classical
  have hB : 0 ≤ B := (abs_nonneg _).trans (hG 0)
  conv_lhs => rw [F.as_sum, Finset.sum_mul, coeff_sum]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [coeff_monomial_mul']
  split_ifs
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) hB

private theorem abs_coeff_rename_some_le {ι : Type} (D : MvPolynomial ι ℤ) {B : ℤ}
    (hD : ∀ a, |D.coeff a| ≤ B) (hB : 0 ≤ B) (a : Option ι →₀ ℕ) :
    |(rename some D).coeff a| ≤ B := by
  classical
  by_cases h : ∃ u : ι →₀ ℕ, u.mapDomain some = a
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain some (Option.some_injective ι)]
    exact hD u
  · rw [coeff_rename_eq_zero some D a fun u hu => (h ⟨u, hu⟩).elim, abs_zero]
    exact hB

private theorem aeval_intCast_eq_eval2 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem isUnit_coeff_zero_of_dvd {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : CoordinateFamily p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem mem_weight_at_most_of_le29 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : CoordPolynomial K dep} (hF : F ∈ weightAtMost p dep K ω γ) :
    F ∈ weightAtMost p dep K ω γ' := by
  rw [weightAtMost, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show indexWeight p ω m ≤ γ from hF hm).trans h

private theorem wittVariables_coeff_zero_eq_X2 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : CoordIndex (fun _ : ι => 2), v.1 = (l, 0) ∧
      (wittVariables p (fun _ : ι => 2) K l).coeff 0 = (X v : CoordPolynomial K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [wittVariables, WittVector.coeff_mk]⟩

private theorem ev_frobenius_lift_x_eq_coeff_zero_pow {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : CoordinateFamily p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (wittFrobeniusSubstitution p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, hvEq, hu⟩ := wittVariables_coeff_zero_eq_X2 (p := p) (K := K) l
  rw [wittFrobeniusSubstitution, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, hvEq]

private def someWittCoord {ι : Type} (v : CoordIndex (fun _ : ι => 2)) : CoordIndex (fun _ : Option ι => 2) :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem some_witt_coord_injective {ι : Type} : Function.Injective (someWittCoord (ι := ι)) := by
  intro v w h
  have h1 := congrArg (fun x : CoordIndex (fun _ : Option ι => 2) => x.1) h
  simp only [someWittCoord, Prod.mk.injEq, Option.some.injEq] at h1
  exact Subtype.ext (Prod.ext h1.1 h1.2)

private theorem ev_rename_some_witt_coord {p : ℕ} {ι K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (x : CoordinateFamily p (Option ι) S) (P : CoordPolynomial K (fun _ : ι => 2)) :
    ev K (fun _ : Option ι => 2) x (rename someWittCoord P) =
      ev K (fun _ : ι => 2) (fun l => x (some l)) P := by
  rw [ev, ev, aeval_rename]
  rfl

private theorem rename_some_mem_weight_at_most {p : ℕ} {ι K : Type} [CommRing K] {ω : ι → ℝ}
    {ω' : Option ι → ℝ} (hω : ∀ l, ω' (some l) = ω l) {γ : ℝ} {P : CoordPolynomial K (fun _ : ι => 2)}
    (hP : P ∈ weightAtMost p _ K ω γ) : rename someWittCoord P ∈ weightAtMost p (fun _ : Option ι => 2) K ω' γ := by
  classical
  rw [weightAtMost, mem_restrictSupport_iff] at hP ⊢
  intro m hm
  rw [Finset.mem_coe, support_rename_of_injective some_witt_coord_injective] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
  have h : indexWeight p ω m₀ ≤ γ := hP (Finset.mem_coe.mpr hm₀)
  change indexWeight p ω' (Finsupp.mapDomain someWittCoord m₀) ≤ γ
  convert h using 1
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun v _ => ?_
    change _ • (ω' (some v.1.1) * _) = _
    rw [hω]
    rfl
  · intro v
    simp
  · intro v a b
    simp [add_smul]

private def auxiliarySizeBound3 (s' : ℕ → ℕ) (N : ℕ) : ℕ :=
  N + s' N + (s' N + 1) ^ s' N * s' N * (N + 1)

private theorem combined_witt_bound_of_estimates {J₀ : ℕ → ℕ → ℕ} {m s' : ℕ → ℕ} (hL : heightGapProperty J₀)
    (hS : separatingCoverBound m s') :
    heightGapBound (fun N n => J₀ (auxiliarySizeBound3 s' N) n + 8 * (N * s' N + 1)) := by
  intro ι κ _ _ _ ρ D N k n hρ hDWeight hNBound2 hDominance hkLe J z τ u γ M hBound hz hRhoBound hzu hγ hM hDAux hLogHeight H
  classical
  have hJ' : (((J₀ (auxiliarySizeBound3 s' N) n + 8 * (N * s' N + 1) : ℕ)) : ℝ) ≤ J := hBound
  push_cast at hJ'
  obtain ⟨V, c, hV, hcSpec, hChange⟩ := hS ι κ ρ N hρ
  obtain ⟨t, height_nat_point_eq_log, htSpec3⟩ := hChange ℚ (fun l => (z l : ℚ)) fun j => by
    rw [aeval_intCast_eq_eval2, hRhoBound j, Int.cast_zero]
  set ζ : Option ι → ℤ := fun o => o.elim (∑ l, c t l * z l) z with hζ
  have hEvalEq : ∀ F : MvPolynomial (Option ι) ℤ,
      aeval (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) F = ((eval ζ F : ℤ) : ℚ) := by
    intro F
    have hFunEq : (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) = fun o => ((ζ o : ℤ) : ℚ) := by
      funext o
      cases o <;> simp [hζ]
    rw [hFunEq]
    exact aeval_intCast_eq_eval2 ζ F
  have heq : ∀ i, eval ζ ((V t).eqn i) = 0 := by
    intro i
    have h := height_nat_point_eq_log i
    simp only [hEvalEq] at h
    exact_mod_cast h
  have hΔ : eval ζ (V t).Δ ≠ 0 := by
    intro h0
    apply htSpec3
    simp only [hEvalEq, h0, Int.cast_zero]
  obtain ⟨hprim, ⟨hDeltaSpec, heqs, hTotalDeg, hCoeffBound13⟩, hc⟩ := hV t
  set s := s' N with hs
  set A := (s + 1) ^ s * s with hA
  set V' := (V t).mulDelta (rename some D) with hV'
  set k' := k + s + A with hk'
  set M' := M * eval ζ (V t).Δ with hM'
  set τ' : Option ι → ℝ := fun o => o.elim (1 / 4) τ with hτ'
  have hSizeDef : auxiliarySizeBound3 s' N = N + s + A * (N + 1) := rfl
  have hA1 : A ≤ A * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hA2 : A * N ≤ A * (N + 1) := Nat.mul_le_mul_left _ (Nat.le_succ N)
  have hsS : s ≤ auxiliarySizeBound3 s' N := by rw [hSizeDef]; omega
  have hkLeSize : k' ≤ auxiliarySizeBound3 s' N := by rw [hSizeDef]; omega
  have hsNLe : s + N ≤ auxiliarySizeBound3 s' N := by rw [hSizeDef]; omega
  have hANLe : A * N ≤ auxiliarySizeBound3 s' N := by rw [hSizeDef]; omega
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hJ₀ : (J₀ (auxiliarySizeBound3 s' N) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((N : ℝ) * s + 1) := by positivity
    linarith
  have hJLarge : 8 * ((N : ℝ) * s + 1) ≤ J := by
    have : (0 : ℝ) ≤ J₀ (auxiliarySizeBound3 s' N) n := Nat.cast_nonneg _
    linarith
  have hNsNonneg : (0 : ℝ) ≤ N * s := mul_nonneg hNNonneg hs0
  have hJ1 : 1 ≤ J := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have hzJ : ∀ l, ArithmeticCore.integerLogHeight (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 hJNonneg
    linarith [(hz l).1]
  have hSumHeight : ArithmeticCore.integerLogHeight (∑ l, c t l * z l) ≤ 1 / 4 * J := by
    have h := log_height_linear_combination_le (c t) z (A := s) (B := J / 8) hs0 (by linarith)
      (fun l => by have := hc l; exact_mod_cast this) hzJ
    have hcard : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hρ.1
    have hcs : (Fintype.card ι : ℝ) * s ≤ N * s := mul_le_mul_of_nonneg_right hcard hs0
    have hLogBound28 : Real.log (1 + Fintype.card ι * s) ≤ Fintype.card ι * s := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + Fintype.card ι * s by positivity)
      linarith
    linarith
  have hZetaSpec : ∀ o, ArithmeticCore.integerLogHeight (ζ o) ≤ τ' o * J ∧ 0 ≤ τ' o ∧ τ' o ≤ 1 / 4 := by
    intro o
    cases o with
    | none => exact ⟨hSumHeight, show (0 : ℝ) ≤ 1 / 4 by norm_num, le_rfl⟩
    | some l => exact ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  have hZetaHeight : ∀ o, ArithmeticCore.integerLogHeight (ζ o) ≤ J / 4 := fun o => by
    obtain ⟨h1, -, h3⟩ := hZetaSpec o
    have := mul_le_mul_of_nonneg_right h3 hJNonneg
    linarith
  have hDeltaBound15 := sum_abs_coeff_le_of_size_bounds (V t).Δ hDeltaSpec hTotalDeg hCoeffBound13
  have hVPrimeBound : V'.HasComplexityAtMost (auxiliarySizeBound3 s' N) := by
    refine ⟨hDeltaSpec.trans hsS, fun i => ⟨(heqs i).1.trans hsS,
      fun a => ((heqs i).2 a).trans (by exact_mod_cast hsS)⟩, ?_, ?_⟩
    · calc ((V t).Δ * rename some D).totalDegree
          ≤ (V t).Δ.totalDegree + (rename some D).totalDegree := totalDegree_mul _ _
        _ ≤ s + N := add_le_add hTotalDeg ((totalDegree_rename_le _ _).trans hDWeight)
        _ ≤ _ := hsNLe
    · intro a
      calc |((V t).Δ * rename some D).coeff a|
          ≤ (∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m|) * N :=
            abs_coeff_mul_le_sum_abs_coeff_mul _ _ (abs_coeff_rename_some_le D hNBound2 (Nat.cast_nonneg _)) a
        _ ≤ (A : ℤ) * N := mul_le_mul_of_nonneg_right hDeltaBound15 (Nat.cast_nonneg _)
        _ ≤ auxiliarySizeBound3 s' N := by exact_mod_cast hANLe
  have hDeltaHeight : ArithmeticCore.integerLogHeight (eval ζ (V t).Δ) ≤ (s + A) * J := by
    have h := integer_log_height_eval_le (V t).Δ ζ (J / 4) (by linarith) hZetaHeight
    have hCoeffSum : ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| ≤ A := by
      have : ((∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m| : ℤ) : ℝ) ≤ ((A : ℤ) : ℝ) := by
        exact_mod_cast hDeltaBound15
      push_cast at this
      exact this
    have h0 : 0 ≤ ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hLogBound28 : Real.log (1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)|) ≤ A := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| by linarith)
      linarith
    have hDegLe : ((V t).Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hTotalDeg
    have e1 : ((V t).Δ.totalDegree : ℝ) * (J / 4) ≤ s * (J / 4) :=
      mul_le_mul_of_nonneg_right hDegLe (by linarith)
    have e2 : (s : ℝ) * (J / 4) ≤ s * J := mul_le_mul_of_nonneg_left (by linarith) hs0
    have hALe : (A : ℝ) ≤ A * J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
    nlinarith
  have hkCast : (k' : ℝ) = k + s + A := by rw [hk']; push_cast; ring
  have hMHeight : ArithmeticCore.integerLogHeight M' ≤ (k' : ℝ) * J := by
    have := integer_log_height_mul_le7 M (eval ζ (V t).Δ)
    rw [hkCast]
    nlinarith
  have hMNe : M' ≠ 0 := mul_ne_zero hM hΔ
  have hdvd : eval ζ V'.Δ ∣ M' := by
    change eval ζ ((V t).Δ * rename some D) ∣ M * eval ζ (V t).Δ
    rw [eval_mul, eval_rename, mul_comm M]
    exact mul_dvd_mul_left _ hDAux
  have key := hL (Option ι) V' (auxiliarySizeBound3 s' N) k' n
    (JacobianPresentation.is_separating_reduction_mul_delta hprim _) hVPrimeBound (by omega) hkLeSize J ζ τ' (some u) γ M'
    hJ₀ hZetaSpec heq hzu hγ hMNe hdvd hMHeight ?_
  · exact key
  intro p _ hp hpLarge
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have hNotDvd : ¬ (p : ℤ) ∣ M := fun h => hpLarge (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, hPRSpec, hPz, hPR⟩ := H p hkp hNotDvd
  have hkLeCast : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨rename someWittCoord P, rename someWittCoord R,
    rename_some_mem_weight_at_most (fun _ => rfl) (mem_weight_at_most_of_le29 hkLeCast hP1),
    rename_some_mem_weight_at_most (fun _ => rfl) (mem_weight_at_most_of_le29 hkLeCast hR1),
    rename_some_mem_weight_at_most (fun _ => rfl) hPRSpec, ?_, ?_⟩
  · rw [ev_rename_some_witt_coord]
    exact hPz
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  obtain ⟨hxSpec, hxu⟩ := hx
  have hCoeffUnit : IsUnit ((aeval x ((V t).Δ * rename some D)).coeff 0) := hxu
  have hDeltaNe : aeval x (V t).Δ ≠ 0 := by
    intro h0
    have := isUnit_coeff_zero_of_dvd (dvd_mul_right (V t).Δ _) x hCoeffUnit
    rw [h0, WittVector.zero_coeff] at this
    exact not_isUnit_zero this
  have hDUnit : IsUnit ((aeval (fun l => x (some l)) D).coeff 0) := by
    have := isUnit_coeff_zero_of_dvd (dvd_mul_left (rename some D) (V t).Δ) x hCoeffUnit
    rw [aeval_rename] at this
    exact this
  have hRhoZero : ∀ j, aeval (fun l => x (some l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range (V t).eqn) ≤ RingHom.ker (aeval x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hxSpec i))
    have h0 : aeval x ((V t).Δ * rename some (ρ j)) = 0 := RingHom.mem_ker.mp (hle (hcSpec t j))
    rw [map_mul, aeval_rename] at h0
    exact (mul_eq_zero.mp h0).resolve_left hDeltaNe
  have hFrobEq := hPR S (fun l => x (some l)) hRhoZero hDUnit
  rw [ev_rename_some_witt_coord, map_mul, ev_frobenius_lift_x_eq_coeff_zero_pow, ev_rename_some_witt_coord, hFrobEq, map_mul, ev_frobenius_lift_x_eq_coeff_zero_pow]

theorem computable_witt_bound_of_estimates : heightGapFromCover := by
  rintro ⟨J₀, hJ0Comp, hL⟩ ⟨m, s', -, hsPrimeComputable, hS⟩
  refine ⟨fun N n => J₀ (auxiliarySizeBound3 s' N) n + 8 * (N * s' N + 1), ?_, combined_witt_bound_of_estimates hL hS⟩
  have hAddComp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hPowComp : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hsucc : Computable fun N : ℕ => N + 1 := hAddComp.comp Computable.id (Computable.const 1)
  have h1 : Computable fun N => N + s' N := hAddComp.comp Computable.id hsPrimeComputable
  have h2 : Computable fun N => (s' N + 1) ^ s' N := hPowComp.comp (hsucc.comp hsPrimeComputable) hsPrimeComputable
  have h3 : Computable fun N => (s' N + 1) ^ s' N * s' N * (N + 1) :=
    hmul.comp (hmul.comp h2 hsPrimeComputable) hsucc
  have hsize : Computable (auxiliarySizeBound3 s') := hAddComp.comp h1 h3
  have h4 : Computable fun N => 8 * (N * s' N + 1) :=
    hmul.comp (Computable.const 8) (hsucc.comp (hmul.comp Computable.id hsPrimeComputable))
  exact hAddComp.comp (hJ0Comp.comp (hsize.comp Computable.fst) Computable.snd) (h4.comp Computable.fst)

end ArithmeticCore.AbelianHeights2
