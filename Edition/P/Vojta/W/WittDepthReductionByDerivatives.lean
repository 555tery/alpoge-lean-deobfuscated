/- Reading edition
Reduces Witt coordinate depths inductively to obtain a nonzero homogeneous polynomial
whose Frobenius lift belongs to a bounded derivative ideal in sufficiently large
characteristic.
-/

module

public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.A.AffineDehomogenizationElimination
public import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.WittConstruction.TruncCongr ArithmeticCore.V.WittConstruction.Affine
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

section elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
private theorem frobeniusLift_X (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    wittFrobeniusSubstitution p dep K (X l) = X (PolynomialElimination.map_const_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [wittFrobeniusSubstitution, aeval_X, ← PolynomialElimination.witt_variable_coeff_of_lt (p := p) (PolynomialElimination.map_const_bot h0 l)]
  rfl

private theorem homogeneous_preimage_of_depth_one [Finite ι] (h1 : ∀ l, dep l = 1) {Q : CoordPolynomial K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      wittFrobeniusSubstitution p dep K h = Q := by
  have := Fintype.ofFinite ι
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := PolynomialElimination.exists_preimage_of_support_in_range (frobeniusLift_X (p := p) h0) (R := Q) fun b _ =>
    PolynomialElimination.exists_up_of_ne_zero (fun l l' hl => congrArg (fun w : CoordIndex dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl
        (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hHNeZero : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hSupportWeightEq : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← PolynomialElimination.indexWeight_up_base (p := p) h0]
    exact mem_exactWeight_iff.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hHNeZero
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hHNeZero, fun b hb => ?_, hSupportWeightEq a ha, hh⟩
  exact_mod_cast (hSupportWeightEq b (mem_support_iff.2 hb)).trans (hSupportWeightEq a ha).symm

private theorem reduce_depth_in_derivative_ideal [Finite ι] [DecidableEq ι] [CharP K p] [Infinite K] {l : ι}
    (hl : 2 ≤ dep l) {Q : CoordPolynomial K dep} {γ : ℝ} {N : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ)
    (hN : γ ≤ N) (hp : N < p) :
    ∃ (Q' : CoordPolynomial K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ exactWeight p _ K 1 γ' ∧
      γ' ≤ ((N + 1) * N : ℕ) ∧ frobeniusDepthLift p dep _ K Q' ∈ derivativeIdeal p 2 Q := by
  have := Fintype.ofFinite ι
  let y : CoordIndex dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hGammaQ, hle₁, hBoundQ, hs₁⟩ :=
    exists_eliminant_top_coord hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := descend_of_top_coord_absent hy hy0 hQ₁ hGammaQ hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := PolynomialElimination.weight_nonneg_of_ne_zero hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact derivative_ideal_le_of_mem hBoundQ hD'

end elimination

private theorem homogeneous_lift_in_derivative_ideal (S N : ℕ) (p : ℕ) [Fact p.Prime] (hp : (N + 1) ^ 2 ^ S < p)
    (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] (dep : ι → ℕ)
    (Q : CoordPolynomial K dep) (γ : ℝ) (h0 : ∀ l, 1 ≤ dep l) (hS : ∑ l, (dep l - 1) ≤ S) (hQ : Q ≠ 0)
    (hγ : Q ∈ exactWeight p dep K 1 γ) (hN : γ ≤ N) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ (N + 1) ^ 2 ^ S ∧
      wittFrobeniusSubstitution p dep K h ∈ derivativeIdeal p (2 * S) Q := by
  classical
  induction S generalizing N dep Q γ with
  | zero =>
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := homogeneous_preimage_of_depth_one h1 hQ hγ
    refine ⟨h, δ, hh, hδ, ?_, PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
    have : δ ≤ N := Nat.cast_le.1 (hUpper8.trans_le hN)
    simp only [pow_zero, pow_one]
    omega
  | succ S ih =>
    have hNLeMul : N + 1 ≤ (N + 1) ^ 2 ^ (S + 1) := Nat.le_self_pow (by positivity) _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := homogeneous_preimage_of_depth_one h1 hQ hγ
      have : δ ≤ N := Nat.cast_le.1 (hUpper8.trans_le hN)
      exact ⟨h, δ, hh, hδ, by omega, PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hLogTwo3 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := reduce_depth_in_derivative_ideal hLogTwo3 hQ hγ hN (by omega)
    obtain ⟨hle, hDepthBound, hS'⟩ := PolynomialElimination.decrement_depth_props h0 hLogTwo3 hS
    have hStep17 : ((N + 1) * N + 1) ^ 2 ^ S ≤ (N + 1) ^ 2 ^ (S + 1) := by
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; nlinarith [Nat.zero_le N]) _
    obtain ⟨h, δ, hh, hδ, hDeltaLeKappa, hb⟩ :=
      ih ((N + 1) * N) (hStep17.trans_lt hp) _ Q' γ' hDepthBound hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, hDeltaLeKappa.trans hStep17, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depth_lift_frobenius_lift hle hDepthBound h, h2]
    exact derivative_ideal_le_of_mem hD (depth_lift_mem_derivative_ideal hle hb)

private theorem third_iterate_le_jump {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : G^[3] b ≤ jump2 G b := by
  have auxiliaryBlockCompatibility : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 x
    change x ≤ G x
    omega
  have hmono := Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility
  refine hmono ?_ b
  have h1 : G^[1] b ≤ G^[99] b := hmono (by norm_num) b
  have h2 : 2 ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 := hG.2 b
  simp only [Function.iterate_one] at h1
  omega

private theorem elimination_cost_le_third_iterate {G : ℕ → ℕ} (hG : Good G) (s n k : ℕ) :
    (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) + 2 * (s + 1) * n ≤ G^[3] (s + n + k) := by
  set b := s + n + k
  set y := G b
  set z := G y
  have hy : (b + 2) ^ (b + 2) ≤ y := hG.2 b
  have hz : (y + 2) ^ (y + 2) ≤ z := hG.2 y
  have hw : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have hb2 : (b + 2) ^ 2 ≤ y := (Nat.pow_le_pow_right (by omega) (by omega)).trans hy
  have hyz : 2 ^ y ≤ z := (Nat.pow_le_pow_left (by omega) _).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hz)
  have hy2 : (y + 2) ^ 2 ≤ z := (Nat.pow_le_pow_right (by omega) (by omega)).trans hz
  have hsq : ∀ u v, u ≤ b + 2 → v ≤ b + 2 → u * v ≤ y := fun u v hu hWitness =>
    (Nat.mul_le_mul hu hWitness).trans ((sq (b + 2)).symm.le.trans hb2)
  have hS : (s + 1) * (n - 1) ≤ y := hsq _ _ (by omega) (by omega)
  have hN : n * k ≤ y := hsq _ _ (by omega) (by omega)
  have hsn : (s + 1) * n ≤ y := hsq _ _ (by omega) (by omega)
  have hPowBound8 : (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) ≤ (z + 1) ^ z :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by omega) hS).trans hyz))
  have hSizeLe14 : 2 * (s + 1) * n ≤ z := by
    have h1 : 2 * (s + 1) * n = 2 * ((s + 1) * n) := by ring
    have h2 : 2 * y ≤ (y + 2) ^ 2 := by nlinarith
    omega
  have hlast : (z + 1) ^ z + z ≤ (z + 2) ^ (z + 2) := by
    have h1 : (z + 1) ^ z ≤ (z + 2) ^ z := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (z + 2) ^ z := Nat.one_le_pow _ _ (by omega)
    calc (z + 1) ^ z + z ≤ (z + 2) ^ z + (z + 2) ^ z * z :=
          add_le_add h1 (Nat.le_mul_of_pos_left z h2)
      _ = (z + 2) ^ z * (z + 1) := by ring
      _ ≤ (z + 2) ^ z * (z + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (z + 2) ^ (z + 2) := by ring
  exact (show _ ≤ (z + 2) ^ (z + 2) by omega).trans hw

theorem witt_elimination_of_clearing : derivativeIdealLiftStep := by
  intro clear G G' hG s n k hn
  have hGood : Good G := hG.1
  set κ := (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1))
  refine ⟨κ + 2 * (s + 1) * n, (elimination_cost_le_third_iterate hGood s n k).trans
    ((third_iterate_le_jump hGood _).trans (hG.2 _)), fun p _ hp K _ _ _ Q hQNonneg hQCondition => ?_⟩
  classical
  obtain ⟨Qs, hQsDeg, hClosed4⟩ := clear p K (Fin s) n k Q hn hQCondition
  have hEvalQs : ev K _ (affineChart p K s n) Qs = Q := by
    have h1 := hClosed4 (JetCoeffIndex K n (Fin s)) 1 (wittVariables p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_witt_variables] at h1
    exact h1
  have hQsNeZero : Qs ≠ 0 := fun h => hQNonneg (by rw [← hEvalQs, h, map_zero])
  obtain ⟨h, δ, hhNonneg2, hhom, hDeltaLeKappa, hDFamily⟩ := homogeneous_lift_in_derivative_ideal ((s + 1) * (n - 1)) (n * k) p
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ)
    (fun _ => hn) (by simp) hQsNeZero hQsDeg le_rfl
  have hHomFamilyBound := mem_span_derivative_products hQsDeg (homogeneous_lift_exactWeight (fun _ => hn) hhom) hDFamily
  obtain ⟨T, hT⟩ : ∃ T : Set (JetCoeffIndex K n (Fin s)), T = {x | ∃ J : WittMultiIndex fun _ : Fin s => n,
      indexWeight p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weightAtMost p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} :=
    ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : WittMultiIndex fun _ : Option (Fin s) => n, indexWeight p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weightAtMost p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (affineChart p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : indexWeight p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := weight_le_of_indexWeight_le (p := p) hn hI'
    obtain ⟨t, c, hExp, hc⟩ := affine_coeff_weight_bound (k := k)
      (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1) (Nat.succ_pos _) hClosed4 I
      (by push_cast at hw ⊢; linarith)
    rw [map_mul, hExp, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hCoeffZero31 : c J = 0
    · rw [hCoeffZero31, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hCoeffZero31
    have hA' : A ∈ weightAtMost p _ K 1 (κ : ℝ) :=
      mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hA a ha).trans (by exact_mod_cast hDeltaLeKappa)
    have h1 : c J ∈ weightAtMost p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) :=
      coeff_mem_weightAtMost hn hcF (hJI.trans hw)
    have h2 := mul_mem_weightAtMost h1 (ev_affineChart_mem_weightAtMost hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (indexWeight_le_of_weight_le hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (affineChart p K s n) A,
      mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (affineChart p K s n) (wittFrobeniusSubstitution p (fun _ : Option (Fin s) => n) K h) ∈
      Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (affineChart p K s n)).toLinearMap)).2 ?_ hHomFamilyBound
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_affineChart_frobeniusLift hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : WittMultiIndex fun _ : Fin s => n, indexWeight p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weightAtMost p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : JetCoeffIndex K n (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J hIndexJ A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, dehomogenize7 K s h, dehomogenize_ne_zero hhom hhNonneg2,
    (totalDegree_dehomogenize_le hhom).trans (hDeltaLeKappa.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hIndexJ i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end ArithmeticCore.V.Vojta.TransferCertificate
