/- Reading edition
Combines universal chart trees with auxiliary Witt polynomials to obtain a common nonzero
polynomial and compatible stage polynomials satisfying two weight bounds.
-/

module
public import P.Arithmetic.W.WittCoordinateHomogenization

@[expose] public section

noncomputable section
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core
namespace ArithmeticCore.UniformSelection.Approximation3

def chartSizeExponent (s g ρ hLogHouseBound : ℕ) : ℕ := Nat.log 2 (100 * hLogHouseBound * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s) + 1

theorem chart_size_lt_two_pow_exponent (s g ρ hLogHouseBound : ℕ) :
    100 * hLogHouseBound * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ chartSizeExponent s g ρ hLogHouseBound :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem transfer_chart_witt_polynomial {γ Φ B : Type} {s A l c W D₀ g ρ m : ℕ} (𝓜 : ImportedModel γ s Φ B) (𝒜 : AuxiliaryModel γ Φ B s A)
    (hA : IsAuxiliaryModel 𝓜 l c W D₀ 𝒜) (κ : γ → ℤ) (hκ : 𝓜.IsGradeExposed κ) (p : ℕ) [Fact p.Prime] {𝒜' : Type}
    [CommRing 𝒜'] (M : ChartTree ℤ 𝒜' s g ρ Φ B) (hfr : ∀ β i, M.fr β i = 𝓜.fr β i) (hRoot5 : M.root = 𝓜.root)
    (hNormMul : ∀ β, M.squareInterp β = M.gen (𝓜.twistedBlock β))
    (hχ : ∀ (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p (m + 1) S)
      (Θ : TruncatedWittVector p (m + 1) S), IsUnit (evalParameters κ T 𝓜.dl) → evalConstraintExpr κ T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜' →+* TruncatedWittVector p (m + 1) S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, evalParameters κ T 𝓜.dl * χ (M.gen f) = evalConstraintExpr κ T Θ (𝓜.el f))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => m + 1) (f : PrimeClassIndex B s A) (κ' : ℕ)
    (hloc : M.HasWeightedReduction p (PrimeCoordinates.PrimeFieldClosure p) (Int.castRingHom _) l m (D₀ * p ^ m) κ' Q f.1 f.exponent17 f.firstErrorBound
      (f.scalingExponent l c W * p ^ m)) :
    ∃ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1,
      R ∈ weightAtMost p _ _ 1 ((1 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      R ∈ weightAtMost p _ _ (Sum.elim 0 1) ((0 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      𝒜.CoordDual κ p (m + 1) f Q R := by
  obtain ⟨UniformPowerComparison, hConstBound3, hTrdegLe, hRadius2⟩ := hloc
  refine ⟨homogenizeWittPolynomial (D₀ * p ^ m) UniformPowerComparison, homogenize_mem_weight_at_most3 p _ _ UniformPowerComparison hConstBound3 hTrdegLe 1 1 le_rfl (fun _ => rfl)
    (fun _ => ⟨zero_le_one, le_rfl⟩), homogenize_mem_weight_at_most3 p _ _ UniformPowerComparison hConstBound3 hTrdegLe (Sum.elim 0 1) 0 zero_le_one
    (fun _ => rfl) (fun _ => ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro S _ _ x Θ Y Z β hD hW hY hDataZ hβ
  have hD0 : IsUnit (evalParameters κ (fun v => (x v).coeff 0) 𝒜.D) := by rwa [← coeff_zero_eval3]
  obtain ⟨hu0, hfNeZero2⟩ := hA.2.2.2.2 κ S (fun v => (x v).coeff 0) (Θ.coeff 0)
  obtain ⟨hIsUnit, hx0⟩ := hu0.1 hD0
  obtain ⟨degreeAndJoinDefectBounds, two_mul_I_ne_zero, lowWeightIndices, hIndepC, hIndepPair16, LinearDependence⟩ := hfNeZero2 f
  have hWNeZero : evalConstraintExpr κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) 𝓜.W = 0 := by
    have h := hW 0 (Nat.succ_pos m)
    rw [coeff_zero_eval_constraint, hA.2.1, eval_constraint_map_rename, WittVector.zero_coeff] at h
    exact h
  have hDNe : IsUnit (evalParameters κ (fun v => WittVector.truncate (m + 1) (x v)) 𝒜.D) := by
    rw [← map_specialized_eval2]
    exact is_unit_truncate_of_is_unit_coeff_zero (K := PrimeCoordinates.PrimeFieldClosure p) m hD
  obtain ⟨hut, hft⟩ := hA.2.2.2.2 κ (TruncatedWittVector p (m + 1) S) (fun v => WittVector.truncate (m + 1) (x v))
    (WittVector.truncate (m + 1) Θ)
  obtain ⟨hLtBound, -⟩ := hut.1 hDNe
  obtain ⟨-, -, -, -, hProj4, hFlatT⟩ := hft f
  have hWAux2 : evalConstraintExpr κ (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ) 𝓜.W = 0 := by
    have h := truncate_eq_of_witt_congruence hW
    rw [map_eval_constraint_expr, map_zero, hA.2.1, eval_constraint_map_rename] at h
    exact h
  obtain ⟨χ, hChiMap, hChiG0⟩ := hχ S (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ)
    hLtBound hWAux2
  have hG : ∀ a, evalParameters κ (fun i => (x (.inl i)).coeff 0) 𝓜.dl * (χ (M.gen a)).coeff 0 =
      evalConstraintExpr κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (𝓜.el a) := by
    intro a
    have h := congrArg (fun y => TruncatedWittVector.coeff 0 y) (hChiG0 a)
    simp only [truncated_mul_coeff_zero] at h
    rw [← map_specialized_eval2 (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) 𝓜.dl,
      ← map_eval_constraint_expr (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) Θ (𝓜.el a), truncate_coeff_zero2,
      truncate_coeff_zero2, coeff_zero_eval3, coeff_zero_eval_constraint] at h
    exact h
  obtain ⟨-, hinv, -⟩ := hκ S (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (fun a => (χ (M.gen a)).coeff 0) hIsUnit hWNeZero hG
  have hYNonneg : ∀ i, evalParameters κ (fun v => (x v).coeff 0) 𝒜.D * Y i =
      evalConstraintExpr κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.y f i) := by
    intro i
    have h := hY i
    rwa [coeff_zero_eval3, coeff_zero_eval_constraint] at h
  have hZPos : ∀ i, evalParameters κ (fun v => (x v).coeff 0) 𝒜.D * (Z i).coeff 0 =
      evalConstraintExpr κ (fun v => (x v).coeff 0) (evalConstraintExpr κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.exceptionRateNNReal f i)) (𝒜.extraSets f i) := by
    intro i
    have h := hDataZ i 0 (Nat.succ_pos m)
    rwa [WittVector.mul_coeff_zero, coeff_zero_eval3, coeff_zero_eval_constraint, coeff_zero_eval_constraint] at h
  have hZCoeff : (Z none).coeff 0 = (x (.inr (f, false))).coeff 0 := by
    have h := hZPos none
    rw [(hA.2.2.1 f).2, eval_constraint_zero2] at h
    exact eq_of_unit_mul_eq hD0 h hIndepPair16
  have hYAux6 : Y (.inr (.inl ())) = (x (.inr (f, true))).coeff 0 := eq_of_unit_mul_eq hD0 (hYNonneg _) two_mul_I_ne_zero
  have hYAux3 : ∀ a, Y (.inl a) = (x (.inr (f, true))).coeff 0 * (χ (M.gen a)).coeff 0 :=
    fun a => eq_mul_of_cleared_denominators hD0 hIsUnit (hYNonneg _) (degreeAndJoinDefectBounds a) (hG a)
  have hBeta : (x (.inr (f, true))).coeff 0 ^ D₀ * (x (.inr (f, false))).coeff 0 ^ f.scalingExponent l c W * β =
      (χ (M.gen (𝓜.twistedBlock f.1))).coeff 0 ^ l := by
    have h := hβ
    rw [coeff_zero_eval3, coeff_zero_eval_constraint] at h
    exact scaled_beta_eq_generator_pow hD0 hIsUnit h hIndepC (hG _)
  have ht : ∀ i, Y (.inr (.inr i)) * (Z (some i)).coeff 0 = (Z none).coeff 0 ^ f.firstErrorBound := by
    intro i
    have hz := hZPos (some i)
    rw [(hA.2.2.2.1 f i).2, eval_constraint_map_rename] at hz
    rw [hZCoeff]
    exact scaled_inverse_pair_mul_eq_pow (by omega) hD0 hIsUnit (hx0 _) (hYNonneg _) (lowWeightIndices i) hz (LinearDependence i _) (hG _) (hG _)
      (hinv _).1
  have hExpZ : WittVector.truncate (m + 1) (Z none) = WittVector.truncate (m + 1) (x (.inr (f, false))) := by
    have h := truncate_eq_of_witt_congruence (hDataZ none)
    rw [(hA.2.2.1 f).2, eval_constraint_zero2, map_mul, map_specialized_eval2, map_eval_constraint_expr, map_zero] at h
    exact eq_of_unit_mul_eq hDNe h hProj4
  have hd : ∀ i, χ (M.gen (M.fr f.1 i)) * WittVector.truncate (m + 1) (Z none) ^ (-f.exponent17 i).toNat =
      WittVector.truncate (m + 1) (Z none ^ (f.exponent17 i).toNat * Z (some i)) := by
    intro i
    have h := truncate_eq_of_witt_congruence (hDataZ (some i))
    rw [(hA.2.2.2.1 f i).2, map_mul, map_specialized_eval2, map_eval_constraint_expr, map_eval_constraint_expr, eval_constraint_map_rename] at h
    rw [hfr, map_mul, map_pow, hExpZ]
    exact scaled_coordinate_pow_identity hDNe hLtBound h (hFlatT i _) (hChiG0 _)
  have hσ : ∀ c, χ (algebraMap ℤ 𝒜' c) = WittVector.truncate (m + 1)
      (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) ((Int.castRingHom (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) c)) :=
    fun c => by simp
  have hMainBound := hRadius2 S χ (Z none) (fun i => Z (some i)) (fun i => Y (.inr (.inr i))) hσ (hZCoeff ▸ hx0 _) ht hd
  have hQx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q :=
    witt_eval_eq_of_agree_up_to (fun i j hj => by rw [hRoot5, hfr, hChiMap, coeff_out_truncate_of_lt _ hj]) Q
  rw [hQx, hNormMul, hZCoeff] at hMainBound
  have hTeichCoeffZero : (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 = (x (.inr (f, true))).coeff 0 := by
    rw [WittVector.teichmuller_coeff_zero, hYAux6]
  have hR : ev (PrimeCoordinates.PrimeFieldClosure p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) (homogenizeWittPolynomial (D₀ * p ^ m) UniformPowerComparison) =
      (x (.inr (f, true))).coeff 0 ^ (D₀ * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0)
        (wittVarEval p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))) UniformPowerComparison := by
    simp only [ev]
    rw [aeval_homogenize_witt_polynomial (D₀ * p ^ m) UniformPowerComparison hConstBound3 _ (fun a => (χ (M.gen a)).coeff 0)
      (wittVarEval p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))]
    · exact congrArg (· * _) (congrArg (· ^ (D₀ * p ^ m)) hTeichCoeffZero)
    · rintro (a | ⟨o, j⟩ | i)
      · show (WittVector.teichmuller p (Y (.inl a))).coeff 0 =
          (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 * (χ (M.gen a)).coeff 0
        rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, hYAux6, hYAux3]
      · cases o <;> rfl
      · show (WittVector.teichmuller p (Y (.inr (.inr i)))).coeff 0 = Y (.inr (.inr i))
        rw [WittVector.teichmuller_coeff_zero]
  rw [hR, Nat.add_sub_cancel]
  exact factor_beta_pow_of_unit (hx0 _) hMainBound hBeta

end ArithmeticCore.UniformSelection.Approximation3

theorem ArithmeticCore.UniformSelection.Approximation3.witt_polynomial_reduction : ArithmeticCore.UniformSelection.Approximation3.WittPolynomialReduction := by
  intro hU hLAuxiliary2 γ Φ B _ _ _ s 𝓜 hs
  obtain ⟨g, -, hUg⟩ := hU γ Φ B s 𝓜
  set c' := chartSizeExponent s g 𝓜.W.natDegree (Fintype.card B)
  have hc' : 1 ≤ c' := by
    show 1 ≤ chartSizeExponent s g 𝓜.W.natDegree (Fintype.card B)
    unfold chartSizeExponent
    omega
  refine ⟨4 * c', 27 * g * s ^ 2 * (4 * c'), by omega, fun l A 𝒜 hA κ hκ p _ hp hAMem => ?_⟩
  obtain ⟨𝒜', _, M, hfr, hRoot5, hNormMul, hχ⟩ := hUg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, hQNonneg, hDegBound2, hQSpec22⟩ := hLAuxiliary2 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    (chart_size_lt_two_pow_exponent _ _ _ _)
  have hpPow : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : PrimeClassIndex B s A, ∃ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ weightAtMost p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ weightAtMost p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.CoordDual κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.HasWeightedReduction p (PrimeCoordinates.PrimeFieldClosure p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.exponent17
        f.firstErrorBound (f.scalingExponent l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have hConstEq : f.firstErrorBound = 0 := by simp [PrimeClassIndex.firstErrorBound, hk]
        by_cases he : f.exponent17 = 0
        · have hN : f.scalingExponent l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [PrimeClassIndex.scalingExponent, hk,      he]
          rw [hConstEq, hN, zero_mul, he]
          exact (hQSpec22 f.1).1
        · have hN : f.scalingExponent l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.exponent17 i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [PrimeClassIndex.scalingExponent, hk,      he]
          rw [hConstEq, hN]
          refine (hQSpec22 f.1).2.1 f.exponent17 ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast hAMem
          rw [abs_lt]
          simp only [PrimeClassIndex.exponent17]
          constructor <;> linarith [hb.1,   hb.2]
      · have hConstEq : f.firstErrorBound = 1 := by simp [PrimeClassIndex.firstErrorBound, hk]
        have hN : f.scalingExponent l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [PrimeClassIndex.scalingExponent, hk]
        rw [hConstEq, hN]
        exact (hQSpec22 f.1).2.2 f.exponent17
    obtain ⟨R, h1, h2, h3⟩ := transfer_chart_witt_polynomial 𝓜 𝒜 hA κ hκ p M hfr hRoot5 hNormMul (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff hpPow.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff hpPow.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, hQNonneg, ?_, hR⟩
  refine mem_weightAtMost_iff.2 fun e he => (mem_weightAtMost_iff.1 hDegBound2 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith
