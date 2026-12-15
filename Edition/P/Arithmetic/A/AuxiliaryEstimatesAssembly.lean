/- Reading edition
Collects integer log-height identities, monomial enumerations, bracketing exponent
sequences and ratio inequalities, then combines them to establish the auxiliary parameter
estimates from their component statements.
-/

module
public import P.Arithmetic.A.AuxiliaryParameterEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open ArithmeticCore.V (evaluationHom2)

namespace AuxiliaryEstimatesAssembly

theorem integerLogHeight_zero3 : integerLogHeight 0 = 0 := by
  simp [integerLogHeight]

theorem integerLogHeight_eq_log_abs2 {x : ℤ} (hx : x ≠ 0) : integerLogHeight x = Real.log |(x : ℝ)| := by
  unfold integerLogHeight
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hx

theorem integerLogHeight_mul {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : integerLogHeight (x * y) = integerLogHeight x + integerLogHeight y := by
  rw [integerLogHeight_eq_log_abs2 (mul_ne_zero hx hy), integerLogHeight_eq_log_abs2 hx, integerLogHeight_eq_log_abs2 hy, Int.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hx)) (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hy))]

theorem integerLogHeight_pow {x : ℤ} (hx : x ≠ 0) (m : ℕ) : integerLogHeight (x ^ m) = m * integerLogHeight x := by
  rw [integerLogHeight_eq_log_abs2 (pow_ne_zero m hx), integerLogHeight_eq_log_abs2 hx, Int.cast_pow, abs_pow, Real.log_pow]

theorem integerLogHeight_natCast2 {w : ℕ} (hw : 0 < w) : integerLogHeight (w : ℤ) = Real.log w := by
  rw [integerLogHeight_eq_log_abs2 (by exact_mod_cast hw.ne'), Int.cast_natCast, Nat.abs_cast]

theorem norm_natCast_eq_pow_finrank (F : Type) [Field F] [NumberField F] (w : ℕ) :
    Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
  have h := Algebra.norm_algebraMap (S := 𝓞 F) (w : ℤ)
  rw [RingOfIntegers.rank] at h
  simpa using h

theorem exists_monomial_enumeration (σ : Type) [Fintype σ] (κ : ℕ) : ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (mon : μ → σ →₀ ℕ), Function.Injective mon ∧ (∀ b, Finsupp.degree (mon b) = κ) ∧
      ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon := by
  classical
  have hmem : ∀ b : σ →₀ ℕ, b ∈ (Finset.univ.finsuppAntidiag κ : Finset (σ →₀ ℕ)) ↔ Finsupp.degree b = κ := by
    intro b
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact ⟨_, inferInstance, inferInstance, Subtype.val, Subtype.val_injective, fun b => (hmem _).1 b.2,
    fun b hb => ⟨⟨b, (hmem b).2 hb⟩, rfl⟩⟩

theorem exists_growth_sequence (A B D q : ℝ) (hq : 0 < q) : ∃ G : ℕ → ℕ, ∀ j : ℕ,
    A + (j + 1) * B + (∑ i ∈ Finset.range j, (G i : ℝ)) * D + 1 ≤ G j * q := by
  let g : ℕ → ℕ → ℕ := fun j S => ⌈(A + (j + 1) * B + (S : ℝ) * D + 1) / q⌉₊
  let S : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + g i s) j
  have hS : ∀ j, (∑ i ∈ Finset.range j, ((g i (S i) : ℕ) : ℝ)) = ((S j : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      show ((S j : ℕ) : ℝ) + ((g j (S j) : ℕ) : ℝ) = ((S j + g j (S j) : ℕ) : ℝ)
      push_cast
      ring
  refine ⟨fun j => g j (S j), fun j => ?_⟩
  rw [hS]
  have h := Nat.le_ceil ((A + (j + 1) * B + (S j : ℝ) * D + 1) / q)
  rwa [div_le_iff₀ hq] at h

theorem aux_exponent_ratio_bound {a d E K : ℕ} (hK : 2 ≤ K) {γ' J mainCoeff errorCoeff H C D : ℝ} (hIndexJ : 0 < J)
    (hu : (d * γ' + 1) * J ≤ a * mainCoeff) (hx : d * H ≤ errorCoeff + C * D) (hD : E * C * D ≤ J / 2) :
    d * (γ' + E * (H / J)) + 1 / K ≤ (a * mainCoeff + E * errorCoeff) / J := by
  rw [le_div_iff₀ hIndexJ]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hIdealLe : 1 / (K : ℝ) * J ≤ J / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have e : (d * (γ' + E * (H / J)) + 1 / K) * J = d * γ' * J + E * (d * H) + 1 / (K : ℝ) * J := by
    field_simp
  rw [e]
  have hE := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) E)
  nlinarith

theorem cumulative_bound_le_growth {c₀ a' d K : ℕ} (hK : 1 ≤ K) {G : ℕ → ℕ} {t r T W : ℝ} (hr : 0 < r) (hWLe18 : W ≤ T)
    (hG : ∀ j : ℕ, c₀ * t + (j + 1) * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) + 1 ≤ G j * (r / 4))
    (j : ℕ) : c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * (W - r / 4) + G i * (d - 1) * W) + 1 / K ≤
      G j * (d * W) := by
  have hPointwise : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W =
      a' * (W - r / 4) + G i * (d * W) - G i * (r / 4) := fun i => by ring
  have ha' : (a' : ℝ) * (W - r / 4) ≤ a' * T := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hProductBound12 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W ≤ a' * T + G i * (d * T) := by
    intro i
    rw [hPointwise]
    have h1 : (G i : ℝ) * (d * W) ≤ G i * (d * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWLe18 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (G i : ℝ) * (r / 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hsum : ∑ i ∈ Finset.range j, (((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W) ≤
      j * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ((a' : ℝ) * T + G i * (d * T)) := Finset.sum_le_sum fun i _ => hProductBound12 i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
  have hK1 : (1 : ℝ) / K ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hK
  rw [Finset.sum_range_succ, hPointwise]
  have := hG j
  nlinarith

end AuxiliaryEstimatesAssembly

open AuxiliaryEstimatesAssembly in
theorem auxiliary_estimates_from_components_holds : AuxiliaryEstimatesFromComponents := by
  intro additionLawsExistIff wide linearUpdateFrame bound point form hFormAux6 hcoeff hReduction14 γ α β σ _ _ _ _ den num e u n k d a a' κ E hn
    r hr
  obtain ⟨μ, _, _, mon, hMuBound8, hMuAux10, hMuEstimate⟩ := exists_monomial_enumeration σ κ
  obtain ⟨N, hNatDeg, -⟩ := bound γ α den
  obtain ⟨c₀, hc₀⟩ := linearUpdateFrame d N n k a a' κ E hn
  obtain ⟨C, hCNonneg, hScale4⟩ := point γ α β σ den num e u k d a E μ mon r hr
  have hPos12 : 0 ≤ C + k := by positivity
  obtain ⟨G, hG⟩ := exists_growth_sequence (c₀ * (C + k)) (a' * (r + C)) (d * (r + C)) (r / 4) (by linarith)
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  obtain ⟨K, hKeyInput, hKLarge, hK2, hKC, hFactorLe5, hKG⟩ : ∃ K : ℕ, k₀ ≤ K ∧ k ≤ K ∧ 2 ≤ K ∧ C ≤ K ∧ (k : ℝ) + d * C ≤ K ∧
      ∀ j < d, G j ≤ K := by
    refine ⟨max k₀ (max k (max 2 (max ⌈C⌉₊ (max ⌈(k : ℝ) + d * C⌉₊ (∑ i ∈ Finset.range d, G i))))),
      by simp, by simp, by simp, (Nat.le_ceil C).trans (by exact_mod_cast (by simp)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by simp)), fun j hj => ?_⟩
    have : G j ≤ ∑ i ∈ Finset.range d, G i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    exact this.trans (by simp)
  obtain ⟨rhoNorm, hCoe, hScaleAux⟩ := wide d (AuxiliaryRelationVar α β μ) (β ⊕ Bool ⊕ μ × μ) n (d + 1) K hn (by omega)
  have hOneLe2 : 0 < C + 1 := by linarith
  have hChartInv : 0 < 2 * (E : ℝ) * C + 2 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) E) hCNonneg
    nlinarith
  obtain ⟨ρ, hRhoPos, hRhoIneq, hRhoAux12, hρr, hRhoAux3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (C + 1) * ρ ≤ rhoNorm ∧ 4 * (C + 1) * ρ ≤ r ∧
      (2 * E * C + 2) * ρ ≤ 1 := by
    refine ⟨min 1 (min (rhoNorm / (C + 1)) (min (r / (4 * (C + 1))) (1 / (2 * E * C + 2)))), ?_, min_le_left _ _, ?_,
      ?_, ?_⟩
    · exact lt_min one_pos (lt_min (div_pos hCoe hOneLe2) (lt_min (div_pos hr (by linarith)) (div_pos one_pos hChartInv)))
    · rw [mul_comm, ← le_div_iff₀ hOneLe2]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by linarith)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm, ← le_div_iff₀ hChartInv]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, hRhoPos, ?_⟩
  intro F _ _ hd J γ' c z τ M hIP hγ' hzu hVanish2
  by_contra hScaledEq2
  obtain ⟨hLD, hGrowthAux3⟩ := additionLawsExistIff F
  have hDiscrBound2 : onePlusLogAbsDiscriminant F ≤ ρ * J := hIP.discr
  have hIndexJ : 0 < J := by
    by_contra h
    push Not at h
    nlinarith
  have hBasicBound : 1 ≤ d := hd ▸ Module.finrank_pos
  have hHeightZero : ∀ y : 𝓞 F, 0 ≤ logHouse y := fun y => (hGrowthAux3 y 0).2.2.2.1
  have hKeyIneq : C * onePlusLogAbsDiscriminant F ≤ r * J / 4 := by
    have h4 : C * ρ ≤ r / 4 := by nlinarith
    calc C * onePlusLogAbsDiscriminant F ≤ C * (ρ * J) := mul_le_mul_of_nonneg_left hDiscrBound2 hCNonneg
      _ = (C * ρ) * J := by ring
      _ ≤ r / 4 * J := mul_le_mul_of_nonneg_right h4 hIndexJ.le
      _ = r * J / 4 := by ring
  have hECBound : E * C * onePlusLogAbsDiscriminant F ≤ J / 2 := by
    have hENonneg : 0 ≤ (E : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hCNonneg
    have h2 : (E : ℝ) * C * ρ ≤ 1 / 2 := by nlinarith
    calc (E : ℝ) * C * onePlusLogAbsDiscriminant F ≤ E * C * (ρ * J) := mul_le_mul_of_nonneg_left hDiscrBound2 hENonneg
      _ = (E * C * ρ) * J := by ring
      _ ≤ 1 / 2 * J := mul_le_mul_of_nonneg_right h2 hIndexJ.le
      _ = J / 2 := by ring
  have hNotSmall : ∀ b : μ → 𝓞 F, (∀ i, logHouse (b i) ≤ r * J) →
      ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0 := by
    intro b hb hsum
    by_contra hNot3
    exact hScaledEq2 (form σ μ κ mon hMuBound8 hMuAux10 F (fun j => z (.inl (e j))) (r * J) b (mul_pos hr hIndexJ).le hb hNot3 hsum)
  obtain ⟨x, w, hxz, hrel, hx1, hx2, hx3, hw, hx0, hDetAux4, hxC, hLogBound12, hm, hMAux12, hP, hdeg⟩ :=
    hScale4 F hd ρ J c z τ M hRhoPos hRhoIneq hIP hNotSmall
  have hden : evaluationHom2 c (z ∘ .inl) den ≠ 0 := hIP.hDenom6
  have hxOneNe : x (.inr (.inl 1)) ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero hx0 hden
  have hxThreeNe : x (.inr (.inl 3)) ≠ 0 := by
    rw [hx3]
    exact Nat.cast_ne_zero.mpr hw.ne'
  set P := x (.inr (.inl 1)) * evaluationHom2 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det with hPEq
  have hNormAux : Algebra.norm ℤ P ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hxOneNe hden) hxThreeNe) hDetAux4)
  have hMBound := hIP.modulus.1
  have hMulNormNe : M * Algebra.norm ℤ P ≠ 0 := mul_ne_zero hMBound hNormAux
  have hIntHeightBound : integerLogHeight (M * Algebra.norm ℤ P) ≤ K * J := by
    rw [integerLogHeight_mul hMBound hNormAux]
    have h1 := hIP.modulus.2
    have h2 : integerLogHeight (Algebra.norm ℤ P) ≤ d * logHouse P := by
      rw [← hd]
      exact (hGrowthAux3 P 0).2.2.2.2.2.2.1
    have h3 := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) d)
    have h4 := mul_le_mul_of_nonneg_right hFactorLe5 hIndexJ.le
    nlinarith
  have hNormDvd2 : Algebra.norm ℤ (evaluationHom2 c (z ∘ .inl) den) ∣ M * Algebra.norm ℤ P := by
    refine Dvd.dvd.mul_left ?_ M
    rw [hPEq, map_mul, map_mul, map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨τ', hTauInl2, hTauDef3⟩ : ∃ τ' : AuxiliaryRelationVar α β μ → ℝ, (∀ l, τ' (.inl l) = τ l) ∧
      ∀ l, τ' (.inr l) = logHouse (x (.inr l)) / J :=
    ⟨Sum.elim τ fun l => logHouse (x (.inr l)) / J, fun _ => rfl, fun _ => rfl⟩
  have hTauComp3 : τ' ∘ Sum.inl = τ := funext hTauInl2
  have hsize : ∀ l, logHouse (x l) ≤ τ' l * J ∧ τ' l ≤ K ∧ 0 ≤ τ' l ∧ τ' l ≤ C + k := by
    rintro (l | l)
    · rw [hTauInl2, hxz]
      obtain ⟨h1, h2⟩ := hIP.size l
      have h0 : 0 ≤ τ l := le_of_mul_le_mul_right (by rw [zero_mul]; exact (hHeightZero _).trans h1) hIndexJ
      exact ⟨h1, h2.trans (by exact_mod_cast hKLarge), h0, by linarith⟩
    · rw [hTauDef3]
      have h1 : logHouse (x (.inr l)) / J ≤ C := by
        rw [div_le_iff₀ hIndexJ]
        exact hxC _
      exact ⟨(div_mul_cancel₀ _ hIndexJ.ne').ge, h1.trans hKC, div_nonneg (hHeightZero _) hIndexJ.le, by linarith⟩
  have hMappedForm2 : C * ρ * J ≤ rhoNorm * J := mul_le_mul_of_nonneg_right (by nlinarith) hIndexJ.le
  have hRelationAux : ∀ q, (clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree ≤ K ∧
      (∀ m, logHouse ((clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ rhoNorm * J) ∧
      eval x (clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0 :=
    fun q => ⟨by exact_mod_cast (hdeg q).1.trans hKC, fun m => ((hdeg q).2 m).trans hMappedForm2, hrel q⟩
  have hdisc : onePlusLogAbsDiscriminant F ≤ rhoNorm * J := hDiscrBound2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hIndexJ.le)
  have hN1 : Algebra.norm ℤ (x (.inr (.inl 1))) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hxOneNe
  have hzuNe : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
    intro h0
    rw [h0, integerLogHeight_zero3, mul_zero] at hzu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hγ']
  have hExpAux2 : 0 ≤ d * (γ' + E * τ' (.inr (.inl 1))) ∧ d * (γ' + E * τ' (.inr (.inl 1))) + 1 / (K : ℝ) ≤
      ((1 : ℕ) : ℝ) * (integerLogHeight (Algebra.norm ℤ (x (.inr (.inl 2)))) / J) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (add_nonneg hγ' (mul_nonneg (Nat.cast_nonneg _)
      (hsize (.inr (.inl 1))).2.2.1)), ?_⟩
    rw [Nat.cast_one, one_mul, hTauDef3, hx2, map_mul, map_pow, map_pow,
      integerLogHeight_mul (pow_ne_zero _ hzuNe) (pow_ne_zero _ hN1), integerLogHeight_pow hzuNe, integerLogHeight_pow hN1]
    exact aux_exponent_ratio_bound hK2 hIndexJ hzu hMAux12 hECBound
  have key : ∀ (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
      (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) →
      ¬ (p : ℤ) ∣ M * Algebra.norm ℤ P → K < p → ∀ i, IsLiftData p (PrimeCoordinates.PrimeFieldClosure p) n (specialize (ϕ i ∘ c) den)
        (fun l => specialize (ϕ i ∘ c) (num l)) e u (τ' ∘ .inl) γ' a a' κ E k := by
    intro p _ ϕ hnorm hNotDvd24 hPhiSpec23 i
    rw [hTauComp3]
    refine hVanish2 p (by omega) (fun h => hNotDvd24 (h.trans (dvd_mul_right _ _))) (ϕ i) ?_
    refine hFormAux6 p (PrimeCoordinates.PrimeFieldClosure p) n α β _ (ϕ i ∘ (z ∘ .inl)) hn ?_
    rw [hReduction14 γ α _ _ (ϕ i) c (z ∘ .inl) den]
    exact hcoeff F d p ϕ _ hnorm (fun h => hNotDvd24 (h.trans hNormDvd2)) i
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨b₀⟩⟩
  · obtain ⟨p, hp, ϕ, hNotDvd24, hPhiSpec23, hnorm, -⟩ := hScaleAux F hd J x
      (clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon) (fun _ => .inr (.inl 2))
      (fun _ => 1) τ' (fun _ => d * (γ' + E * τ' (.inr (.inl 1)))) (M * Algebra.norm ℤ P) hdisc
      (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) hRelationAux (fun _ _ => ⟨by show 1 ≤ K; omega, hExpAux2⟩) hMulNormNe hIntHeightBound
    obtain ⟨-, -, -, -, h, hNonzero, hhom, -⟩ := key p ϕ hnorm hNotDvd24 hPhiSpec23 ⟨0, hBasicBound⟩
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hNonzero
    obtain ⟨b, -⟩ := hMuEstimate m (by_contra fun h' => hm (hhom.coeff_eq_zero h'))
    exact hμ.elim b
  have hLogLower4 : r * J / 4 ≤ Real.log w := by
    have h1 := hm b₀ b₀
    have h2 := hHeightZero (x (.inr (.inr (.inr (b₀, b₀, true)))))
    linarith
  have hLogHouse : logHouse (x (.inr (.inl 3))) = Real.log w := by
    rw [hx3, ← Int.cast_natCast, (hGrowthAux3 0 0).2.2.2.2.2.2.2.2.2, integerLogHeight_natCast2 hw]
  have hwAux : integerLogHeight (Algebra.norm ℤ (x (.inr (.inl 3)))) = d * Real.log w := by
    rw [hx3, norm_natCast_eq_pow_finrank, hd, integerLogHeight_pow (by exact_mod_cast hw.ne'), integerLogHeight_natCast2 hw]
  have hTauLe8 : τ' (.inr (.inl 3)) = Real.log w / J := by rw [hTauDef3, hLogHouse]
  have hs0 : 0 ≤ Real.log w / J - r / 4 := by
    rw [sub_nonneg, le_div_iff₀ hIndexJ]
    linarith
  have hWLe18 : Real.log w / J ≤ r + C := by
    rw [div_le_iff₀ hIndexJ]
    exact hLogBound12
  have hTauLe5 : ∀ b i, τ' (.inr (.inr (.inr (b, i, true)))) ≤ Real.log w / J - r / 4 := by
    intro b i
    rw [hTauDef3, div_le_iff₀ hIndexJ, sub_mul, div_mul_cancel₀ _ hIndexJ.ne']
    have := hm b i
    linarith
  have hTranslatedDist : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hBasicBound
    linarith
  obtain ⟨gammaPrime, hGammaInit, hGammaStep2⟩ : ∃ gammaPrime : ℕ → ℝ, gammaPrime 0 = d * (γ' + E * τ' (.inr (.inl 1))) ∧ ∀ j, gammaPrime (j + 1) =
      c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))) :=
    ⟨fun j => match j with
      | 0 => d * (γ' + E * τ' (.inr (.inl 1)))
      | j + 1 => c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))), rfl, fun _ => rfl⟩
  have hParameterBounds2 : ∀ j < d + 1, (if j = 0 then 1 else G (j - 1)) ≤ K ∧ 0 ≤ gammaPrime j ∧ gammaPrime j + 1 / (K : ℝ) ≤
      ((if j = 0 then 1 else G (j - 1) : ℕ) : ℝ) *
        (integerLogHeight (Algebra.norm ℤ (x (.inr (.inl (if j = 0 then 2 else 3))))) / J) := by
    intro j hj
    rcases j with _ | j
    · rw [← hGammaInit] at hExpAux2
      exact ⟨by show 1 ≤ K; omega, hExpAux2⟩
    · show G j ≤ K ∧ 0 ≤ gammaPrime (j + 1) ∧
        gammaPrime (j + 1) + 1 / (K : ℝ) ≤ (G j : ℝ) * (integerLogHeight (Algebra.norm ℤ (x (.inr (.inl 3)))) / J)
      refine ⟨hKG j (by omega), ?_, ?_⟩
      · rw [hGammaStep2]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hPos12) (Finset.sum_nonneg fun i _ =>
          add_nonneg (mul_nonneg (by positivity) hs0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hTranslatedDist)
            (hsize _).2.2.1))
      · rw [hGammaStep2, hTauLe8, hwAux, mul_div_assoc]
        exact cumulative_bound_le_growth (by omega) hr hWLe18 hG j
  obtain ⟨p, hp, ϕ, hNotDvd24, hPhiSpec23, hnorm, hEvalZero⟩ := hScaleAux F hd J x
    (clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon)
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else G (j - 1)) τ' gammaPrime
    (M * Algebra.norm ℤ P) hdisc (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) hRelationAux hParameterBounds2 hMulNormNe hIntHeightBound
  have hdvd := hk₀ K hKeyInput γ α β σ μ den num e u mon τ' γ' (C + k) (Real.log w / J - r / 4) gammaPrime F c x p ϕ hnorm
    (fun i => hNatDeg _ _) hMuBound8 hMuEstimate (fun l => ⟨(hsize l).2.2.1, (hsize l).2.2.2⟩) hTauLe5
    (key p ϕ hnorm hNotDvd24 hPhiSpec23) hGammaInit.ge (fun j _ => (hGammaStep2 j).ge) hEvalZero
  have hx' : (fun l => x (.inl (.inl l))) = z ∘ .inl := funext fun l => hxz (.inl l)
  rw [hx'] at hdvd
  exact hNotDvd24 (dvd_mul_of_dvd_right hdvd M)

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
