/- Reading edition
Formulates a Witt vector determinant vanishing criterion and combines it with
specialization bounds and a real inequality to establish an auxiliary parameter estimate.
-/

import P.NumberFields.E.ExplicitInequalityStatements
import P.Vojta.F.FixedDegreeMonomialsAndClearing
import P.NumberFields.B.BalancedFactorsAndWittReindexing
import P.Vojta.F.FrobeniusRelationsAndHouseBounds
import P.Arithmetic.A.AuxiliaryRelationsAndWittDenominators

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.ClearedSubstitutionBounds
open MvPolynomial NumberField Module ArithmeticCore.V
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize)
open ArithmeticCore.V.Vojta (Bounded2)
open ArithmeticCore.V.Vojta.TransferCertificate.ClearedMonomialBounds (bounded_X bounded_sub bounded_monomial_one2)
open ArithmeticCore.V.Vojta.Size2.MonicRootAddMulBound (bounded_add2 bounded_mul26 bounded_mono92)
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.HypersurfaceHeightBound (bounded_rename22)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.AuxiliaryPolynomials2 (specialize_rename specialize_rename_inr)

variable {γ α β σ μ : Type}

def clearedMonomial (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem eval_cleared_monomial {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (clearedMonomial den num e E mon q) =
      clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : AuxiliaryRelationVar α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have hAdd2 : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hPowBound8 : ∀ (P : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  have hSpecializeOne : specialize c (1 : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [clearedMonomial, clearedSubstitution, hsub, hmul, hX, specialize_rename]
  · simp only [clearedMonomial, clearedSubstitution, hsub, hAdd2, hmul, hPowBound8, hSpecializeOne, hX, specialize_rename]
  · simp only [clearedMonomial, clearedSubstitution, hsub, hAdd2, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ AuxiliaryRelationVar α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr]
    simp

theorem bounded_one {τ : Type} : Bounded2 0 (1 : MvPolynomial τ ℤ) := by
  have h := bounded_monomial_one2 (τ := τ) 0
  simpa using h

theorem bounded_pow {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded2 g P) (m : ℕ) :
    Bounded2 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (bounded_one (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded_mul26 ih hP

theorem specialize_den_num_relation (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l))
    (hE : E ≤ g) (hMon : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded2 (g * g + g + 4) (clearedMonomial den num e E mon q) := by
  have hMulELeMulG : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [clearedMonomial]
    exact bounded_mono92 (by omega) (bounded_sub (bounded_mul26 (bounded_rename22 _ hden) (bounded_X _))
      (bounded_mono92 (by omega) (bounded_rename22 _ (hnum l))))
  · simp only [clearedMonomial]
    have h1 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_pow (bounded_rename22 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := bounded_add2 (bounded_mono92 (Nat.zero_le (1 + g * E)) bounded_one) h1
    exact bounded_mono92 (by omega) (bounded_sub
        (bounded_mono92 (by omega : 1 ≤ 1 + g * E + 1) (bounded_X _)) h2)
  · simp only [clearedMonomial]
    have h1 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_rename22 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_monomial_one2 (mon i)))
    have h2 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ AuxiliaryRelationVar α β μ))
    have h3 := bounded_add2 (bounded_mono92 (by have := hMon i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (bounded_mono92 (by omega : 1 + 1 ≤ g + 1) h2)
    exact bounded_mono92 (by nlinarith) (bounded_sub
        (bounded_mono92 (by omega : 1 ≤ g + 1 + 1) (bounded_X _)) h3)

theorem map_specialize {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem logNorm_natCast {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    logNorm2 (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F)
        (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold logNorm2 ArithmeticCore.integerLogHeight
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeff_zero_ne_zero_of_is_unit3 {p : ℕ} [Fact p.Prime] {x : ResidueClosureWittVectors p} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.ClearedSubstitutionBounds

end

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.AuxiliaryParameterBounds2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize IsLiftData hasSmallHomogeneousRelation period_height_bounds)
open ArithmeticCore.V.Vojta (Bounded2 Good)
open ArithmeticCore.V.Vojta.TransferCertificate (SpecializationDegreeAndLogHouseBounds)
open ArithmeticCore.V.Vojta.TransferCertificate.ClearedMonomialBounds (FixedDegreeExponent)
open ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates (homogeneous_relation_of_monomial_sum specialization_evaluation_naturality denominator_frobenius_power_ne_zero)
open ArithmeticCore.Variants2.Constants2.AuxiliaryParameterEstimates.LogHouseEstimates (logHouse_one2 logHouse_natCast logHouse_pow_le logHouse_monomial_le
  logHouse_det_le)
open Fintype (card)
open ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension.BoundedFactorization (log_norm_mul_of_ne_zero log_norm_le_log_house)
open ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.ClearedSubstitutionBounds (clearedMonomial eval_cleared_monomial specialize_den_num_relation
  map_specialize logNorm_natCast coeff_zero_ne_zero_of_is_unit3)

def determinantVanishingCriterion (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (ResidueClosureWittVectors p)) (num : β → MvPolynomial α (ResidueClosureWittVectors p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        IsLiftData p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : AuxiliaryRelationVar α β μ → ResidueClosureWittVectors p,
      vanishesOnWittNullSpace p n 3 k' x (clearedSubstitution den num e E mon) (auxSlotVar u) (auxSlotWeight a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def uniformWittVanishing (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F))
      (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logDegreeDiscScale (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) → M ≠ 0 →
        logNorm2 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* ResidueClosureWittVectors p), IsUnit (σ M) ∧ k < p ∧
      vanishesOnWittNullSpace p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

theorem auxiliary_gamma_bound {c a' Γ s L J r₀ ε W g ι : ℝ} (hIndexJ : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (hSLeW : s ≤ W) (ha' : 0 ≤ a') (hGammaNonneg17 : 0 ≤ Γ)
    (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ hIndexJ]; linarith
  have hGammaHalf : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by
    rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have hMulLe : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have hGammaMulLe := mul_le_mul_of_nonneg_left e2 hGammaNonneg17
  have hDistrib2 : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith

set_option maxHeartbeats 1600000 in
theorem auxiliary_parameter_estimate (additionLawsExistIff : heightScaleProperties) (cancel : largeNormTranslate) {G : ℕ → ℕ} (hG : Good G)
    (bound : SpecializationDegreeAndLogHouseBounds G) (short : SimultaneousIntegralApproximation2 G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (FixedDegreeExponent σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : determinantVanishingCriterion G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (FixedDegreeExponent σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (FixedDegreeExponent σ κ)) + k + G g * (k + 1) +
      card (FixedDegreeExponent σ κ) * (W + G (card (FixedDegreeExponent σ κ))) +
          (card (FixedDegreeExponent σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (hRhoBound2 : uniformWittVanishing G (AuxiliaryRelationVar α β (FixedDegreeExponent σ κ))
        (β ⊕ Unit ⊕ FixedDegreeExponent σ κ × FixedDegreeExponent σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (hGrowth3 : G (card (AuxiliaryRelationVar α β (FixedDegreeExponent σ κ)) +
      card (β ⊕ Unit ⊕ FixedDegreeExponent σ κ × FixedDegreeExponent σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (hRhoLeOne4 : ρ ≤ 1) (hRhoSmall : ρ * (2 * g * (G (card (FixedDegreeExponent σ κ)) + 1)) ≤ 1)
    (hRhoGLe : ρ * G (g * g + g + 4) ≤ ρ') (hRhoLe13 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      IntegralPresentationData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm2 (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* ResidueClosureWittVectors p), k < p → IsUnit (s M) →
        denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        IsLiftData p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      hasSmallHomogeneousRelation κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' hPrimary hSecondary
  by_contra hno
  set μ := FixedDegreeExponent σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := period_height_bounds F
  obtain ⟨hfE, hSL⟩ := additionLawsExistIff F
  have hOneLeF : 1 ≤ fieldConstant2 F := hfE ▸ (hSL 1).1
  have hFLeRhoJ : fieldConstant2 F ≤ ρ * J := by rw [← hfE]; exact ((hSL 1).2.2 B hB1).trans hP.transferCost
  have hJPos : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hRhoMulJLeJ : ρ * J ≤ J := mul_le_of_le_one_left hJPos.le hRhoLeOne4
  have hOneLeRhoJ : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hFLeJ : fieldConstant2 F ≤ J := by linarith
  have hR0Eq : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have hR0Pos : 0 < r₀ := by rw [hR0Eq]; positivity
  have hR0LeOne : r₀ ≤ 1 := by rw [hR0Eq, div_le_one (by positivity)]; exact_mod_cast hg
  have hHouseNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, logHouse (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 hJPos.le)
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right hJPos).1
      ((hHouseNonneg _).trans (hP.size l).1)
  have hGBound := hG.add_two_le_growth (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have hALeK : a ≤ k' := by omega
  have hGammaLeK : Γ ≤ k' := by omega
  have hQuadLeK : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have hSumLeK : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 hSumLeK
  have hOneLeK : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hOneLeK
  have hWEq : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have hGammaEq : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with hyDef2
  have hy : ∀ i, logHouse (y i) ≤ κ * k * J := fun i => by
    have h := logHouse_monomial_le period_height_bounds i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, logHouse (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra hNonzero
    exact hno (homogeneous_relation_of_monomial_sum σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc hNonzero hsum)
  obtain ⟨C, hCLeCs, hC⟩ := short μ
  have hCsNonneg : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have hFNonneg : 0 ≤ fieldConstant2 F := by linarith
  have hCMulLe : C * fieldConstant2 F ≤ cs * fieldConstant2 F := mul_le_mul_of_nonneg_right hCLeCs hFNonneg
  have hCsRhoLe : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hRhoSmall hR0Pos.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have hCsFLe : (cs : ℝ) * fieldConstant2 F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hFLeRhoJ hCsNonneg
    have h2 := mul_le_mul_of_nonneg_right hCsRhoLe hJPos.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have hR0JNonneg : 0 ≤ r₀ * J := by positivity
  set heightBudget : ℝ := r₀ * J + κ * k * J + cs * fieldConstant2 F with hwX
  have hBudgetNonneg : 0 ≤ heightBudget := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * fieldConstant2 F := mul_nonneg hCsNonneg hFNonneg
    linarith
  set w : ℕ := ⌈Real.exp heightBudget⌉₊ with hwDef
  have hOneLeExp : 1 ≤ Real.exp heightBudget := Real.one_le_exp hBudgetNonneg
  have hExpLeW : Real.exp heightBudget ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast hOneLeExp.trans hExpLeW
  have hwPos : (0 : ℝ) < w := by exact_mod_cast hw1
  have hBudgetLeLog : heightBudget ≤ Real.log w := (Real.log_exp heightBudget).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) hExpLeW)
  have hLogLeBudget : Real.log w ≤ heightBudget + 1 := by
    have hWLtExp : (w : ℝ) < Real.exp heightBudget + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (heightBudget + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos heightBudget).le
      linarith
    exact (Real.log_le_log hwPos h2).trans (Real.log_exp _).le
  have hCsFLeCsJ : (cs : ℝ) * fieldConstant2 F ≤ cs * J := mul_le_mul_of_nonneg_left hFLeJ hCsNonneg
  have hR0JLeJ : r₀ * J ≤ J := mul_le_of_le_one_left hJPos.le hR0LeOne
  have hLogLeWJ : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [hWEq]; ring
    linarith only [hLogLeBudget, hwX, hR0JLeJ, hCsFLeCsJ, hJ1, h]
  have hHouseW : logHouse (w : 𝓞 F) = Real.log w := by
    have h := logHouse_natCast (F := F) period_height_bounds w
    rw [h]
    unfold ArithmeticCore.integerLogHeight
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hTVSpec, hb⟩ := hC F y w (r₀ * J) (κ * k * J) hR0JNonneg hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with hMm
  have hmm : ∀ b i, logHouse (mm b i) ≤ Real.log w - r₀ * J + cs * fieldConstant2 F := fun b i => by
    linarith [(hb b i).1]
  have hMmHouse : ∀ b i, logHouse (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, hLogLeWJ, hCsFLeCsJ, hR0JNonneg, h]
  have hTHouse : ∀ b, logHouse (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have hVHouse : ∀ b i, logHouse (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := evalParamsVars c (z ∘ Sum.inl) den with hDDef
  have hKJNonneg : (0 : ℝ) ≤ k * J := by positivity
  have hJLeKJ : J ≤ (k + 1) * J := by linarith only [hKJNonneg, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have hOneLeKJ : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans hJLeKJ
  have hDBound2 : logHouse D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) hOneLeKJ
        (fun j => (hP.small j).trans (hRhoMulJLeJ.trans hJLeKJ))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [hJPos, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have hC0KJNonneg : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have hTwoFLe : 2 * fieldConstant2 F ≤ (c₀ * k + 2) * J := by linarith only [hFLeJ, hC0KJNonneg, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.hDenNeZero2) hTwoFLe
  set U := 1 + a0 * D ^ E with hUDef2
  have hUle : logHouse U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [logHouse_one2 period_height_bounds, max_eq_right (hHouseNonneg _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (logHouse_pow_le period_height_bounds D E).trans (mul_le_mul_of_nonneg_left hDBound2 (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have hC0KJLe : (c₀ * k + 1) * J ≤ logNorm2 U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : AuxiliaryRelationVar α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with hxDef
  have hWJLe : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have hK2Mul := mul_le_mul_of_nonneg_right hK2 hJPos.le
  have hHouseInr : ∀ l, logHouse (x (.inr l)) ≤ k' * J := by
    have hK1Mul := mul_le_mul_of_nonneg_right hK1 hJPos.le
    have hDistrib : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have hCsJNonneg : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show logHouse a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, hK1Mul, hJ1, this]
      · exact hUle.trans hK1Mul
      · show logHouse (w : 𝓞 F) ≤ k' * J
        rw [hHouseW]
        linarith only [hLogLeWJ, hWJLe, hK2Mul, hDistrib, hCsJNonneg]
    · show logHouse (t b) ≤ k' * J
      linarith only [hTHouse b, hK2Mul, hDistrib, hCsJNonneg]
    · show logHouse (v b i) ≤ k' * J
      linarith only [hVHouse b i, hK2Mul, hDistrib, hCsJNonneg]
    · show logHouse (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [hMmHouse b i, hK2Mul, hDistrib, h, hWJLe]
  set tauExt : AuxiliaryRelationVar α β μ → ℝ := Sum.elim τ fun l => logHouse (x (.inr l)) / J with hTauExt
  have hHouseTau : ∀ l, logHouse (x l) ≤ tauExt l * J ∧ tauExt l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ hJPos.ne').symm.le, (div_le_iff₀ hJPos).2 (hHouseInr l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (AuxiliaryRelationVar α β μ) (𝓞 F) :=
    fun q => specialize c (clearedMonomial den num e E (Subtype.val : μ → σ →₀ ℕ) q) with hSpecialize
  have hEvalSpecialize : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = evalParamsVars c (z ∘ Sum.inl) f := fun f =>
    specialization_evaluation_naturality γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hRels : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, logHouse ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (AuxiliaryRelationVar α β μ) (clearedMonomial den num e E Subtype.val q) (g * g + g + 4)
      (specialize_den_num_relation den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans hQuadLeK, fun a => ((hbq.2 F c (ρ * J) hOneLeRhoJ hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hRhoGLe hJPos.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (clearedMonomial den num e E Subtype.val q)) = 0
      rw [eval_cleared_monomial]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [hEvalSpecialize, hEvalSpecialize, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [hEvalSpecialize]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set scaleChain : ℝ := (Real.log w - r₀ * J + cs * fieldConstant2 F) / J with hScaleEq12
  have hScaleNonneg : 0 ≤ scaleChain := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * fieldConstant2 F := mul_nonneg hCsNonneg hFNonneg
    exact div_nonneg (by linarith only [hBudgetLeLog, hwX, h1, h2]) hJPos.le
  have hScaleLeW : scaleChain ≤ W := by
    rw [hScaleEq12, div_le_iff₀ hJPos]
    linarith only [hLogLeWJ, hCsFLe, hR0JNonneg]
  set scaleSeq : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * scaleChain with hPiecewiseDef
  have hChainBounds : ∀ j < 3, auxSlotWeight a Γ j ≤ k' ∧ 0 ≤ scaleSeq j ∧
      scaleSeq j + 1 / k' ≤ auxSlotWeight a Γ j * (logNorm2 (x (auxSlotVar u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (logNorm2 U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ hJPos]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) hJPos.le
      linarith only [this, hC0KJLe]
    · refine ⟨hALeK, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (logNorm2 (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ hJPos]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') hJPos.le
      linarith only [this, hPrimary]
    · refine ⟨hGammaLeK, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * scaleChain by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * scaleChain + 1 / k' ≤ (Γ : ℝ) * (logNorm2 (w : 𝓞 F) / J)
      rw [logNorm_natCast w hw1]
      exact auxiliary_gamma_bound hJPos hScaleEq12 hCsFLe hScaleLeW (Nat.cast_nonneg _) (Nat.cast_nonneg _) hGammaEq hr₀ hinv
  have hProdNeZero : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.hDenNeZero2) hTVSpec
  have hHouseProd : logNorm2 (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [log_norm_mul_of_ne_zero (mul_ne_zero hP.modulus.1 hP.hDenNeZero2) hTVSpec, log_norm_mul_of_ne_zero hP.modulus.1 hP.hDenNeZero2]
    have h1 := hP.modulus.2
    have h2 := (log_norm_le_log_house D).trans hDBound2
    have h3 := (log_norm_le_log_house _).trans (logHouse_det_le period_height_bounds (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => hMmHouse b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right hSumLeK hJPos.le
    have hSumMulJ : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, hSumMulJ]
  have hTotalBound2 : logDegreeDiscScale (G (card (AuxiliaryRelationVar α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k')) F ≤
      ρ' * J :=
    ((hSL _).2.2 B hGrowth3).trans (hP.transferCost.trans (mul_le_mul_of_nonneg_right hRhoLe13 hJPos.le))
  obtain ⟨p, hp, σ', hunit, hkp, hPSpec⟩ := hRhoBound2 F J x rels (auxSlotVar u) (auxSlotWeight a Γ) tauExt scaleSeq
    (M * D * (Matrix.of mm).det) hTotalBound2 hHouseTau hRels hChainBounds hProdNeZero hHouseProd
  have hUnitDDet : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have hUnitD : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) hUnitDDet
  have hUnitM : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have hEvalDen : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    specialization_evaluation_naturality γ α _ _ σ' c (z ∘ Sum.inl) den
  have hSpecBound := denominator_frobenius_power_ne_zero p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [hEvalDen]; exact coeff_zero_ne_zero_of_is_unit3 hUnitD)
  have hK := hSecondary p σ' (lt_of_le_of_lt hkk' hkp) hUnitM hSpecBound
  have hMapRels : (fun q => MvPolynomial.map σ' (rels q)) =
      clearedSubstitution (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (clearedMonomial den num e E Subtype.val q)) = _
      rw [map_specialize, eval_cleared_monomial]
  rw [hMapRels] at hPSpec
  have hTauExtNonneg : ∀ l, 0 ≤ tauExt l := by
    rintro (l | l)
    · exact hTauNonneg l
    · exact div_nonneg (hHouseNonneg _) hJPos.le
  have hTauLeScale : ∀ b i, tauExt (.inr (.inr (.inr (b, i, true)))) ≤ scaleChain := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) hJPos.le
  have hZeroTerm := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val tauExt γ' k scaleChain scaleSeq ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hTauExtNonneg (fun l => (hP.size l).2) hTauLeScale hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) hPSpec
  have hDetMap2 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hEvalEqD : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := hEvalDen
  rw [hEvalEqD, hDetMap2, ← map_mul] at hZeroTerm
  exact coeff_zero_ne_zero_of_is_unit3 hUnitDDet hZeroTerm

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2.AuxiliaryParameterBounds2

end
