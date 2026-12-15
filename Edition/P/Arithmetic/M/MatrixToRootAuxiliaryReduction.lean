/- Reading edition
Combines moving coordinate identities, derivative support estimates, weight conversion,
and root constraint stability to reduce auxiliary family existence to matrix and
elimination bounds.
-/

import P.Arithmetic.E.ExplicitWittEliminationParameters
import P.CoordinateModels.P.PerturbedEvaluationDivisibility
import P.CoordinateModels.S.SectorMatrixVanishingOrder

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def MovingCoordinatesActionFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    CoordinateFamily.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (wittShear p K m θ e) =
      WittAuxiliary.act2 (parameterMatrix θ)
        ![CoordinateFamily.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (wittVariables p (constantDepth 3 (m + 1)) K) 1 ^ e *
            CoordinateFamily.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (wittVariables p (constantDepth 3 (m + 1)) K) 2,
          CoordinateFamily.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (wittVariables p (constantDepth 3 (m + 1)) K) 0]

def MovingDerivativeExponentBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : CoordPolynomial K (constantDepth 2 (m + 1))),
    WittAuxiliary.AuxVar (fun v => parameterMatrix (θ v)) m μ₁ μ₂ T (rename (fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : WittMultiIndex (constantDepth 2 (m + 1))) (a : WittMultiIndex (constantDepth 3 (m + 1))),
      a ∈ (ev K _ (wittShear p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * SectorVanishing.wt p I ≤ a (parameterCoord m)

def IndexWeightSlotWeightFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))),
    indexWeight p 1 a = (Finsupp.weight (WittAuxiliary.slotVectorWeight p) (a.mapDomain fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1) :
            ℝ) / (p : ℝ) ^ m

def MatrixToRootAuxiliaryExistence : Prop := ∀ q c m l : ℕ, MatrixAuxiliaryExistence 2 q c m l → NonzeroRootConstraintExists q (c + 2) m l

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def RootConstraintDerivativeStability : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (I : WittMultiIndex (constantDepth 2 (m + 1))),
    P ∈ rootConstraintSpace p K m θ r l T s → 2 * (m + 1) * indexWeight p 1 I ≤ T →
        D p K I P ∈ rootConstraintSpace p K m θ r l T (s + 1)

def ExactWeightRootComponentExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))), P ∈ rootConstraintSpace p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : CoordPolynomial K (constantDepth 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ rootConstraintSpace p K m θ r l T s ∧
        P₁ ∈ exactWeight p _ K 1 γ

def RootAuxiliaryFromConstraintsAndElimination : Prop :=
  ∀ q s m l κ : ℕ, NonzeroRootConstraintExists q s m l → BoundedDerivativeIdealCertificate m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    rootAuxiliaryPolynomialExists q (s + 1) l m κ

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

end

section

namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

theorem auxiliary_family_of_matrix_and_cert (hA : MatrixToRootAuxiliaryExistence) (hC : RootAuxiliaryFromConstraintsAndElimination)
    (hAuxiliaryPolynomials : ∀ q l : ℕ, MatrixAuxiliaryExistence 2 q (matrixAuxiliaryOffset q) (certificateDepth q l) l)
    (hDerivCert : ∀ m N : ℕ, 2 * m + 3 ≤ N → BoundedDerivativeIdealCertificate m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    auxiliaryPolynomialFamilyExists q (rootAuxiliaryOffset q) (certificateDepth q) (parameterEliminationBound2 q) := fun l =>
  hC q (matrixAuxiliaryOffset q + 2) (certificateDepth q l) l (parameterEliminationBound2 q l)
      (hA q (matrixAuxiliaryOffset q) (certificateDepth q l) l (hAuxiliaryPolynomials q l))
    (hDerivCert _ _ (by nlinarith [Nat.zero_le ((certificateDepth q l + 1) ^ 2 * (l + matrixAuxiliaryOffset q))]))

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace MovingCoordinatesActionFormula

theorem map_constant_witt_vector {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end MovingCoordinatesActionFormula

theorem moving_coordinates_action_formula : MovingCoordinatesActionFormula := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [wittShear, parameterMatrix, WittAuxiliary.act2, WittAuxiliary.constantLift, Matrix.mulVec, dotProduct, CoordinateFamily.map,
        Fin.sum_univ_two]
  · simp [wittShear, parameterMatrix, WittAuxiliary.act2, WittAuxiliary.constantLift, Matrix.mulVec, dotProduct, CoordinateFamily.map,
        Fin.sum_univ_two,
      MovingCoordinatesActionFormula.map_constant_witt_vector]
    ring

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace MovingDerivativeExponentBound

theorem parameter_matrix_mul_inverse {A : Type} [CommRing A] (θ : A) :
    parameterMatrix θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parameterMatrix]

end MovingDerivativeExponentBound

theorem exponent_bound_of_action_formula (hF : MovingCoordinatesActionFormula) : MovingDerivativeExponentBound := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (SectorVanishing.Orthogonal2 K m) :=
    Infinite.of_injective _ (algebraMap K (SectorVanishing.Orthogonal2 K m)).injective
  refine SectorVanishing.le_exponent_of_X_pow_dvd_frac ?_ ha
  have hNe : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex (constantDepth 3 (m + 1))) ≠ parameterCoord m :=
    fun l hl h => hl (congrArg (fun w : CoordIndex (constantDepth 3 (m + 1)) => w.1.1) h)
  rw [ev_map_eq, hF p K m _ (SectorVanishing.parameterSplitFrac K m) (θ v) e]
  refine SectorVanishing.X_pow_dvd_ev_deriv hP v (MovingDerivativeExponentBound.parameter_matrix_mul_inverse (θ v)) he ?_ ?_ ?_ I
  · rw [SectorVanishing.wittVariables_coeff_zero_map]; exact SectorVanishing.parameterSplitFrac_X
  · rw [SectorVanishing.wittVariables_coeff_zero_map]; exact SectorVanishing.parameterSplitFrac_eval_zero_ne (hNe 2 (by decide))
  · rw [SectorVanishing.wittVariables_coeff_zero_map]; exact SectorVanishing.parameterSplitFrac_eval_zero_ne (hNe 0 (by decide))

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem index_weight_eq_slot_weight_div : IndexWeightSlotWeightFormula := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WittAuxiliary.slotVectorWeight, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem matrix_to_root_auxiliary_existence (hL : MovingDerivativeExponentBound) (hD : IndexWeightSlotWeightFormula) : MatrixToRootAuxiliaryExistence := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => parameterMatrix (θ v))
  obtain ⟨Q, rfl⟩ := SectorVanishing.exists_rename_eq_of_supported hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hTPowNonneg : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [rootConstraintSpace, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨mem_weightAtMost_iff.2 fun a ha => ?_, fun v e he preliminary_input_proof => ?_⟩
  · have hinj : Function.Injective fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [movingDerivativeSupportSpace, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (preliminary_input_proof.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hTPowNonneg (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [SectorVanishing.indexWeight_constantDepth, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace RootConstraintDerivativeStability

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem derivative_mem_moving_support_space {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))}
    (h : P ∈ movingDerivativeSupportSpace p K m θ e g) (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    D p K I P ∈ movingDerivativeSupportSpace p K m θ e (g - (e + m + 1) * indexWeight p 1 I) := by
  simp only [movingDerivativeSupportSpace, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, diff_mul_diff_eq_sum, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hIndexWeightAdd : indexWeight p 1 L = indexWeight p 1 J + indexWeight p 1 I := by
    have hSlotDegreeAdd : slotDegree p L = slotDegree p J + slotDegree p I := by simpa using hL
    simp only [indexWeight_eq_sum, hSlotDegreeAdd, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [supportLowerBound, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [hIndexWeightAdd]; ring

end RootConstraintDerivativeStability

open RootConstraintDerivativeStability in
theorem root_constraint_derivative_stability : RootConstraintDerivativeStability := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [rootConstraintSpace, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, hSupportCondition⟩ := hP
  refine ⟨?_, fun v e he preliminary_input_proof => ?_⟩
  · have h := deriv_mem_weightedDegLe I hd
    rw [mem_weightAtMost_iff] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := derivative_mem_moving_support_space (hSupportCondition v e he preliminary_input_proof) I
    simp only [movingDerivativeSupportSpace, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have hRestrictSupport := h J
    rw [supportLowerBound, mem_restrictSupport_iff] at hRestrictSupport ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ hRestrictSupport ha)
    have hOneLeE : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ 2 * (m + 1) * e * indexWeight p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * indexWeight p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace RootAuxiliaryFromConstraintsAndElimination

theorem scaled_derivative_weight_le_quadratic {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end RootAuxiliaryFromConstraintsAndElimination

theorem bounded_conclusion_of_root_stability : ∀ (_ : RootConstraintDerivativeStability) (_ : ExactWeightRootComponentExists), RootAuxiliaryFromConstraintsAndElimination := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have hGammaLe : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_weightAtMost_iff.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [mem_exactWeight_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, hAuxSpec, hh, hδ, hDeltaSpec⟩ := hκ p hp K P₁ γ h0 hγ hGammaLe
  refine ⟨h, δ, hAuxSpec, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_derivative_products hγ (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hDeltaSpec)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have hDEstimate := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact RootAuxiliaryFromConstraintsAndElimination.scaled_derivative_weight_le_quadratic hIc)
  simpa using hDEstimate

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

end

section

namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

def AuxiliaryPowerBounds : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ firstPowerExponent q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((firstPowerExponent q + 1) * 2) ≤
      2 ^ secondPowerExponent q

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end

section

namespace ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

namespace AuxiliaryPowerBounds

theorem succ_le_two_pow2 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end AuxiliaryPowerBounds

theorem auxiliary_power_bounds2 : AuxiliaryPowerBounds := by
  intro q
  have h := AuxiliaryPowerBounds.succ_le_two_pow2 q
  unfold firstPowerExponent secondPowerExponent
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end ArithmeticCore.SquarefreeHomogeneousForm.GrowthParameters

end
