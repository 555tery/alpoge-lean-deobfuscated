/- Reading edition
Combines weighted evaluation bounds with root fields of lifted irreducible factors to
construct finitely many generic Witt families representing admissible truncated solutions.
-/

import P.Vojta.U.UniversalWittFrameRootAlgebra
import P.Vojta.W.WittFrameFactorizationAndTruncation

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.WittConstruction
  ArithmeticCore.V.FourPointHypotheses.SimpleRootToPowerBasisExpansion
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem eval_params_vars_mem_weight_at_most {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → PrimeFieldClosure p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalParamsVars (fun g => (C (c₀ g) : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine mem_of_closure_induction
    (fun e : ℕ => {Q | Q ∈ weightAtMost p (fun _ : Fin s => n) (PrimeFieldClosure p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (weightAtMost p (fun _ : Fin s => n) (PrimeFieldClosure p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : PrimeFieldClosure p →+* CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) m]
    exact C_mem_weight_at_most _ le_rfl
  · have h := mul_mem_weightAtMost hQ hQ'
    change Q * Q' ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact C_mem_weight_at_most _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) ∈ weightAtMost p _ (PrimeFieldClosure p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := PeriodRepresentation.variable_mem_weight_at_most_coord_weight p (PrimeFieldClosure p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [coordWeight] using h

private theorem succ_pow_five_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

private theorem le_iterate_of_le_self_map {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem root_expansion_bound_le_forward_step {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := succ_pow_five_le_growth hS.1
  have hmono := hS.1.1
  have hLeG : ∀ b, b ≤ G b := by
    intro b
    have hSuccPowLeFifth : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at hSuccPowLeFifth
    omega
  set X := G (g + (2 * g + 1)) with hX
  have hGLeX : g ≤ X := le_trans (by omega) (hLeG (g + (2 * g + 1)))
  have hCTwoLeX : c₂ ≤ X := h₂.trans (hmono (by omega))
  have hProductLeSuccPowFive : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have hSuccSqLeFifth : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (hSuccSqLeFifth.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := hProductLeSuccPowFive.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := le_iterate_of_le_self_map hLeG 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem root_expansion_from_forward_step : SimpleRootToPowerBasisExpansion := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, hC2, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have hBSpec := hB.2.1
  have hWMem := hB.2.2.1
  have hElMem := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := root_expansion_bound_le_forward_step hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, hA2, b₀, e₀, hE⟩ := hC2
  by_cases hU : Nontrivial (UniversalRootRing 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v hPoint4 => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := exists_specialization_of_is_point 𝓜 c hPoint4
    exact absurd φ.domain_nontrivial hU
  obtain ⟨wittFrame, hFrame, hThetaPos, hTheta⟩ := exists_witt_point_lifting_universal_root 𝓜 c hM hc
  set tU := universalWittVars 𝓜 c with hTU
  set cLift := liftedParams 𝓜 c with hcU
  set thetaZero := AdjoinRoot.root (localizedModelPolynomial 𝓜 c) with hθ₀
  set D := evalParamsVars cLift tU 𝓜.dl with hDDef
  have hD : IsUnit D := hTheta.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := UniversalRootRing 𝓜 c))
  set u : UniversalRootRing 𝓜 c := ↑hD0.unit⁻¹ with huEq
  have hUD : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (UniversalRootRing 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p thetaZero) tU with hx
  set y : Option (Option (Fin s)) → WittVector p (UniversalRootRing 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, hSpanAdd, hSpanMul, hsub⟩ := PeriodRepresentation.weighted_span_laws p (PrimeFieldClosure p) n _ (UniversalRootRing 𝓜 c) y
  have hTy' : ∀ l, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y 1 (tU l) := fun l =>
    PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n y (some (some l))
  have hTeichThetaBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y 1 (WittVector.teichmuller p thetaZero) :=
    PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n y (some none)
  have hTeichUBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y 1 (WittVector.teichmuller p u) :=
    PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n y none
  have hTeichThetaCastBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p thetaZero) := by
    rw [Nat.cast_one]; exact hTeichThetaBound
  have huy : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact hTeichUBound
  have hCLiftBound : ∀ i, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y 1 (cLift i) := fun i => by
    have h := algebraMap_forward (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hTBoundX : ∀ l, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n x 1 (tU l) := fun l =>
    PeriodRepresentation.weightedSpanBound_generator p (PrimeFieldClosure p) n x (some l)
  have hcx : ∀ i, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n x 1 (cLift i) := fun i => by
    have h := algebraMap_forward (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hIntCastBound : ∀ m : ℤ, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g (m : WittVector p (UniversalRootRing 𝓜 c)) := fun m =>
    weighted_span_bound_mono2 (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set mappedW := 𝓜.W.map (evalParamsVars cLift tU) with hPolyDef4
  have hMappedWDeg : mappedW.natDegree ≤ g := Polynomial.natDegree_map_le.trans hWMem.1
  have hMappedWCoeffBound : ∀ k, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((2 * g + 1 : ℕ) : ℝ) (mappedW.coeff k) := fun k => by
    rw [hPolyDef4, Polynomial.coeff_map]
    exact weighted_span_bound_mono2 (weight_eval_bounded y cLift tU hCLiftBound hTy' _ (hWMem.2 k).1) (by omega)
  have hMappedWEval : mappedW.eval wittFrame = 0 := by rw [hPolyDef4, Polynomial.eval_map]; exact hTheta.2.1
  have hCLift : VanishesOnIdeal I cLift := vanishesOnIdeal_comp3 (WittVector.map (algebraMap (PrimeFieldClosure p) (UniversalRootRing 𝓜 c))) hc
  obtain ⟨-, -, hParameterSpec⟩ := hE (WittVector p (UniversalRootRing 𝓜 c)) cLift tU wittFrame hFrame hCLift hTheta.1 hTheta.2.1 hTheta.2.2
  have hDerivativeCoeffInv : (hFrame e₀).coeff 0 * ((Polynomial.derivative mappedW).eval wittFrame).coeff 0 = 1 := by
    rw [hPolyDef4, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (hFrame e₀ * evalCoeffPoly cLift tU wittFrame (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [hParameterSpec, WittVector.one_coeff_zero]
  have hPolyEvalCoeff : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (evalCoeffPoly cLift tU wittFrame a').coeff 0 = (evalCoeffPoly cLift tU
          (WittVector.teichmuller p thetaZero) a').coeff 0 := by
    intro a'
    have e1 := map_evalCoeffPoly4 WittVector.constantCoeff cLift tU wittFrame a'
    have e2 := map_evalCoeffPoly4 WittVector.constantCoeff cLift tU (WittVector.teichmuller p thetaZero) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, hThetaPos, WittVector.teichmuller_coeff_zero]
  have hParameterCoeffZero : (hFrame e₀).coeff 0 =
      u * (evalCoeffPoly cLift tU (WittVector.teichmuller p thetaZero) (𝓜.el e₀)).coeff 0 := by
    rw [← hPolyEvalCoeff, ← hTheta.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, hUD, one_mul]
  have hEvalBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((hFrame e₀).coeff 0)) := by
    rw [hParameterCoeffZero, map_mul]
    have hz := weighted_span_bound_teichmuller_coeff_zero2 (weight_eval_of_bounded y cLift tU hCLiftBound hTy' (𝓜.el e₀) (hElMem e₀) hTeichThetaCastBound)
    exact weighted_span_bound_mono2 (hSpanMul _ _ _ _ huy hz) (by omega)
  have hThetaLiftBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y c₁ wittFrame :=
    hR₁ p (PrimeFieldClosure p) _ (UniversalRootRing 𝓜 c) y mappedW wittFrame ((hFrame e₀).coeff 0) hMappedWDeg hMappedWCoeffBound hMappedWEval hDerivativeCoeffInv
      (by rw [hThetaPos]; exact weighted_span_bound_mono2 hTeichThetaCastBound (by omega)) hEvalBound
  set dInv : WittVector p (UniversalRootRing 𝓜 c) := ↑hD.unit⁻¹ with hTSq
  have hDMulInv : D * dInv = 1 := hD.mul_val_inv
  have hDInvCoeffZero : dInv.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [hUD, ← WittVector.mul_coeff_zero, hDMulInv, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (UniversalRootRing 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have hQDegLeOne : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have hQCoeffBound : ∀ k, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g (q.coeff k) := by
    intro k
    have hDBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g D := weight_eval_bounded y cLift tU hCLiftBound hTy' _ hBSpec.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact hDBound
      · simpa using hIntCastBound 0
    have hB' : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using hIntCastBound 1
      · simpa using hIntCastBound 0
    exact (hSpanAdd g _ _ hA' (hSpanAdd g _ _ hB' hB').2).1
  have hQEvalDInv : q.eval dInv = 0 := by simp [hq, hDMulInv]
  have hUMulDerivativeCoeff : u * ((Polynomial.derivative q).eval dInv).coeff 0 = 1 := by
    simp [hq, mul_comm u, hUD]
  have hDInvBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y c₂ dInv :=
    hR₂ p (PrimeFieldClosure p) _ (UniversalRootRing 𝓜 c) y q dInv u hQDegLeOne hQCoeffBound hQEvalDInv hUMulDerivativeCoeff
      (by rw [hDInvCoeffZero]; exact weighted_span_bound_mono2 huy hg1) (weighted_span_bound_mono2 huy hg1)
  have hvy : ∀ f, PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n y (c₂ + (g + g * c₁) : ℕ) (hFrame f) := by
    intro f
    have e : hFrame f = dInv * evalCoeffPoly cLift tU wittFrame (𝓜.el f) := by
      rw [← hTheta.2.2 f, ← mul_assoc, mul_comm dInv, hDMulInv, one_mul]
    rw [e]
    exact hSpanMul _ _ _ _ hDInvBound (weight_eval_of_bounded y cLift tU hCLiftBound hTy' (𝓜.el f) (hElMem f) hThetaLiftBound)
  have hEvalMemSpan : ev (PrimeFieldClosure p) _ hFrame P ∈ PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ hFrame _ g hvy ⟨P, hP, rfl⟩
  have hTeichDZeroBound : PeriodRepresentation.WittWeightBound p (PrimeFieldClosure p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    weighted_span_bound_teichmuller_coeff_zero2 (weight_eval_bounded x cLift tU hcx hTBoundX _ hBSpec.1)
  have hInvBoundAux := PeriodRepresentation.clearInverseWeight_holds p (PrimeFieldClosure p) n (Option (Fin s)) (UniversalRootRing 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn hUD hTeichDZeroBound _ hEvalMemSpan
  set ω : Fin 𝓜.W.natDegree → CoordPolynomial (PrimeFieldClosure p) (fun _ : Fin s => n) := fun k =>
    evalParamsVars (fun g => (C ((c g).coeff 0) : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have hOmegaWeight : ∀ k, ω k ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 (eval_params_vars_mem_weight_at_most hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hWMem.2 k).1) hq'
  have hEvalCoeff : ∀ k : ℕ, ev (PrimeFieldClosure p) _ tU (evalParamsVars
      (fun g => (C ((c g).coeff 0) : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        evalParamsVars (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, map_evalParamsVars3]
    have e1 : ((ev (PrimeFieldClosure p) (fun _ : Fin s => n) tU : CoordPolynomial (PrimeFieldClosure p) (fun _ : Fin s => n) →+* UniversalRootRing 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) = toUniversalRootRing2 𝓜 c ∘ residueParams c := by
      funext i; simp [residueParams, to_universal_root_ring_C]
    have e2 : ((ev (PrimeFieldClosure p) (fun _ : Fin s => n) tU : CoordPolynomial (PrimeFieldClosure p) (fun _ : Fin s => n) →+* UniversalRootRing 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)) = toUniversalRootRing2 𝓜 c ∘ residueVars p s := by
      funext l
      simp [ev, tU, universalWittVars, residueVars]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : thetaZero ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (PrimeFieldClosure p) _ tU (ω k) * thetaZero ^ (k : ℕ) := by
    have h0 := eval_coeff_poly_at_universal_root 𝓜 c
    rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, hEvalCoeff]
    rw [← Finset.sum_range (fun k => evalParamsVars (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s)
      (𝓜.W.coeff k) * thetaZero ^ k)]
    linear_combination h0
  obtain ⟨A, hA, hAEq⟩ := exists_witt_relation ω hOmegaWeight hθ hInvBoundAux
  refine ⟨A, fun j => mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v hPoint4 => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := char_p_of_residue_closure_hom3 (algebraMap (PrimeFieldClosure p) S)
  obtain ⟨φ, hφ, hPhiSpec⟩ := exists_specialization_of_is_point 𝓜 c hPoint4
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) with hSRel
  have hf : ∀ k, φ (algebraMap (PrimeFieldClosure p) (UniversalRootRing 𝓜 c) k) = algebraMap (PrimeFieldClosure p) S k := fun k => by
    rw [← to_universal_root_ring_C, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ cLift = cS := by
    funext g; ext j; simp [cLift, liftedParams, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ tU = T := by
    funext i; ext j; simp [tU, universalWittVars, WittVector.map_coeff, hφ]
  have hS2 := isPoint_map3 𝓜 (WittVector.map φ) hTheta
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ wittFrame = Θ := by
    refine witt_root_unique_of_isUnit_derivative2 (𝓜.W.map (evalParamsVars cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hPoint4.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, hThetaPos, hPhiSpec]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hMappedConstraint : VanishesOnIdeal I cS := vanishesOnIdeal_comp3 (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hMappedConstraint hPoint4.1 hPoint4.2.1 hPoint4.2.2).1).map
        WittVector.constantCoeff
  have hMapEqV : (fun f => WittVector.map φ (hFrame f)) = v := by
    funext f
    apply hPoint4.1.mul_left_cancel
    rw [hPoint4.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (evalParamsVars cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, hDDef, map_evalParamsVars3, hP', hC]
  have key := congrArg φ hAEq
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', hPhiSpec, ← ev_map_algHom φ hf hFrame P, hMapEqV] at key
  simp only [← ev_map_algHom φ hf tU, show (fun l => WittVector.map φ (tU l)) = T from hC] at key
  exact key

end ArithmeticCore.V.FourPointHypotheses

end

end

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.WittConstruction ArithmeticCore.V.FourPointHypotheses.ResidueLifting
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section ResidueLifting
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ Unit)
  (c : γ → WittVector p (PrimeFieldClosure p)) (n : ℕ) (hn : 0 < n)

private theorem irreducible_liftedFactor (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    Fact (Irreducible (mappedMonicFactor (PrimeFieldClosure p) s n (residuePolynomial2 𝓜 c) hn i)) :=
  ⟨mappedMonicFactor_irreducible (PrimeFieldClosure p) s n (residuePolynomial_monic 𝓜 c) hn i⟩

private abbrev FactorField (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) : Type :=
  AdjoinRoot (mappedMonicFactor (PrimeFieldClosure p) s n (residuePolynomial2 𝓜 c) hn i)

private def factorAlgHom (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    TruncatedWittCoordPolynomial (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] FactorField 𝓜 c n hn i :=
  ((Algebra.ofId (LevelFractionField (PrimeFieldClosure p) s n) (FactorField 𝓜 c n hn i)).restrictScalars (PrimeFieldClosure p)).comp
    (IsScalarTower.toAlgHom (PrimeFieldClosure p) (TruncatedWittCoordPolynomial (PrimeFieldClosure p) s n) (LevelFractionField (PrimeFieldClosure p) s n))

private def factorWittPoint (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    CoordinateFamily p (Fin s) (FactorField 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then factorAlgHom 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem ev_factorWittPoint (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) (factorWittPoint 𝓜 c n hn i) = factorAlgHom 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, factorWittPoint, w.2]
    rfl

private theorem factorAlgHom_injective (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    Function.Injective (factorAlgHom 𝓜 c n hn i) := by
  have := irreducible_liftedFactor 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (TruncatedWittCoordPolynomial (PrimeFieldClosure p) s n) (LevelFractionField (PrimeFieldClosure p) s n)
  exact (algebraMap (LevelFractionField (PrimeFieldClosure p) s n) (FactorField 𝓜 c n hn i)).injective h

private theorem residueEval_factorWittPoint (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    evalResidueVars (factorWittPoint 𝓜 c n hn i) = (factorAlgHom 𝓜 c n hn i).comp (renameToZeroCoord (PrimeFieldClosure p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [evalResidueVars, factorWittPoint, hn, renameToZeroCoord, zeroCoordIdx6]

private theorem normalizedFactor_eval_root (i : Fin (factorList (residuePolynomial2 𝓜 c)).length) :
    ((monicFactor (residuePolynomial2 𝓜 c) i).map
      (evalResidueVars (factorWittPoint 𝓜 c n hn i) :
        MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorField 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (evalResidueVars (factorWittPoint 𝓜 c n hn i) :
      MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorField 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (levelFractionHom (PrimeFieldClosure p) s n hn) := by
    rw [residueEval_factorWittPoint]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end ResidueLifting

theorem finite_generic_realizations : FiniteGenericWittComponents := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : residueDenominator3 𝓜 c = 0
  · refine ⟨0, fun _ => PrimeFieldClosure p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' thetaBase2 v' h _ => ?_⟩
    exfalso
    have h0 : (evalParamsVars (baseChangeParams c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [coeff_zero_eval_params_vars]
      change evalResidueVars T' (residueDenominator3 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := residuePolynomial2 𝓜 c with hqDef
  have hq : q.Monic := residuePolynomial_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (mappedMonicFactor (PrimeFieldClosure p) s n q hn i)) := irreducible_liftedFactor 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (FactorField 𝓜 c n hn i))
      (v : CoordinateFamily p Φ (FactorField 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        IsWittPoint 𝓜 p c (factorWittPoint 𝓜 c n hn i) Θ v := fun i =>
    exists_wittFrameRealization_of_residue_root 𝓜 hM hc _ _
      (by
        rw [residueEval_factorWittPoint, AlgHom.comp_apply]
        intro h0
        have h1 : renameToZeroCoord (PrimeFieldClosure p) s n hn (residueDenominator3 𝓜 c) = 0 :=
          factorAlgHom_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (levelInclusion_injective (PrimeFieldClosure p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (residuePolynomial2 𝓜 c).map (evalResidueVars (factorWittPoint 𝓜 c n hn i) :
            MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorField 𝓜 c n hn i) =
              (monicFactor q i * cofactor2 q i).map (evalResidueVars (factorWittPoint 𝓜 c n hn i) :
                MvPolynomial (Fin s) (PrimeFieldClosure p) →+* FactorField 𝓜 c n hn i) by rw [monicFactor_mul_cofactor hq i],
          Polynomial.map_mul, Polynomial.eval_mul, normalizedFactor_eval_root, zero_mul])
  choose Θ v hThetaPos hPoint4 using hex
  let G : Option (Fin s) → MvPolynomial Φ (PrimeFieldClosure p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hCompat : ∀ i, VanishesOnIdeal I (baseChangeParams c (FactorField 𝓜 c n hn i)) := fun i =>
    vanishesOnIdeal_comp3 (WittVector.map (algebraMap (PrimeFieldClosure p) (FactorField 𝓜 c n hn i))) hc
  have hAevalEq : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (cofactor2 q i))) =
        ((cofactor2 q i).map (evalResidueVars (factorWittPoint 𝓜 c n hn j) :
          MvPolynomial (Fin s) (PrimeFieldClosure p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hCompat j) (hPoint4 j).1 (hPoint4 j).2.1 (hPoint4 j).2.2
    have hCeFirst := (hCe _ _ _ _ _ (hCompat j) (hPoint4 j).1 (hPoint4 j).2.1 (hPoint4 j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (factorWittPoint 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff hCeFirst
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aeval_optionEquivLeft_symm]
    rfl
  refine ⟨(factorList q).length, FactorField 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, factorWittPoint 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (cofactor2 q i)),
    fun i => ⟨hPoint4 i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [ev_factorWittPoint]; exact factorAlgHom_injective 𝓜 c n hn i
  · refine (totalDegree_aeval_le_of_degree_le_one G hG _).trans ?_
    have hsym := totalDegree_optionEquivLeft_symm_le q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [hqDef, residuePolynomial2, Polynomial.coeff_map]
        exact (totalDegree_evalParamsVars_le _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (monicFactor q i) ≠ 0 := fun h =>
      (monicFactor_monic hq i).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm (cofactor2 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monicFactor_monic hq k).ne_zero
        ((optionEquivLeft (PrimeFieldClosure p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← monicFactor_mul_cofactor hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hAevalEq]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hCompat i) (hPoint4 i).1 (hPoint4 i).2.1 (hPoint4 i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, coeff_zero_evalCoeffPoly, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← monicFactor_mul_cofactor hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hThetaPos i, normalizedFactor_eval_root] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [cofactor2, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hThetaPos j]
      exact normalizedFactor_eval_root 𝓜 c n hn j
  · intro Ω' _ _ T' thetaBase2 v' h hinj
    have hOmegaCompat : VanishesOnIdeal I (baseChangeParams c Ω') :=
      vanishesOnIdeal_comp3 (WittVector.map (algebraMap (PrimeFieldClosure p) Ω')) hc
    obtain ⟨hBase, v'', h'', hVProp, hv''⟩ := exists_glb_finite_approx 𝓜 hM hc hn h
    let μ : LevelFractionField (PrimeFieldClosure p) s n →ₐ[PrimeFieldClosure p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (TruncatedWittCoordPolynomial (PrimeFieldClosure p) s n) (LevelFractionField (PrimeFieldClosure p) s n) x) =
        ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T').comp (renameToZeroCoord (PrimeFieldClosure p) s n hn) = evalResidueVars T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, renameToZeroCoord, rename_X, evalResidueVars, aeval_X, ev]
        exact aeval_X _ _
    have hEvalMap : (q.map (evalResidueVars T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω')).eval (thetaBase2.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (coeff_zero_evalCoeffPoly c T' thetaBase2 𝓜.W).symm
    rw [← prod_monicFactor_eq hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hEvalMap
    obtain ⟨i, -, hi⟩ := hEvalMap
    have hcomp : (μ : LevelFractionField (PrimeFieldClosure p) s n →+* Ω').comp (levelFractionHom (PrimeFieldClosure p) s n hn) =
        (evalResidueVars T' : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have hEvalTwo : Polynomial.eval₂ (μ : LevelFractionField (PrimeFieldClosure p) s n →+* Ω') (thetaBase2.coeff 0)
        (mappedMonicFactor (PrimeFieldClosure p) s n q hn i) = 0 := by
      rw [mappedMonicFactor, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (mappedMonicFactor (PrimeFieldClosure p) s n q hn i) μ (thetaBase2.coeff 0) hEvalTwo
    have hChiEv : ∀ x, χ (factorAlgHom 𝓜 c n hn i x) = ev (PrimeFieldClosure p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of hEvalTwo
    have hChiRoot : χ (AdjoinRoot.root _) = thetaBase2.coeff 0 := AdjoinRoot.lift_root hEvalTwo
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') ∘
        baseChangeParams c (FactorField 𝓜 c n hn i) = baseChangeParams c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') ∘ factorWittPoint 𝓜 c n hn i =
        truncateFamily n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, factorWittPoint, truncateFamily]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, hChiEv, ev]
        exact aeval_X _ _
      · simp [hk]
    have hWittMap := isPoint_map3 𝓜 (WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω')) (hPoint4 i)
    rw [hP, hT] at hWittMap
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) Ω').injective p
    have hMapTheta : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') (Θ i) = hBase := by
      refine witt_root_unique_of_isUnit_derivative2 (𝓜.W.map (evalParamsVars (baseChangeParams c Ω') (truncateFamily n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hWittMap.2.1
      · rw [WittVector.map_coeff, hThetaPos i, hVProp]
        exact hChiRoot.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hOmegaCompat h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hMapV : WittVector.map (χ : FactorField 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hMapTheta]
      exact hWittMap.2.2 f
    rw [← hv'' f j hj, ← hMapV, WittVector.map_coeff]
    rfl

end ArithmeticCore.V.FourPointHypotheses

end

end
