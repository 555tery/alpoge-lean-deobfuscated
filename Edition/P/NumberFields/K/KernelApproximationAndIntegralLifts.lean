/- Reading edition
Combines kernel approximation with bounds for shifted squarefree presentations and uses
trace duality to obtain controlled representations of algebraic integers.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.C.CodifferentBoundsAndKernelLattices
import P.NumberFields.W.WeightedPresentationAndCountingInputs

namespace ArithmeticCore.NumberFields

open Matrix

theorem mem_row_span_of_annihilates_kernel : kernelAnnihilatorRowSpanStatement := by
  classical
  intro d N M z hz
  let A : Matrix (Fin d) (Fin N) ℝ := M.map (Int.cast)
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) := A.mulVecLin
  let φ : Module.Dual ℝ (Fin N → ℝ) := ∑ j, z j • LinearMap.proj j
  have hPhiEq : ∀ x, φ x = ∑ j, z j * x j := by
    intro x
    simp [φ]
  have hφ : φ ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [hPhiEq]
    refine hz x fun i => ?_
    have h := congrFun (LinearMap.mem_ker.1 hx) i
    simpa [f, A, Matrix.mulVec, dotProduct] using h
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun i => ψ (Pi.single i 1), fun j => ?_⟩
  have h := LinearMap.congr_fun hψ (Pi.single j 1)
  have h1 : φ (Pi.single j 1) = z j := by
    rw [hPhiEq]
    simp [Pi.single_apply]
  have h2 : f (Pi.single j 1) = ∑ i, (M i j : ℝ) • (Pi.single i 1 : Fin d → ℝ) := by
    ext i
    simp [f, A, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [← h1, ← h, LinearMap.dualMap_apply, h2, map_sum]
  simp [mul_comm]

end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields

theorem integer_kernel_approximation : integerKernelApproximationStatement :=
  kernel_bound_of_basis_duality_rounding exists_integral_kernel_basis extend_integral_pairing_on_kernel
    mem_row_span_of_annihilates_kernel

end ArithmeticCore.NumberFields

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma value_sub4 {r : ℕ} (s : Fin r → 𝓞 F) (a b : Finset (Fin r) → ℤ) :
    value2 s (a - b) = value2 s a - value2 s b := by
  simp only [value2, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma squarefreeMonomialDerivative_empty {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    squarefreeMonomialDerivative s ∅ J = ∏ i ∈ J, s i := by
  simp [squarefreeMonomialDerivative]

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private def shiftedCoeffs {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (c : Finset (Fin r) → ℤ) :
    Finset (Fin r') → ℤ :=
  fun L => ∑ J, ∑ K ∈ J.powerset, if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0

omit [NumberField F] in
private lemma value_shiftedCoeffs {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (hs : ∀ i, s' (e i) = s i + v i) (c : Finset (Fin r) → ℤ) :
    value2 s' (shiftedCoeffs e v c) = value2 s c := by
  have key : ∀ J : Finset (Fin r), ∏ i ∈ J, s i =
      ∑ K ∈ J.powerset, (∏ i ∈ K, s' (e i)) * ∏ i ∈ J \ K, ((-v i : ℤ) : 𝓞 F) := by
    intro J
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hs]
    push_cast
    ring
  simp only [value2, squarefreeMonomialDerivative_empty, shiftedCoeffs, key, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [apply_ite (Int.cast : ℤ → 𝓞 F), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.prod_map]
  push_cast
  ring

private lemma abs_shiftedCoeffs_le {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ)
    (c : Finset (Fin r) → ℤ) (ℓ M : ℝ) (hℓ : 0 ≤ ℓ) (hWitness : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ)
    (hc : ∀ J, |(c J : ℝ)| ≤ M) (L : Finset (Fin r')) :
    |(shiftedCoeffs e v c L : ℝ)| ≤ 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc ∅)
  have hTermBound : ∀ J K, |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      M * Real.exp (ℓ * r) := by
    intro J K
    split_ifs
    · push_cast
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul (hc J) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
      calc ∏ i ∈ J \ K, |-(v i : ℝ)| ≤ ∏ _i ∈ J \ K, Real.exp ℓ :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_neg]; exact hWitness i
        _ = Real.exp ℓ ^ (J \ K).card := Finset.prod_const _
        _ ≤ Real.exp ℓ ^ r := by
            refine pow_le_pow_right₀ (Real.one_le_exp hℓ) ?_
            simpa using Finset.card_le_univ (J \ K)
        _ = Real.exp (ℓ * r) := by rw [← Real.exp_nat_mul, mul_comm]
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hinner : ∀ J : Finset (Fin r), ∑ K ∈ J.powerset,
      |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      2 ^ r * (M * Real.exp (ℓ * r)) := by
    intro J
    refine (Finset.sum_le_card_nsmul _ _ _ fun K _ => hTermBound J K).trans ?_
    rw [Finset.card_powerset, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (Real.exp_pos _).le)
    exact pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ J)
  unfold shiftedCoeffs
  push_cast
  calc _ ≤ ∑ J, |∑ K ∈ J.powerset,
        ((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| := by
        push_cast
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : Finset (Fin r), 2 ^ r * (M * Real.exp (ℓ * r)) :=
        Finset.sum_le_sum fun J _ => (Finset.abs_sum_le_sum_abs _ _).trans (hinner J)
    _ = 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private lemma exists_bounded_value_of_shifted_generators {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (Λ ℓ : ℝ) (hLift42 : BoundedIntegralPresentation s Λ) (hs : ∀ i, s' (e i) = s i + v i)
    (hℓ : 1 ≤ ℓ) (hΛ : ℓ * r' ≤ Λ) (hWitness : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) (x : 𝓞 F) :
    ∃ c, value2 s' c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := by
  obtain ⟨c, hcx, hc⟩ := hLift42.lift x
  refine ⟨shiftedCoeffs e v c, by rw [value_shiftedCoeffs s s' e v hs, hcx], fun L => ?_⟩
  have hRLe : (r : ℝ) ≤ r' := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hRLe9 : ℓ * r ≤ ℓ * r' := mul_le_mul_of_nonneg_left hRLe (by linarith)
  have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
  refine (abs_shiftedCoeffs_le e v c ℓ _ (by linarith) hWitness hc L).trans ?_
  have h2 := two_pow_le_exp r
  have hE : Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) ≤ Real.exp (4 * Λ) := by
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ r * (2 ^ r * (Real.exp Λ * (1 + house (x : F)) * Real.exp (ℓ * r)))
      = 2 ^ r * (2 ^ r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by ring
    _ ≤ Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by
        gcongr
    _ ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := mul_le_mul_of_nonneg_right hE hx

theorem bounded_presentation_of_shift : translatedPresentationExtension := by
  intro F _ _ r r' s s' e v Λ ℓ hLift42 hs hℓ hΛ hWitness hs'
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hLambdaNonneg : 0 ≤ Λ := by linarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
  have hlift := exists_bounded_value_of_shifted_generators s s' e v Λ ℓ hLift42 hs hℓ hΛ hWitness
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hcx, hc⟩ := hlift x
    refine ⟨c, hcx, fun J => (hc J).trans ?_⟩
    have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx
  · set n : Finset (Fin r') → ℤ := fun J => round (x J)
    have hRound : ∀ J, |x J - n J| ≤ 1 / 2 := fun J => abs_sub_round (x J)
    have hy : house ((value2 s' n : 𝓞 F) : F) ≤ Real.exp (2 * Λ) := by
      rw [house, canonicalEmbedding.norm_le_iff]
      intro φ
      have hEmbedEq : φ ((value2 s' n : 𝓞 F) : F) =
          ∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F) := by
        have h0 := hx φ
        simp only [squarefreeMonomialDerivative_empty] at h0
        simp only [value2, squarefreeMonomialDerivative_empty, map_sum, map_mul, map_intCast, map_prod,
          RingOfIntegers.coe_eq_algebraMap] at *
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
      rw [hEmbedEq]
      calc ‖∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖
          ≤ ∑ J : Finset (Fin r'), ‖(((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _J : Finset (Fin r'), Real.exp (ℓ * r') := by
            refine Finset.sum_le_sum fun J _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
            have h1 : |(n J : ℝ) - x J| ≤ 1 := by
              rw [abs_sub_comm]; linarith [hRound J]
            have h2 : ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ Real.exp (ℓ * r') := by
              calc ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ ∏ _i ∈ J, Real.exp ℓ :=
                    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                      fun i _ => (norm_embedding_le_house _ φ).trans (hs' i)
                _ = Real.exp ℓ ^ J.card := Finset.prod_const _
                _ ≤ Real.exp ℓ ^ r' := by
                    refine pow_le_pow_right₀ (Real.one_le_exp (by linarith)) ?_
                    simpa using Finset.card_le_univ J
                _ = Real.exp (ℓ * r') := by rw [← Real.exp_nat_mul, mul_comm]
            calc |(n J : ℝ) - x J| * ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ 1 * Real.exp (ℓ * r') :=
                  mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = Real.exp (ℓ * r') := one_mul _
        _ = 2 ^ r' * Real.exp (ℓ * r') := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
        _ ≤ Real.exp r' * Real.exp (ℓ * r') :=
            mul_le_mul_of_nonneg_right (two_pow_le_exp r') (Real.exp_pos _).le
        _ ≤ Real.exp (2 * Λ) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨c', hLiftEq, hc'⟩ := hlift (value2 s' n)
    refine ⟨n - c', by rw [value_sub4, hLiftEq, sub_self], fun J => ?_⟩
    have hb := hc' J
    have hh : 1 + house ((value2 s' n : 𝓞 F) : F) ≤ 1 + Real.exp (2 * Λ) := by linarith
    have h4 : Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) ≤ 2 * Real.exp (6 * Λ) := by
      rw [mul_add, mul_one, ← Real.exp_add, show 4 * Λ + 2 * Λ = 6 * Λ by ring]
      have : Real.exp (4 * Λ) ≤ Real.exp (6 * Λ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hOneLeExp : 1 ≤ Real.exp (6 * Λ) := Real.one_le_exp (by linarith)
    have hExpBound : 3 * Real.exp (6 * Λ) ≤ Real.exp (10 * Λ + 5) := by
      have : Real.exp (10 * Λ + 5) = Real.exp (6 * Λ) * Real.exp (4 * Λ + 5) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le |>.trans_eq' (mul_comm _ _)
      linarith [Real.add_one_le_exp (4 * Λ + 5)]
    have hmul : |(c' J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) :=
      hb.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    calc |x J - ((n - c') J : ℤ)| = |(x J - n J) + c' J| := by
          congr 1; simp only [Pi.sub_apply, Int.cast_sub]; ring
      _ ≤ |x J - n J| + |(c' J : ℝ)| := abs_add_le _ _
      _ ≤ Real.exp (10 * Λ + 5) := by linarith [hRound J]

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private lemma abs_trace_le_degree_mul_house2 (β : F) :
    |((Algebra.trace ℚ F β : ℚ) : ℝ)| ≤ finrank ℚ F * house β := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := β)
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ β‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ β‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house β :=
        Finset.sum_le_sum fun σ _ ↦ norm_embedding_le_house β σ.toRingHom
    _ = finrank ℚ F * house β := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

private lemma eq_sum_trace_dual_mul_basis {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : ι → F)
    (hcard : Fintype.card ι = finrank ℚ F)
    (hDual : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (x : F) :
    x = ∑ i, (Algebra.trace ℚ F (b' i * x) : F) * b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun y ↦ Algebra.trace ℚ F (b' i * y)) hg
    simp only [Finset.mul_sum, map_sum, mul_zero, map_zero, mul_smul_comm, map_smul, hDual,
      smul_eq_mul, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Module.finrank_pos)
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = b i := fun i ↦ by
    simp [B]
  have hTraceEqRepr : ∀ k, Algebra.trace ℚ F (b' k * x) = B.repr x k := by
    intro k
    conv_lhs => rw [← B.sum_repr x]
    simp only [hB, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, hDual, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [← B.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hTraceEqRepr, hB, Rat.smul_def]

omit [NumberField F] in
private lemma empty_derivative_map_embedding {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    squarefreeMonomialDerivative (fun i ↦ φ (s i : F)) ∅ J = φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) := by
  simp [squarefreeMonomialDerivative, map_prod]

private lemma map_value_eq_sum {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    φ ((value2 s c : 𝓞 F) : F) = ∑ J, (c J : ℂ) * φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) := by
  simp [value2, map_sum, map_mul, map_intCast]

theorem bounded_value_lift_of_presentation : weightedValueLiftStatement := by
  intro F _ _ r s ℓ Λ hP x
  obtain ⟨c, G, hG, ⟨hb, b', hDual, hb'⟩, hw⟩ := hP.frame
  obtain ⟨hℓ, hRLe9, -⟩ := hP.size
  let q : Fin (finrank ℚ F) → ℚ := fun i ↦ Algebra.trace ℚ F (b' i * (x : F))
  let X : Finset (Fin r) → ℝ := fun J ↦ ∑ i, (q i : ℝ) * (c i J : ℝ)
  have hx : (x : F) = ∑ i, (q i : F) * ((value2 s (c i) : 𝓞 F) : F) :=
    eq_sum_trace_dual_mul_basis (fun i ↦ ((value2 s (c i) : 𝓞 F) : F)) b' (Fintype.card_fin _) hDual x
  obtain ⟨c0, hc0, -⟩ := hP.jacobianMatrix.lift x
  have hrel : ∀ φ : F →+* ℂ, ∑ J, (((X J - c0 J : ℝ)) : ℂ) * squarefreeMonomialDerivative (fun i ↦ φ (s i : F)) ∅ J
      = 0 := by
    intro φ
    have h0 : φ (x : F) = ∑ J, (c0 J : ℂ) * φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) := by
      rw [← hc0, map_value_eq_sum]
    have h1 : φ (x : F) =
        ∑ J, (∑ i, (q i : ℂ) * (c i J : ℂ)) * φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_mul, map_ratCast, map_value_eq_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [empty_derivative_map_embedding, X, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_ratCast, Complex.ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
    rw [← h0, ← h1, sub_self]
  obtain ⟨c1, hc1, hCoeffRelation⟩ := hP.jacobianMatrix.controlled_approx_of_same_point (fun J ↦ X J - c0 J) hrel
  refine ⟨c0 + c1, ?_, ?_⟩
  · have : value2 s (c0 + c1) = value2 s c0 + value2 s c1 := by
      simp only [value2, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [this, hc0, hc1, add_zero]
  have hq : ∀ i, |(q i : ℝ)| * (2 * G) ≤ 8 * finrank ℚ F * house (x : F) := by
    intro i
    have h1 : |(q i : ℝ)| ≤ finrank ℚ F * (house (b' i) * house (x : F)) :=
      (abs_trace_le_degree_mul_house2 _).trans
        (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hxh := house_nonneg (x : F)
    calc |(q i : ℝ)| * (2 * G) ≤ (finrank ℚ F * (house (b' i) * house (x : F))) * (2 * G) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * finrank ℚ F * house (x : F) * (house (b' i) * G) := by ring
      _ ≤ 2 * finrank ℚ F * house (x : F) * 4 := mul_le_mul_of_nonneg_left (hb' i) (by positivity)
      _ = 8 * finrank ℚ F * house (x : F) := by ring
  have hX : ∀ J : Finset (Fin r),
      |X J| * Real.exp (ℓ * J.card) ≤ 8 * finrank ℚ F ^ 2 * house (x : F) := by
    intro J
    have he := (Real.exp_pos (ℓ * J.card)).le
    calc |X J| * Real.exp (ℓ * J.card)
        ≤ (∑ i, |(q i : ℝ)| * |(c i J : ℝ)|) * Real.exp (ℓ * J.card) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ = ∑ i, |(q i : ℝ)| * (|(c i J : ℝ)| * Real.exp (ℓ * J.card)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, |(q i : ℝ)| * (2 * G) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw i J) (abs_nonneg _)
      _ ≤ ∑ _i : Fin (finrank ℚ F), 8 * finrank ℚ F * house (x : F) :=
          Finset.sum_le_sum fun i _ ↦ hq i
      _ = 8 * finrank ℚ F ^ 2 * house (x : F) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  intro J
  have hCardJLeR : (J.card : ℝ) ≤ r := by
    exact_mod_cast (Finset.card_le_univ J).trans (Fintype.card_fin r).le
  have hExpProductLe : Real.exp Λ * Real.exp (ℓ * J.card) ≤ Real.exp (2 * Λ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hCardJLeR hℓ])
  have hdiff : |(((c0 + c1) J : ℤ) : ℝ) - X J| ≤ Real.exp Λ := by
    have := hCoeffRelation J
    rw [← abs_neg]
    convert this using 2
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have he := (Real.exp_pos (ℓ * J.card)).le
  calc |(((c0 + c1) J : ℤ) : ℝ)| * Real.exp (ℓ * J.card)
      ≤ (|X J| + Real.exp Λ) * Real.exp (ℓ * J.card) := by
        gcongr
        calc |(((c0 + c1) J : ℤ) : ℝ)| = |X J + ((((c0 + c1) J : ℤ) : ℝ) - X J)| := by ring_nf
          _ ≤ |X J| + |(((c0 + c1) J : ℤ) : ℝ) - X J| := abs_add_le _ _
          _ ≤ |X J| + Real.exp Λ := by gcongr
    _ = |X J| * Real.exp (ℓ * J.card) + Real.exp Λ * Real.exp (ℓ * J.card) := by ring
    _ ≤ 8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ) := add_le_add (hX J) hExpProductLe

end ArithmeticCore.NumberFields

end
