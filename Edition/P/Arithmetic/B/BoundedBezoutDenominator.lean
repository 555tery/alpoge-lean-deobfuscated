/- Reading edition
Uses the power basis discriminant and the norm of the polynomial derivative to construct a
Bézout denominator with bounded logarithmic height that clears integral coordinates.
-/

module
public import P.Arithmetic.I.IntegralPrimitiveElementHeightInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace BezoutDenominator
open NumberField Polynomial

theorem aeval_eq_sum_fin_of_degree_lt2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) (d : ℕ) (r : R[X])
    (h : r.natDegree < d) : aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]

variable {F : Type} [Field F] [NumberField F]

theorem power_basis_repr_aeval2 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) : b.repr (aeval θ r) i = (r.coeff i : ℚ) := by
  have e : aeval θ r = ∑ a : Fin d, ((r.coeff a : ℤ) : ℚ) • b a := by
    rw [aeval_eq_sum_fin_of_degree_lt2 θ d r h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

theorem eq_zero_of_aeval_zero_of_degree_lt (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (h0 : aeval θ r = 0) : r = 0 := by
  ext i
  by_cases hi : i < d
  · have := power_basis_repr_aeval2 d θ b hb r h ⟨i, hi⟩
    rw [h0, map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this.symm
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem monic_dvd_of_aeval_zero (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (f : ℤ[X]) (hMonic31 : f.Monic) (hIndexWeightEq : f.natDegree = d) (hd : 0 < d) (hf : aeval θ f = 0)
    (R : ℤ[X]) (h0 : aeval θ R = 0) : f ∣ R := by
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hIndexWeightEq; omega
  rw [← modByMonic_eq_zero_iff_dvd hMonic31]
  refine eq_zero_of_aeval_zero_of_degree_lt d θ b hb _ (hIndexWeightEq ▸ natDegree_modByMonic_lt R hMonic31 hf1) ?_
  have e : R %ₘ f + f * (R /ₘ f) = R := by simpa using modByMonic_add_div (p := R) (q := f)
  have : aeval θ R = aeval θ (R %ₘ f) + aeval θ f * aeval θ (R /ₘ f) := by
    conv_lhs => rw [← e]
    rw [map_add, map_mul]
  rw [hf, zero_mul, add_zero, h0] at this
  exact this.symm

theorem coe_aeval_ringOfIntegers (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p := by
  have := aeval_algebraMap_apply F θ p
  exact this.symm

theorem ring_of_integers_ext {x y : 𝓞 F} (h : (x : F) = (y : F)) : x = y := RingOfIntegers.ext h

theorem powers_independent_rat_of_int (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hind.map' ((algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)
      (LinearMap.ker_eq_bot.2 (fun x y h => ring_of_integers_ext h))
    convert this using 1
    funext a
    simp
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1

theorem minpoly_eq_map_of_monic (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (hMonic31 : f.Monic) (hIndexWeightEq : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ θ (by rw [aeval_map_algebraMap]; exact hf)
  have hdm : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hIndexWeightEq]
  refine (eq_of_monic_of_dvd_of_natDegree_le hm (hMonic31.map _) hdvd ?_).symm
  rw [hdm]
  by_contra hlt
  push_neg at hlt
  have e := aeval_eq_sum_fin_of_degree_lt2 θ d (minpoly ℚ θ) hlt
  rw [minpoly.aeval] at e
  have := (Fintype.linearIndependent_iff.1 hind) (fun a => (minpoly ℚ θ).coeff a) e.symm ⟨_, hlt⟩
  simp only at this
  have h1 : (minpoly ℚ θ).coeff (minpoly ℚ θ).natDegree = 1 := hm
  rw [h1] at this
  exact one_ne_zero this

theorem aeval_mod_by_monic_of_root {S : Type} [CommRing S] [Algebra ℤ S] (θ : S) (f : ℤ[X]) (hf : aeval θ f = 0) (p : ℤ[X]) :
    aeval θ (p %ₘ f) = aeval θ p := by
  have e : p %ₘ f + f * (p /ₘ f) = p := by simpa using modByMonic_add_div (p := p) (q := f)
  conv_rhs => rw [← e]
  rw [map_add, map_mul, hf, zero_mul, add_zero]

def powerBasisOfIndependentPowers2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hDimPos : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, hDimPos⟩⟩; basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp

theorem power_basis_apply_eq_pow (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hDimPos : 0 < d) (a : Fin d) : (powerBasisOfIndependentPowers2 d θ hind hd hDimPos).basis a = θ ^ (a : ℕ) :=
  (powerBasisOfIndependentPowers2 d θ hind hd hDimPos).basis_eq_pow a

theorem hDeltaNorm (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hDimPos : 0 < d) (f : ℤ[X]) (hMonic31 : f.Monic) (hIndexWeightEq : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (powerBasisOfIndependentPowers2 d θ hind hd hDimPos).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  rw [Algebra.discr_powerBasis_eq_norm, hd]
  have hg : (powerBasisOfIndependentPowers2 d θ hind hd hDimPos).gen = θ := rfl
  rw [hg, minpoly_eq_map_of_monic d θ hind f hMonic31 hIndexWeightEq hf, derivative_map, aeval_map_algebraMap]

theorem discr_mul_mem_power_span2 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hDimPos : 0 < d) (f : ℤ[X]) (hMonic31 : f.Monic) (hIndexWeightEq : f.natDegree = d)
    (hf : aeval θ f = 0) (Δ : ℤ) (hΔ : (Δ : ℚ) = Algebra.discr ℚ (powerBasisOfIndependentPowers2 d (θ : F) hind hd hDimPos).basis)
    (x : 𝓞 F) : ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hAeval6 : aeval (θ : F) f = 0 := by rw [← coe_aeval_ringOfIntegers, hf]; rfl
  have hg : IsIntegral ℤ (powerBasisOfIndependentPowers2 d (θ : F) hind hd hDimPos).gen := RingOfIntegers.isIntegral_coe θ
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hg (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hIndexWeightEq; omega
  have hlt : (p %ₘ f).natDegree < d := hIndexWeightEq ▸ natDegree_modByMonic_lt p hMonic31 hf1
  refine ⟨fun a => (p %ₘ f).coeff a, ?_⟩
  rw [← aeval_eq_sum_fin_of_degree_lt2 θ d _ hlt]
  apply ring_of_integers_ext
  rw [coe_aeval_ringOfIntegers, aeval_mod_by_monic_of_root (θ : F) f hAeval6 p]
  have hp' : aeval (θ : F) p = Algebra.discr ℚ (powerBasisOfIndependentPowers2 d (θ : F) hind hd hDimPos).basis • (x : F) := hp
  rw [hp', ← hΔ, Algebra.smul_def, map_intCast]
  simp

def derivativeMulMatrix2 (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i

theorem hBezout4 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hDimPos : 0 < d) (f : ℤ[X]) (hMonic31 : f.Monic) (hIndexWeightEq : f.natDegree = d)
    (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  have hb := power_basis_apply_eq_pow d θ hind hd hDimPos
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hIndexWeightEq; omega
  have hM : Algebra.leftMulMatrix (powerBasisOfIndependentPowers2 d θ hind hd hDimPos).basis (aeval θ (derivative f)) =
      (derivativeMulMatrix2 d f).map (algebraMap ℤ ℚ) := by
    refine Matrix.ext fun i j => ?_
    show _ = algebraMap ℤ ℚ (((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i)
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j]
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) = aeval θ ((derivative f * X ^ (j : ℕ)) %ₘ f) := by
      rw [aeval_mod_by_monic_of_root θ f hf, map_mul, map_pow, aeval_X]
    have hlt : ((derivative f * X ^ (j : ℕ)) %ₘ f).natDegree < d := by
      have := natDegree_modByMonic_lt (derivative f * X ^ (j : ℕ)) hMonic31 hf1
      omega
    rw [e]
    refine (power_basis_repr_aeval2 d θ _ hb _ hlt i).trans ?_
    simp
  have hP : aeval (aeval θ (derivative f)) (derivativeMulMatrix2 d f).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix (powerBasisOfIndependentPowers2 d θ hind hd hDimPos).basis (aeval θ (derivative f)))
        ((derivativeMulMatrix2 d f).charpoly.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hM, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    have h2 := Algebra.leftMulMatrix_injective (powerBasisOfIndependentPowers2 d θ hind hd hDimPos).basis (h1.trans (map_zero _).symm)
    rwa [aeval_map_algebraMap] at h2
  have hDetCastEqNorm : (((derivativeMulMatrix2 d f).det : ℤ) : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) := by
    rw [Algebra.norm_eq_matrix_det (powerBasisOfIndependentPowers2 d θ hind hd hDimPos).basis, hM, ← RingHom.mapMatrix_apply]
    exact RingHom.map_det (algebraMap ℤ ℚ) (derivativeMulMatrix2 d f)
  have hDetEqCharpolyConst : (derivativeMulMatrix2 d f).det = (-1) ^ d * (derivativeMulMatrix2 d f).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hR : aeval θ (derivative f * (divX (derivativeMulMatrix2 d f).charpoly).comp (derivative f) +
      C ((derivativeMulMatrix2 d f).charpoly.coeff 0)) = 0 := by
    have e := X_mul_divX_add (derivativeMulMatrix2 d f).charpoly
    have : aeval θ (derivative f * (divX (derivativeMulMatrix2 d f).charpoly).comp (derivative f) +
        C ((derivativeMulMatrix2 d f).charpoly.coeff 0)) = aeval (aeval θ (derivative f)) (derivativeMulMatrix2 d f).charpoly := by
      conv_rhs => rw [← e]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
    rw [this, hP]
  obtain ⟨g, hg⟩ := monic_dvd_of_aeval_zero d θ _ hb f hMonic31 hIndexWeightEq hDimPos hf _ hR
  refine ⟨(derivativeMulMatrix2 d f).det, hDetCastEqNorm, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX (derivativeMulMatrix2 d f).charpoly).comp (derivative f)), ?_⟩
  rw [hDetEqCharpolyConst, C_mul]
  linear_combination (-(C ((-1 : ℤ) ^ d))) * hg

theorem house_mul_le2 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_nonneg3 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem house_sum_le3 {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s, house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem hBase4 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem house_pow_le2 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using hBase4
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (house_mul_le2 _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg3 _))

theorem house_aeval_derivative_le2 (d : ℕ) (θ : F) (f : ℤ[X]) (hIndexWeightEq : f.natDegree = d) (hDimPos : 0 < d) (M : ℝ) (hMNonneg5 : 0 ≤ M)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (H : ℝ) (hOneLeH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * ((M * d) * H ^ (d - 1)) := by
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_fin_of_degree_lt2 θ d _ hlt]
  refine (house_sum_le3 _ _).trans ?_
  have hDerivativeTermHouseBound : ∀ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ (M * d) * H ^ (d - 1) := by
    intro a
    rw [zsmul_eq_mul]
    refine (house_mul_le2 _ _).trans ?_
    apply mul_le_mul _ _ (house_nonneg3 _) (by positivity)
    · refine (hint _).trans ?_
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      have ha : |((a : ℕ) : ℝ) + 1| ≤ d := by
        rw [abs_of_nonneg (by positivity)]
        have : (a : ℕ) + 1 ≤ d := a.2
        exact_mod_cast this
      exact mul_le_mul (hc _) ha (abs_nonneg _) hMNonneg5
    · refine (house_pow_le2 _ _).trans ?_
      calc house θ ^ (a : ℕ) ≤ H ^ (a : ℕ) := pow_le_pow_left₀ (house_nonneg3 _) hθ _
        _ ≤ H ^ (d - 1) := pow_le_pow_right₀ hOneLeH (by have := a.2; omega)
  calc ∑ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ ∑ a : Fin d, (M * d) * H ^ (d - 1) :=
        Finset.sum_le_sum fun a _ => hDerivativeTermHouseBound a
    _ = d * ((M * d) * H ^ (d - 1)) := by simp

theorem abs_norm_le_house_pow_finrank2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem abs_coeff_minpoly_le (d : ℕ) (θ : F) (hd : Module.finrank ℚ F = d) (f : ℤ[X])
    (hBelowFind : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ (max 1 (house θ)) ^ d * 2 ^ d := by
  have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [hBelowFind, Polynomial.coeff_map, hd] at hc
  have e : ‖(algebraMap ℤ ℚ) (f.coeff i)‖ = |(f.coeff i : ℝ)| := by
    simp [Int.norm_eq_abs]
  rw [e, max_comm] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

theorem log_height_derivative_norm_le (d : ℕ) (hDimPos : 0 < d) (N : ℤ) (H X : ℝ) (hOneLeH : 1 ≤ H) (hX : 1 ≤ X)
    (hL : Real.log H ≤ 2 * ((d : ℝ) + 1) * X)
    (hN : |(N : ℝ)| ≤ ((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :
    integerLogHeight N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hDimPos
  have hDCastNeZero : (d : ℝ) ≠ 0 := by positivity
  have hHNeZero : H ≠ 0 := by positivity
  have hMNonneg5 : H ^ d * 2 ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hHNeZero) (by norm_num)
  have hPowProductDNeZero : H ^ d * 2 ^ d * (d : ℝ) ≠ 0 := mul_ne_zero hMNonneg5 hDCastNeZero
  have hP : H ^ (d - 1) ≠ 0 := pow_ne_zero _ hHNeZero
  have hX1 : H ^ d * 2 ^ d * (d : ℝ) * H ^ (d - 1) ≠ 0 := mul_ne_zero hPowProductDNeZero hP
  have hB1 : (1 : ℝ) ≤ (d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1)) := by
    have e1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ hOneLeH
    have e2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hOneLeHPowPred : (1 : ℝ) ≤ H ^ (d - 1) := one_le_pow₀ hOneLeH
    have hOneLePowProduct : (1 : ℝ) ≤ H ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le e1 e2
    have hOneLePowProductD : (1 : ℝ) ≤ H ^ d * 2 ^ d * d := one_le_mul_of_one_le_of_one_le hOneLePowProduct hdR
    exact one_le_mul_of_one_le_of_one_le hdR (one_le_mul_of_one_le_of_one_le hOneLePowProductD hOneLeHPowPred)
  unfold integerLogHeight
  have h1 : Real.log (max 1 |(N : ℝ)|) ≤ Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :=
    Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hN)
  have h2 : Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) =
      (d : ℝ) * (2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d - 1 : ℕ) : ℝ)) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul hDCastNeZero hX1, Real.log_mul hPowProductDNeZero hP, Real.log_mul hMNonneg5 hDCastNeZero,
      Real.log_mul (pow_ne_zero _ hHNeZero) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hDimPos]; simp
  rw [hc] at h2
  have hLogDLeSubOne : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogHNonneg : 0 ≤ Real.log H := Real.log_nonneg hOneLeH
  have a1 : (2 * (d : ℝ) - 1) * Real.log H ≤ (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1) * X) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have a2 : (d : ℝ) * Real.log 2 ≤ d := mul_le_of_le_one_right (by positivity) hLogTwoLeOne
  have a3 : (d : ℝ) ≤ d * X := le_mul_of_one_le_right (by positivity) hX
  have hLogSumBound : 2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d : ℝ) - 1)) * Real.log H ≤
      (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) * X := by
    nlinarith
  have hScaledLogBound := mul_le_mul_of_nonneg_left hLogSumBound (show (0 : ℝ) ≤ d by positivity)
  have hCubicBound : (d : ℝ) * (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ≤ 4 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith
  have hBoundMulX := mul_le_mul_of_nonneg_right hCubicBound (show (0 : ℝ) ≤ X by linarith)
  rw [h2] at h1
  nlinarith

end BezoutDenominator

open BezoutDenominator Polynomial NumberField in
theorem bounded_denominator : boundedBezoutDenominator := by
  intro F _ _ d θ f hd hMonic31 hIndexWeightEq hRoot hind hH
  have hDimPos : 0 < d := hd ▸ Module.finrank_pos
  have hThetaPowers := powers_independent_rat_of_int d θ hind
  have hAeval6 : aeval (θ : F) f = 0 := by rw [← coe_aeval_ringOfIntegers, hRoot]; rfl
  have hBelowFind := minpoly_eq_map_of_monic d (θ : F) hThetaPowers f hMonic31 hIndexWeightEq hAeval6
  obtain ⟨N, hN, A, B, hAB⟩ := hBezout4 d (θ : F) hThetaPowers hd hDimPos f hMonic31 hIndexWeightEq hAeval6
  have hNEqNorm : N = Algebra.norm ℤ (aeval θ (derivative f)) := by
    have h1 := Algebra.coe_norm_int (aeval θ (derivative f))
    rw [coe_aeval_ringOfIntegers, ← hN] at h1
    exact_mod_cast h1.symm
  have hs : ((-1 : ℤ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hAbsSignPowEqOne : |(((-1 : ℤ) ^ (d * (d - 1) / 2) : ℤ) : ℝ)| = 1 := by simp
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A, C ((-1) ^ (d * (d - 1) / 2)) * B, ?_⟩, ?_, ?_⟩
  · refine mul_ne_zero hs ?_
    intro hNormZero
    have hY : aeval (θ : F) (derivative f) = 0 := by
      have : Algebra.norm ℚ (aeval (θ : F) (derivative f)) = 0 := by rw [← hN, hNormZero]; simp
      exact (Algebra.norm_eq_zero_iff).1 this
    have hlt : (derivative f).natDegree < d := by
      have := natDegree_derivative_lt (p := f) (by omega)
      omega
    have h0 := eq_zero_of_aeval_zero_of_degree_lt d (θ : F) _ (power_basis_apply_eq_pow d (θ : F) hThetaPowers hd hDimPos) _ hlt hY
    have hc := congrArg (fun p => Polynomial.coeff p (d - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have e : d - 1 + 1 = d := by omega
    rw [e] at hc
    have hlead : f.coeff d = 1 := by rw [← hIndexWeightEq]; exact hMonic31
    rw [hlead, one_mul] at hc
    have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by push_cast [Nat.cast_sub hDimPos]; ring
    rw [this] at hc
    omega
  · rw [C_mul, ← hAB]
    ring
  · have hX := one_le_log_discriminant_scale F
    have hOneLeH : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    have hc := abs_coeff_minpoly_le d (θ : F) hd f hBelowFind
    have hDerivativeHouseBound := house_aeval_derivative_le2 d (θ : F) f hIndexWeightEq hDimPos _ (by positivity) hc _ hOneLeH (le_max_right _ _)
    have hnorm := abs_norm_le_house_pow_finrank2 (aeval θ (derivative f))
    rw [coe_aeval_ringOfIntegers, hd, ← hNEqNorm] at hnorm
    have hN' : |(N : ℝ)| ≤ ((d : ℝ) * ((max 1 (house (θ : F)) ^ d * 2 ^ d * d) * max 1 (house (θ : F)) ^ (d - 1))) ^ d :=
      hnorm.trans (pow_le_pow_left₀ (house_nonneg3 _) hDerivativeHouseBound _)
    have hb := log_height_derivative_norm_le d hDimPos N _ _ hOneLeH hX hH hN'
    have e : integerLogHeight ((-1) ^ (d * (d - 1) / 2) * N) = integerLogHeight N := by
      unfold integerLogHeight
      rw [Int.cast_mul, abs_mul, hAbsSignPowEqOne, one_mul]
    rw [e]
    exact hb
  · refine discr_mul_mem_power_span2 d θ hThetaPowers hd hDimPos f hMonic31 hIndexWeightEq hRoot _ ?_
    rw [hDeltaNorm d (θ : F) hThetaPowers hd hDimPos f hMonic31 hIndexWeightEq hAeval6, ← hN]
    push_cast
    ring

end ArithmeticCore
