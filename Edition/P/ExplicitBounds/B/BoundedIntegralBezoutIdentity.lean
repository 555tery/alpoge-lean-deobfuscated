/- Reading edition
Uses power basis representatives to construct an integral Bézout identity with a nonzero
integer right side and explicit bounds on that integer and one coefficient.
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.ExplicitBounds.H.HouseAndEmbeddingNormEstimates
import P.ExplicitBounds.S.SmallIntegralGeneratorsAndDiscriminants
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic
import P.Arithmetic.H.HeightBoundEliminationSetup
import P.Arithmetic.N.NumberFieldVanishingTransferBounds
import P.Arithmetic.U.UniformArithmeticVanishingBounds
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.H.HomogeneousFrobeniusLiftInSpan
import P.CoordinateModels.B.BoundedExponentPrimeFactorGroups
import P.AdditionalResults.A.AbcAndUniformHeightStatements
import P.Auxiliary.A.AbcConjectureStatement
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_intCast_mul_pow_le (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs, house_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)
    (abs_nonneg _)

private theorem absNorm_span_le_house_pow (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
    ← NumberFieldBounds.prod_embedding_norm_eq_abs_norm,
    ← NumberFieldBounds.card_complex_embeddings_eq_finrank, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ =>
    (norm_embedding_le_house _ σ.toRingHom).trans (le_max_right _ _)

private theorem exists_small_powerBasis_remainder (θ : 𝓞 F) (pb : PowerBasis ℚ F) (hpb : pb.gen = θ)
    (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ) (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have hθ : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) (hpb ▸ hθ) x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hMonic : (minpoly ℤ (θ : F)).Monic := minpoly.monic hθ
  set q := p %ₘ minpoly ℤ (θ : F)
  have hDegLt : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p hMonic (minpoly.ne_one ℤ _)).trans_le ?_
    rw [← hMonic.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ]
    exact minpoly.natDegree_le _
  have hq : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    apply RingOfIntegers.ext
    have h : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q :=
      (Polynomial.aeval_algebraMap_apply F θ q).symm
    have hp' : Polynomial.aeval (θ : F) p = Algebra.discr ℚ pb.basis • (x : F) := hp
    rw [h, Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _), hp', ← hn]
    simp [Algebra.smul_def]
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i,
    ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq, Polynomial.aeval_eq_sum_range' hDegLt, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Int.mul_ediv_add_emod (q.coeff i) ν]
    ring
  · push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F :=
          Finset.sum_le_sum fun i hi => (house_intCast_mul_pow_le _ _ _).trans <| by
            have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
            gcongr
            · rw [abs_of_nonneg (by exact_mod_cast h0)]
              exact_mod_cast (Int.emod_lt_of_pos _ hν).le
            · exact le_max_left _ _
            · exact (Finset.mem_range.1 hi).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem log_max_le_degree_mul_lD {x : ℝ}
    (hx : x ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) :
    Real.log (max 1 x) ≤ (finrank ℚ F + 3) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hsq : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD
  have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ one_le_two
  have hle : max 1 x ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [pow_add]
    exact max_le (by nlinarith) (by nlinarith)
  have hLogDiscr : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
      (finrank ℚ F + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
    push_cast
    ring
  have h := (Real.log_le_log (by positivity) hle).trans_eq hLogDiscr
  have hLogTwoLeOne3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogDiscrNonneg : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
  nlinarith [mul_le_mul_of_nonneg_left hLogTwoLeOne3 (by positivity : (0 : ℝ) ≤ finrank ℚ F + 2),
    mul_nonneg hd hLogDiscrNonneg]

theorem exists_bounded_bezout_identity {F : Type} [Field F] [NumberField F] (a c : 𝓞 F) (hc : c ≠ 0) :
    ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
      Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) +
        bezoutConstant (finrank ℚ F) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
      ArithmeticCore.HeightElimination.logHouse s ≤ finrank ℚ F * ArithmeticCore.HeightElimination.logHouse c +
          bezoutConstant (finrank ℚ F) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  obtain ⟨θ, hθ, hHouseBound⟩ := NumberFieldBounds.exists_integral_generator_house_le F
  obtain ⟨pb, hpb⟩ := NumberFieldBounds.exists_powerBasis_of_adjoin_eq_top (θ : F) hθ
  obtain ⟨n, hn⟩ := NumberFieldBounds.exists_int_discr_of_integral_gen pb (hpb ▸ θ.isIntegral_coe)
  set d := finrank ℚ F
  set H := max 1 (house (θ : F))
  have hOneLeH : 1 ≤ H := le_max_left _ _
  have hnle : |(n : ℝ)| ≤ (2 * H) ^ (2 * (d * d)) := by
    simpa [← pb.finrank] using
      NumberFieldBounds.abs_discr_le_of_house_le pb n hn H hOneLeH (hpb ▸ le_max_right _ _)
  have hnNeZero : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hn, Int.cast_zero])
  have hNormSpanNe : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact fun h => hc (by simpa [h] using (Ideal.subset_span (by simp) : c ∈ Ideal.span {a, c}))
  have hNormCNe : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, hSProp, hs⟩ := exists_small_powerBasis_remainder θ pb hpb n hn s₀
    (Ideal.absNorm (Ideal.span {c}) : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero hNormCNe)
  push_cast at hSProp hs
  have hLogHLe : Real.log H ≤ (d + 3) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
      log_max_le_degree_mul_lD hHouseBound
  have hOneLeLD : 1 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
    unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
    linarith [Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F) :
      (1 : ℝ) ≤ |(discr F : ℝ)|)]
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos
  have hLogTwoLeOne3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB : (bezoutConstant d : ℝ) = 100 * ((d : ℝ) + 1) ^ 3 := by
    simp [bezoutConstant]
  refine ⟨s, n * t₀ + g * w * a, n * Ideal.absNorm (Ideal.span {a, c}), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero hnNeZero (by exact_mod_cast hNormSpanNe)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * hSProp + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hnNeZero)
    have hLogNBound : Real.log |(n : ℝ)| ≤ 2 * (d * d) * (Real.log 2 + Real.log H) := by
      have := Real.log_le_log hnpos hnle
      rwa [Real.log_pow, Real.log_mul two_ne_zero (by positivity), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat] at this
    have hA : (0 : ℝ) ≤ 2 * (d * d) := by positivity
    have hCubicBound : 2 * ((d : ℝ) * d) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hDNonneg hDNonneg) hDNonneg, mul_nonneg hDNonneg hDNonneg]
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Real.log_mul hnpos.ne' (by positivity),
      Nat.abs_cast, hB]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hLogTwoLeOne3 hLogHLe) hA,
      mul_le_mul_of_nonneg_left hOneLeLD hA, mul_le_mul_of_nonneg_right hCubicBound
          (by linarith : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F)]
  · have hOneLeNormC : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hNormCNe
    have hX1 : 1 ≤ (d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d) :=
      one_le_mul_of_one_le_of_one_le hOneLeD (one_le_mul_of_one_le_of_one_le hOneLeNormC (one_le_pow₀ hOneLeH))
    have hLogNormC : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ d * ArithmeticCore.HeightElimination.logHouse c := by
      rw [ArithmeticCore.HeightElimination.logHouse, ← Real.log_pow]
      exact Real.log_le_log (by linarith) (absNorm_span_le_house_pow c)
    have hLogLe := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    have hCubicBound : (d : ℝ) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hDNonneg hDNonneg) hDNonneg, mul_nonneg hDNonneg hDNonneg]
    rw [ArithmeticCore.HeightElimination.logHouse, hB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log d + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) + d * Real.log H := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left hLogHLe hDNonneg, mul_le_mul_of_nonneg_left hOneLeLD hDNonneg,
            mul_le_mul_of_nonneg_right hCubicBound (by linarith : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F)]

end ArithBounds.NumberFieldReduction2
