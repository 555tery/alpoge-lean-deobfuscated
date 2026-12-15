/- Reading edition
Bounds the imported constants and their recurrence by exponential towers, then transfers
the resulting recurrence estimate to an explicit function of three natural parameters.
-/

import P.Arithmetic.D.DoubleExponentialPrimeDefectBound
import P.Roth.C.ComputableSubspaceTheoremAssembly
import P.Roth.S.SubspaceTheoremCorollaries
import P.Roth.B.BasicHeightLowerBounds

namespace ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.E

def defaultKappa30 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30_2 (importedKappa29 (blockPrimeSelectionBound
    PrimeDefectBounds.exponentialBound importedBlockSize) compositeKappa)

theorem default_kappa30_valid : IntegralNormalHeightBound defaultKappa30 :=
  annihilator_bound_of_integer_vanishing PrimeDefectBounds.uniform_integer_vanishing_default
      number_field_vanishing_reduction prime_selection_of_integer_vanishing prime_selection_transfer
      relation_system_size_bounds2
    discriminant_height_bounds arithmetic_solution_existence final_null_membership normal_height_from_bounded_weights

theorem default_kappa39_valid :
    UniformZeroSumProximityBound
      (importedKappa39 defaultKappa30 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
          (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant) :=
  bound_chain_of default_kappa30_valid wedge_height_bound_assembly2 unit_equation_reduction linear_forms_estimate
      successive_minima_product_bound
    reduced_basis_bound2 compound_matrix_identities determinant_min_product_bound ultrametric_determinant_bound
        complementary_wedge_normal large_gap_span_bound
    integral_vector_scaling_bound rigid_tail_forces_vanishing_subsum

theorem default_rec_bound_valid :
    ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant (kappa40_2 (importedKappa39 defaultKappa30
        secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
        (wedgeRigidityConstant secondMinkowskiConstant)
      integralPointScalingConstant)) heightGapDenominator) :=
  recurrence_bound_of_subspace default_kappa39_valid

theorem rec_estimate_mono {n e d A A' : ℕ} (h : exponentialPolynomialZeroBound n e d A) (hA : A ≤ A') :
    exponentialPolynomialZeroBound n e d A' := by
  intro K _ _ hK α P hα hP k hk hNonzero
  refine (h K hK α P hα hP k hk hNonzero).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) ?_)
  have h₁ := form_height_nonneg α
  have h₂ : 0 ≤ ∑ i, formHeight2 (fun j : Fin (e + 1) => (P i).coeff j) := Finset.sum_nonneg fun i _ => form_height_nonneg _
  have h₃ := log_abs_discr_nonneg30 (K := K)
  simp only [exponentialPolynomialHeight]
  linarith

def explicitRecBound (n e d : ℕ) : ℕ := 2 ^ 2 ^ StatementData.expTower 4 (n + e + d + 440)

namespace ExplicitConstantsForm2
open TowerArith

variable {y n N q d t s u : ℕ}

theorem sq_le_two_pow_of_four_le (hy : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

theorem below_of_le_two_pow {h a : ℕ} (ha : a ≤ 2 ^ y) : ImportedBelow h y 0 a := tower_bound_of_le_two_pow ha

theorem below_of_le_base {h a : ℕ} (ha : a ≤ y) : ImportedBelow h y 0 a :=
  below_of_le_two_pow (ha.trans Nat.lt_two_pow_self.le)

theorem pow_below_of_le_base {h a b : ℕ} (hy : 4 ≤ y) (ha : a ≤ y + 1) (hb : b ≤ y) : ImportedBelow h y 0 (a ^ b) :=
  calc a ^ b ≤ (2 ^ y) ^ y :=
        (Nat.pow_le_pow_left (ha.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) b).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos y) hb)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ 2 ^ StatementData.expTower h y :=
        Nat.pow_le_pow_right two_pos ((sq_le_two_pow_of_four_le hy).trans (Nat.pow_le_pow_right two_pos (le_tower h y)))

theorem four_pow_le_two_pow_double (m : ℕ) : 4 ^ m ≤ 2 ^ (2 * m) := by rw [pow_mul]; norm_num

theorem four_pow_half_sub_one_le (m : ℕ) : 4 ^ (m / 2) - 1 ≤ 2 ^ (2 * m) :=
  (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (four_pow_le_two_pow_double m))

theorem kappa6_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) :
    ImportedBelow 0 y 10 (logSizeBound3 N q) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  exact ((((c 8).mul (hq.add (c 1))).mul hN |>.of_le2 (Nat.log_le_self 2 _)).add (c 1)).mono (by decide)

theorem kappa7_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) : ImportedBelow 0 y 20 (auxCount3 N q) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have hb := kappa6_below hy hN hq
  exact ((hN.add ((hb.add (c 1)).mul hN)).add hb).mono (by decide)

theorem kappa8_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) : ImportedBelow 0 y 30 (logOffset2 N q) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  exact (((kappa6_below hy hN hq).add ((c 2).mul (kappa7_below hy hN hq))).add (c 4)).mono (by decide)

theorem kappa9_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (ht : ImportedBelow 0 y 0 t) :
    ImportedBelow 0 y 40 (exponentScale N q t) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  exact ((((c 16).mul hN).mul (kappa8_below hy hN hq)).mul (ht.add (c 1))).mono (by decide)

theorem kappa5_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (ht : ImportedBelow 0 y 0 t) : ImportedBelow 0 y 15 (rankBound2 N t) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  exact (((((c 24).mul hN).mul (hN.add (c 1))).mul (ht.add (c 1))).pow 2).mono (by decide)

theorem kappa10_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (ht : ImportedBelow 0 y 0 t) :
    ImportedBelow 1 y 50 (wittLength N q t) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  exact (((c 2).mul ((((kappa9_below hy hN hq ht).add (c 3)).add (kappa6_below hy hN hq)).add (c 1))).exp.of_le2
    (four_pow_half_sub_one_le _)).mono (by decide)

theorem kappa11_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) : ImportedBelow 0 y 50 (heightParam2 N q d t) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  exact (((((c 2).mul hd).mul (hN.pow 2)).mul ((kappa9_below hy hN hq ht).add (kappa8_below hy hN hq))).add
    (c 1)).mono (by decide)

theorem kappa12_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) : ImportedBelow 1 y 70 (relationDegree N q d t) := by
  have c := @tower_bound_of_le_two_pow_twenty 1 y hy
  have hm := kappa10_below hy hN hq ht
  exact ((((((c 4).mul hm).add (c 1)).mul (hm.add (c 1))).mul ((kappa5_below hy hN ht).up.add (c 1))).add
    ((c 8).mul (kappa11_below hy hN hq hd ht).up) |>.add (c 5)).mono (by decide)

theorem kappa13_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) : ImportedBelow 1 y 70 (approxDenominator N q d t) := by
  have c := @tower_bound_of_le_two_pow_twenty 1 y hy
  exact (hd.up.mul (((((kappa10_below hy hN hq ht).add (c 1)).mul hN.up).mul
    ((kappa9_below hy hN hq ht).add (kappa8_below hy hN hq)).up).add (c 1))).mono (by decide)

theorem kappa14_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) : ImportedBelow 1 y 80 (degreeProduct N q d t) :=
  ((hN.mul ((kappa9_below hy hN hq ht).add (kappa8_below hy hN hq))).up.mul (kappa12_below hy hN hq hd ht)).mono
    (by decide)

theorem kappa15_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (ht : ImportedBelow 0 y 0 t) :
    ImportedBelow 0 y 50 (maxExponent2 N q t) :=
  (((kappa9_below hy hN hq ht).mul hN).mul (kappa5_below hy hN ht)).mono (by decide)

theorem kappa16_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) : ImportedBelow 3 y 90 (importedOrder N q d t) := by
  have c := @tower_bound_of_le_two_pow_twenty 1 y hy
  have hm := kappa10_below hy hN hq ht
  have hds := kappa14_below hy hN hq hd ht
  have four : ImportedBelow 2 y 52 (4 ^ wittLength N q t) := (((c 2).mul hm).exp.of_le2 (four_pow_le_two_pow_double _)).mono (by decide)
  have base : ImportedBelow 3 y 84 (2 * degreeProduct N q d t + 2) := (((c 2).mul hds).add (c 2)).up.up.mono (by decide)
  exact ((base.compare_rescaled_matrices four).add ((hm.add (c 1)).mul hds).up.up).mono (by decide)

theorem kappa17_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) (hu : ImportedBelow 0 y 0 u) : ImportedBelow 3 y 100 (degreeIncrement N q d t u) := by
  have c := @tower_bound_of_le_two_pow_twenty 3 y hy
  have a3 := (kappa11_below hy hN hq hd ht).up.up.up
  have hBetaLe5 := (kappa12_below hy hN hq hd ht).up.up
  have e3 := (kappa13_below hy hN hq hd ht).up.up
  have zeroOneInfinity := hN.up.up.up
  have x := ((((c 2).mul hBetaLe5).mul ((((c 2).mul a3).mul e3).add ((c 2).mul a3))).add hBetaLe5).add
    (((c 2).mul (kappa16_below hy hN hq hd ht)).mul zeroOneInfinity)
  exact (((hd.up.up.up.mul zeroOneInfinity).mul (hu.up.up.up.add (c 1))).mul x).mono (by decide)

def kappa18Offset (N q d t u : ℕ) : ℕ := d * importedOrder N q d t + importedOrder N q d t + degreeIncrement N q d t u + 2

theorem kappa18_shifted_succ_le (N q d t u j : ℕ) :
    degreeSeq N q d t u (j + 1) + kappa18Offset N q d t u ≤ (5 * d + 5) * (degreeSeq N q d t u j + kappa18Offset N q d t u) := by
  have hk : importedOrder N q d t + 2 + degreeIncrement N q d t u ≤ kappa18Offset N q d t u := by unfold kappa18Offset; omega
  have hk' : d * importedOrder N q d t ≤ kappa18Offset N q d t u := by unfold kappa18Offset; omega
  cases j with
  | zero =>
    show d * importedOrder N q d t + kappa18Offset N q d t u ≤ (5 * d + 5) * (0 + kappa18Offset N q d t u)
    nlinarith
  | succ j =>
    show degreeSeq N q d t u (j + 1) + importedOrder N q d t +
        (d - 1) * (4 * (degreeSeq N q d t u (j + 1) + importedOrder N q d t) + 2 + degreeIncrement N q d t u) + kappa18Offset N q d t u ≤
      (5 * d + 5) * (degreeSeq N q d t u (j + 1) + kappa18Offset N q d t u)
    have h₁ : (d - 1) * (4 * (degreeSeq N q d t u (j + 1) + importedOrder N q d t) + 2 + degreeIncrement N q d t u) ≤
        d * (4 * (degreeSeq N q d t u (j + 1) + importedOrder N q d t) + 2 + degreeIncrement N q d t u) :=
      Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    have h₂ := Nat.mul_le_mul_left d hk
    have h₃ : importedOrder N q d t ≤ kappa18Offset N q d t u := by omega
    have h₄ := Nat.mul_le_mul_left d h₃
    nlinarith

theorem kappa18_shifted_le_geometric (N q d t u j : ℕ) :
    degreeSeq N q d t u j + kappa18Offset N q d t u ≤ (5 * d + 5) ^ j * kappa18Offset N q d t u := by
  induction j with
  | zero => simp [degreeSeq]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (kappa18_shifted_succ_le N q d t u j).trans (Nat.mul_le_mul_left _ ih)

theorem kappa18_le_of_index_le_succ (N q d t u : ℕ) {j : ℕ} (hj : j ≤ d + 1) :
    degreeSeq N q d t u j ≤ (5 * d + 5) ^ (d + 1) * kappa18Offset N q d t u :=
  (Nat.le_add_right _ _).trans ((kappa18_shifted_le_geometric N q d t u j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)))

theorem kappa18_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) (hu : ImportedBelow 0 y 0 u) {j : ℕ} (hj : j ≤ d + 1) : ImportedBelow 3 y 120
        (degreeSeq N q d t u j) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have hk := kappa16_below hy hN hq hd ht
  have hS : ImportedBelow 3 y 110 (kappa18Offset N q d t u) :=
    ((((hd.up.up.up.mul hk).add hk).add (kappa17_below hy hN hq hd ht hu)).add (tower_bound_of_le_two_pow_twenty (h := 3) hy 2)).mono
      (by decide)
  have hP : ImportedBelow 3 y 6 ((5 * d + 5) ^ (d + 1)) :=
    ((((c 5).mul hd).add (c 5)).up.compare_rescaled_matrices (hd.add (c 1))).up.up.mono (by decide)
  exact ((hP.mul hS).of_le2 (kappa18_le_of_index_le_succ N q d t u hj)).mono (by decide)

theorem kappa19_succ_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) (hu : ImportedBelow 0 y 0 u) : ImportedBelow 3 y 130 (slotDegreeBound N q d t u (d + 1)) := by
  have c := @tower_bound_of_le_two_pow_twenty 3 y hy
  exact ((((c 4).mul ((kappa18_below hy hN hq hd ht hu (j := d + 1 - 1) (by omega)).add
    (kappa16_below hy hN hq hd ht))).add (c 2)).add (kappa17_below hy hN hq hd ht hu)).mono (by decide)

theorem kappa20_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (ht : ImportedBelow 0 y 0 t) :
    ImportedBelow 1 y 25 (controlCount N q t) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  exact (hq.up.mul (((kappa5_below hy hN ht).add (c 1)).up.compare_rescaled_matrices hN)).mono (by decide)

theorem kappa21_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) : ImportedBelow 1 y 90 (heightCap N q d t) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have c1 := @tower_bound_of_le_two_pow_twenty 1 y hy
  have a1 := (kappa11_below hy hN hq hd ht).up
  exact (((((((c1 4).mul a1).mul (kappa13_below hy hN hq hd ht)).add ((c1 4).mul a1)).add
    (((kappa15_below hy hN hq ht).up.mul (kappa20_below hy hN hq ht)).mul ((((c 8).mul hd).mul hN).add (c 8)).up)).add
    ((c1 4).mul hN.up)).add (c1 4)).mono (by decide)

theorem kappa22_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) (hu : ImportedBelow 0 y 0 u) : ImportedBelow 3 y 150 (totalSize N q d t u) := by
  have c := @tower_bound_of_le_two_pow_twenty 3 y hy
  have hm := (kappa10_below hy hN hq ht).up.up
  have hr := (kappa5_below hy hN ht).up.up.up
  have ha := (kappa11_below hy hN hq hd ht).up.up.up
  have hT := (kappa12_below hy hN hq hd ht).up.up
  have he := (kappa13_below hy hN hq hd ht).up.up
  have hg := (kappa15_below hy hN hq ht).up.up.up
  have hds := (kappa14_below hy hN hq hd ht).up.up
  have hw := (kappa21_below hy hN hq hd ht).up.up
  have hn := (kappa20_below hy hN hq ht).up.up
  exact (((((((((((((((((((hN.up.up.up.add hq.up.up.up).add hd.up.up.up).add ht.up.up.up).add hu.up.up.up).add
    hm).add hr).add ha).add hT).add he).add hg).add hds).add (kappa16_below hy hN hq hd ht)).add
    (kappa17_below hy hN hq hd ht hu)).add (kappa18_below hy hN hq hd ht hu le_rfl)).add
    (kappa19_succ_below hy hN hq hd ht hu)).add hw).add hn).add (c 10)).pow 8).mono (by decide)

theorem kappa28_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) (hu : ImportedBelow 0 y 0 u) : ImportedBelow 1 y 90 (compositeKappa N q d t u) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have c1 := @tower_bound_of_le_two_pow_twenty 1 y hy
  have he := kappa13_below hy hN hq hd ht
  have hg := (kappa15_below hy hN hq ht).up
  have hr := (kappa5_below hy hN ht).up
  have hn := kappa20_below hy hN hq ht
  have hW : ImportedBelow 0 y 20 (kappa24_2 N d) :=
    (((((((c 16).mul ((hd.add (c 1)).pow 2)).add ((hd.add (c 1)).mul (hN.pow 2))).add ((hd.add (c 1)).mul hN)).add
      ((c 2).mul hN)).add hd).add (c 3)).mono (by decide)
  have hI : ImportedBelow 1 y 80 (kappa25_2 N q d t u) :=
    (((((c 8).mul (hN.add (c 1))).up.mul (he.add (c1 1))).mul hW.up)).mono (by decide)
  have hF : ImportedBelow 1 y 80 (kappa26_2 N q d t u) :=
    (((((c 16).mul ((hd.add (c 1)).pow 2)).up.mul (((((((c1 2).add (hn.mul hd.up)).add
      (((hd.add (c 2)).up.mul hg).mul hn)).add ((hg.mul hn).mul hd.up)).add hn).add ((hr.mul hn).mul hd.up)).add
      (hr.mul hd.up))).add hN.up).add (c1 1)).mono (by decide)
  have hP : ImportedBelow 1 y 20 (kappa27_2 N q d t u) :=
    (((c1 2).mul ((hN.up.compare_rescaled_matrices hN).of_le2 (Nat.factorial_le_pow N))).add
      ((((c1 64).mul ((hd.add (c 1)).pow 3).up).mul (hu.add (c 1)).up).mul hN.up)).mono (by decide)
  exact (((((hg.add hr).add (he.mul hd.up)).add hd.up).add (c1 4)).mul (((hI.add hF).add hP).add (c1 1))).mono
    (by decide)

theorem default_kappa30_below (hy : 20 ≤ y) (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) (hu : ImportedBelow 0 y 0 u) : ImportedBelow 4 y 340 (defaultKappa30 N q d t u) := by
  have slotLabels := @tower_bound_of_le_two_pow_twenty 4 y hy
  have hk : ImportedBelow 3 y 160 (5 * totalSize N q d t u ^ 2) :=
    ((tower_bound_of_le_two_pow_twenty (h := 3) hy 5).mul ((kappa22_below hy hN hq hd ht hu).pow 2)).mono (by decide)
  have hs : ImportedBelow 3 y 190 (importedBlockSize (5 * totalSize N q d t u ^ 2)) :=
      (block_size_tower_bound (by omega) hk.absorb_shift).restore_shift.mono (by decide)
  have hB : ImportedBelow 4 y 320 (PrimeDefectBounds.exponentialBound (importedBlockSize (5 * totalSize N q d t u ^ 2))) :=
    (PrimeDefectBounds.imported_below_succ_default (by omega) hs.absorb_shift).restore_shift.mono (by decide)
  exact ((((((hB.add (slotLabels 1)).mul (hs.up.add (slotLabels 1))).add (slotLabels 1)).mul
    ((kappa28_below hy hN hq hd ht hu).up.up.up.add (slotLabels 1))).add (hu.up.up.up.up.add (slotLabels 1))).add
    (((slotLabels 6).mul (hd.up.up.up.up.pow 2)).mul (hN.up.up.up.up.pow 2))).mono (by decide)

theorem kappa37_succ_below (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (hs : ImportedBelow 0 y 10 s) (hu : ImportedBelow 0 y 20 u) :
    ImportedBelow 4 y 370 (wedgeHeightBoundConstant defaultKappa30 secondMinkowskiConstant
        (reducedBasisConstant integralApproximationDegreeFactor) n (n + 1) d s u) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have slotLabels := @tower_bound_of_le_two_pow_twenty 4 y hy
  have hnNonneg : ImportedBelow 0 y 0 n := below_of_le_base hn
  have hPowDvdPow : ImportedBelow 0 y 0 d := below_of_le_base hd
  have hR : ImportedBelow 0 y 0 ((n + 1) ^ n) := pow_below_of_le_base (by omega) (by omega) hn
  have hnR : ImportedBelow 0 y 10 (n + (n + 1) + 1) := ((hnNonneg.add (hnNonneg.add (c 1))).add (c 1)).mono (by decide)
  have htSpec : ImportedBelow 0 y 20 (2 * (n + (n + 1) + 1) * (s + 1) - 1) :=
    ((((c 2).mul hnR).mul (hs.add (c 1))).of_le2 (Nat.sub_le _ _)).mono (by decide)
  have hLogNonneg3 := fun k =>
    (default_kappa30_below (y := y + 20) (by omega)
      ((below_of_le_two_pow ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos hn)) :
        ImportedBelow 0 y 0 (n.choose k)).mono (by decide)).absorb_shift
      (hR.mono (by decide)).absorb_shift (hPowDvdPow.mono (by decide)).absorb_shift htSpec.absorb_shift hu.absorb_shift).restore_shift
  have hsum := Finset.sum_le_card_nsmul (Finset.range n)
    (fun k => defaultKappa30 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) _
    fun k _ => hLogNonneg3 k
  have hSumBound8 : ImportedBelow 4 y 362 (∑ k ∈ Finset.range n,
      defaultKappa30 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) :=
    (((below_of_le_base hn : ImportedBelow 4 y 0 n).mul (le_rfl : ImportedBelow 4 y (20 + 340) _)).of_le2
      (hsum.trans_eq (by rw [Finset.card_range, smul_eq_mul]))).mono (by decide)
  have hCLe : ImportedBelow 0 y 12 (secondMinkowskiConstant n (n + 1) d) :=
    ((c 6).mul ((((hnNonneg.add (c 1)).pow 2).mul ((hPowDvdPow.add (c 1)).pow 2)).mul ((hR.add hPowDvdPow).add (c 2)))).mono
      (by decide)
  have hCe : ImportedBelow 0 y 10 (reducedBasisConstant integralApproximationDegreeFactor n (n + 1) d) :=
    ((((pow_below_of_le_base (by omega) (by omega) hn : ImportedBelow 0 y 0 (2 ^ n)).mul hnNonneg).add (hnNonneg.pow 2)).add
      (hnNonneg.mul (((c 2).mul hPowDvdPow).mul (hPowDvdPow.add (c 1))))).mono (by decide)
  have hFactor2 : ImportedBelow 0 y 0 n.factorial :=
    (pow_below_of_le_base (by omega) (by omega) hn : ImportedBelow 0 y 0 (n ^ n)).of_le2 (Nat.factorial_le_pow n)
  have hsq := ((hnNonneg.add (hnNonneg.add (c 1))).add (c 2)).pow 2
  have hpre := ((((((hCLe.add hCe).add (c 1)).mul hsq).mul (hPowDvdPow.add (c 1))).mul (hFactor2.add (c 1))).mul (hs.add (c 1)))
  exact (hpre.up.up.up.up.mul ((slotLabels 1).add hSumBound8)).mono (by decide)

theorem default_kappa39_below (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (ht : ImportedBelow 0 y 0 t) :
    ImportedBelow 4 y 380
      (importedKappa39 defaultKappa30 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
          (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant n d t) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have slotLabels := @tower_bound_of_le_two_pow_twenty 4 y hy
  have hnNonneg : ImportedBelow 0 y 0 n := below_of_le_base hn
  have hPowDvdPow : ImportedBelow 0 y 0 d := below_of_le_base hd
  have hR : ImportedBelow 0 y 0 ((n + 1) ^ n) := pow_below_of_le_base (by omega) (by omega) hn
  have hnR : ImportedBelow 0 y 10 (n + (n + 1) + 1) := ((hnNonneg.add (hnNonneg.add (c 1))).add (c 1)).mono (by decide)
  have hs : ImportedBelow 0 y 10 (n ^ 2 * (t + 1) - 1) :=
    (((hnNonneg.pow 2).mul (ht.add (c 1))).of_le2 (Nat.sub_le _ _)).mono (by decide)
  have hu : ImportedBelow 0 y 20 (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1) :=
    ((((((c 2).mul hR).mul (hnNonneg.pow 2)).mul hnR).mul (ht.add (c 1))).of_le2 (Nat.sub_le _ _)).mono (by decide)
  have hCLe : ImportedBelow 0 y 12 (secondMinkowskiConstant n (n + 1) d) :=
    ((c 6).mul ((((hnNonneg.add (c 1)).pow 2).mul ((hPowDvdPow.add (c 1)).pow 2)).mul ((hR.add hPowDvdPow).add (c 2)))).mono
      (by decide)
  have hPowerBound17 : ImportedBelow 0 y 20 (wedgeRigidityConstant secondMinkowskiConstant n (n + 1) d) :=
    ((hnNonneg.mul hCLe).add ((((c 16).mul (hR.add (c 1))).mul (pow_below_of_le_base (by omega) (by omega) hn :
      ImportedBelow 0 y 0 (2 ^ n))).mul ((hnNonneg.add (c 1)).pow 3))).mono (by decide)
  have hB : ImportedBelow 0 y 40 ((secondMinkowskiConstant n (n + 1) d + wedgeRigidityConstant secondMinkowskiConstant n
      (n + 1) d + integralPointScalingConstant d + 1) *
      (0 + 1) * (n + (n + 1) + 1) * (d + 1) * ((n + 1) ^ n + 1)) :=
    (((((((hCLe.add hPowerBound17).add ((c 2).mul hPowDvdPow |>.add (c 2))).add (c 1)).mul ((c 0).add (c 1))).mul hnR).mul
      (hPowDvdPow.add (c 1))).mul (hR.add (c 1))).mono (by decide)
  have hG := kappa37_succ_below hy hn hd hs hu
  exact ((((((c 8).mul (hnNonneg.pow 2)).mul (ht.add (c 1))).mul hB).up.up.up.up.mul (hG.add (slotLabels 1))).add
    (((pow_below_of_le_base (by omega) (by omega) hn : ImportedBelow 0 y 0 (4 ^ n)).mul hnNonneg).mul
      ((((c 2).mul (c 0)).add hnNonneg).add (c 1))).up.up.up.up).mono (by decide)

theorem default_kappa40_zero_below (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    ImportedBelow 4 y 400 (kappa40_2 (importedKappa39 defaultKappa30 secondMinkowskiConstant
        (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
      integralPointScalingConstant) n d 0) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have ht : ImportedBelow 0 y 10 ((0 + 1) * (n.choose 2 + 1)) :=
    (((c 0).add (c 1)).mul ((below_of_le_two_pow ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos hn)) : ImportedBelow 0 y 0 (n.choose 2)).add (c 1))).mono (by decide)
  have hA := (default_kappa39_below (y := y + 10) (n := n) (d := d) (by omega) (by omega) (by omega) ht.absorb_shift).restore_shift
  exact ((hA.add (((tower_bound_of_le_two_pow_twenty (h := 4) hy 2).mul (below_of_le_base hn)).mul (below_of_le_base hn)))).mono
    (by decide)

theorem default_rec_bound_below {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    ImportedBelow 4 y 420 (exponentialZeroBoundConstant (kappa40_2 (importedKappa39 defaultKappa30 secondMinkowskiConstant
        (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
      integralPointScalingConstant)) heightGapDenominator n e d) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have c1 := @tower_bound_of_le_two_pow_twenty 1 y hy
  have slotLabels := @tower_bound_of_le_two_pow_twenty 4 y hy
  have hPowDvdPow : ImportedBelow 0 y 0 d := below_of_le_base hd
  have hK : ImportedBelow 1 y 20 (heightGapDenominator d) :=
    (((c1 2).mul hPowDvdPow.up).mul ((hPowDvdPow.up.mul ((((c 2).mul (pow_below_of_le_base (by omega) (by omega) hd :
      ImportedBelow 0 y 0 (6 ^ d))).add (c 1)).up.compare_rescaled_matrices (hPowDvdPow.add (c 1)))).add (c1 1))).mono (by decide)
  have hM : ImportedBelow 4 y 400 (maxConstantUpTo (kappa40_2 (importedKappa39 defaultKappa30 secondMinkowskiConstant
      (reducedBasisConstant integralApproximationDegreeFactor)
      (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant)) n d) := by
    unfold maxConstantUpTo
    exact Finset.sup_le fun m hm => default_kappa40_zero_below hy ((Finset.mem_range.1 hm).le.trans hn) hd
  have hPeriod2 : ImportedBelow 4 y 0 n := below_of_le_base hn
  have hEstimate12 : ImportedBelow 4 y 0 e := below_of_le_base he
  have CliffordSums := hK.up.up.up
  have p := (slotLabels 2).mul ((hPeriod2.pow 2).add (slotLabels 2))
  exact ((((slotLabels 2).mul CliffordSums).mul ((p.mul ((hPeriod2.add (slotLabels 1)).add (hPeriod2.mul hEstimate12))).add hM)).add
    ((CliffordSums.mul ((p.mul hPeriod2).mul hEstimate12)).pow 2)).mono (by decide)

theorem rec_bound_le_explicit (n e d : ℕ) :
    exponentialZeroBoundConstant (kappa40_2 (importedKappa39 defaultKappa30 secondMinkowskiConstant
        (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
      integralPointScalingConstant)) heightGapDenominator n e d ≤ explicitRecBound n e d := by
  have key := default_rec_bound_below (n := n) (e := e) (d := d) (y := n + e + d + 20) (by omega) (by omega) (by omega) (by omega)
  unfold explicitRecBound
  rw [show n + e + d + 440 = n + e + d + 20 + 420 by omega]
  exact key

end ExplicitConstantsForm2

theorem explicit_rec_bound_valid : ExponentialPolynomialZeroBounds explicitRecBound := fun n e d =>
  rec_estimate_mono (default_rec_bound_valid n e d) (ExplicitConstantsForm2.rec_bound_le_explicit n e d)

end ArithmeticCore.Roth2.Subspace2
