/- Reading edition
For simple recurrences, one sevenfold tower above k! + H + 490 serves two purposes.
Eventual nonnegativity holds from that index onward, and nonnegativity through that index
suffices for all terms.
-/

import P.Roth.S.SimpleRecurrenceStepData
import P.Roth.P.PositivityReductionAssembly
import P.Roth.E.ExplicitSubspaceTowerBound

namespace ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.E.TowerArith
open StatementData (expTower)

def sevenfoldSignBound (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

namespace ExplicitConstantsForm2
section
variable {y h c c' a n d t k H D : ℕ}

theorem tower_succ_eq_tower_two_pow (h x : ℕ) : expTower (h + 1) x = expTower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [expTower, ih, expTower]

theorem below_lower_height (ha : ImportedBelow (h + 1) y c a) : ImportedBelow h (2 ^ (y + c)) 0 a := by
  rwa [ImportedBelow, add_zero, ← tower_succ_eq_tower_two_pow]

theorem below_raise_height (ha : ImportedBelow h (2 ^ (y + c)) c' a) : ImportedBelow (h + 1) y (c + c') a := by
  rw [ImportedBelow, tower_succ_eq_tower_two_pow, ← add_assoc]
  exact ha.trans (tower_mono10 (h + 2) (tower_add_le_tower_add_input 1 (y + c) c'))

theorem below_sup_range_succ {f : ℕ → ℕ} (hf : ∀ i ≤ n, ImportedBelow h y c (f i)) : ImportedBelow h y c ((Finset.range (n + 1)).sup f) :=
  Finset.sup_le fun i hi => hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem factorial_below (ha : ImportedBelow h y c a) : ImportedBelow (h + 1) y (c + 2) a.factorial :=
  ((ha.up.compare_rescaled_matrices ha).of_le2 (Nat.factorial_le_pow a)).mono (by omega)

variable (hy : 20 ≤ y)
include hy

theorem torsion_bound_below (hd : d + 1 ≤ y) : ImportedBelow 0 y 2 (torsionBound2 d) := by
  rw [torsionBound2, mul_pow]
  exact ((pow_below_of_le_base (by omega) (by omega) hd : ImportedBelow 0 y 0 (2 ^ (d + 1))).mul
    (pow_below_of_le_base (by omega) (by omega) hd : ImportedBelow 0 y 0 (d ^ (d + 1)))).mono (by decide)

theorem height_param_below (hk : k ≤ y) (hH : H ≤ y) (hd : d + 1 ≤ y) : ImportedBelow 0 y 20 (rootHeightBound k H d) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have hK6 : ImportedBelow 0 y 0 k := below_of_le_base hk
  have H0 : ImportedBelow 0 y 0 H := below_of_le_base hH
  exact (hK6.mul (((((c 8).mul (hK6.pow 3)).mul (H0.add (c 1))).add ((torsion_bound_below hy hd).mul H0)).add (c 1))).mono
    (by decide)

theorem det_bound_below {m : ℕ} (hd : ImportedBelow 0 y 0 d) (hn : ImportedBelow 0 y 0 n) (hm : ImportedBelow 0 y 2 m) (hD : ImportedBelow 1 y 50 D)
    (ha : ImportedBelow 0 y 30 a) : ImportedBelow 3 y 100 (nonvanishingDepth d n m D a) := by
  have c1 := @tower_bound_of_le_two_pow_twenty 1 y hy
  have c2 := @tower_bound_of_le_two_pow_twenty 2 y hy
  have finiteness_branch_of_auxiliary_results := @tower_bound_of_le_two_pow_twenty 3 y hy
  have side := ((c1 2).mul hn.up).mul hD
  have N : ImportedBelow 1 y 60 ((2 * exponentRange n D) ^ n) := (((c1 2).mul (side.add (c1 1))).compare_rescaled_matrices hn).mono (by decide)
  have T : ImportedBelow 1 y 65 (monomialCountBound n D) :=
    (((hn.up.mul ((side.add ((c1 2).mul hD)).add (c1 1))).add (c1 1)).mul (hn.up.add (c1 1))).mono (by decide)
  have box : ImportedBelow 2 y 80 (coeffHeightBound n m D a) :=
    (hm.up.up.mul (((((hm.up.up.add (c2 1)).compare_rescaled_matrices T).mul
      ((T.mul ((ha.up.add hD).add (c1 1))).add (c1 1)).up).add ha.up.up).add (c2 1))).mono (by decide)
  have det : ImportedBelow 2 y 90 (determinantHeightBound ((2 * exponentRange n D) ^ n) (monomialCountBound n D) (coeffHeightBound n m D a)) :=
    (((factorial_below N).mul ((T.add (c1 2)).up.compare_rescaled_matrices N)).mul ((N.up.mul box).add (c2 1))).mono (by decide)
  exact ((N.add (c1 1)).up.up.mul ((finiteness_branch_of_auxiliary_results 3).compare_rescaled_matrices (((c2 2).mul hd.up.up).mul det))).mono (by decide)

theorem exponent_bound_below (hn : n ≤ y) (hd : d + 1 ≤ y) (ha : ImportedBelow 0 y 20 a) : ImportedBelow 4 y 150 (dominantRootBound n d a) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have c1 := @tower_bound_of_le_two_pow_twenty 1 y hy
  have finiteness_branch_of_auxiliary_results := @tower_bound_of_le_two_pow_twenty 3 y hy
  have slotLabels := @tower_bound_of_le_two_pow_twenty 4 y hy
  have n0 : ImportedBelow 0 y 0 n := below_of_le_base hn
  have d0 : ImportedBelow 0 y 0 d := below_of_le_base (by omega)
  have L := torsion_bound_below hy hd
  have ν : ImportedBelow 0 y 24 (2 * a * torsionBound2 d) := (((c 2).mul ha).mul L).mono (by decide)
  have e : ImportedBelow 0 y 30 (2 * a + 2 * a * torsionBound2 d + 2) := ((((c 2).mul ha).add ν).add (c 2)).mono (by decide)
  have hExpBound24 : ImportedBelow 1 y 12 (degreeConstant d) :=
    (((c1 4).mul (d0.up.pow 2)).mul (((d0.add (c 2)).exp.add (c1 1)).compare_rescaled_matrices (d0.add (c 1)))).mono (by decide)
  have rel : ImportedBelow 1 y 40 (boxSizeBound n d (2 * a * torsionBound2 d)) :=
    ((((((n0.mul ν).up.mul hExpBound24).add ((c 2).mul n0).up).add (c1 2)).compare_rescaled_matrices n0).add (c1 1)).mono (by decide)
  have par : ImportedBelow 1 y 50 (factorialPowBound n (boxSizeBound n d (2 * a * torsionBound2 d))) :=
    ((factorial_below n0).mul ((rel.add (c1 1)).compare_rescaled_matrices n0)).mono (by decide)
  have δ := det_bound_below hy d0 n0 (((c 2).mul n0).mono (by decide)) par e
  have κ := (((((c 2).mul n0).up.mul ((c1 3).compare_rescaled_matrices (d0.mul e))).up.up.mul δ).add (finiteness_branch_of_auxiliary_results 1)).mono (show _ ≤ 110 by decide)
  have R := (((c 16).mul ((n0.add (c 1)).pow 2)).up.up.up.mul (κ.pow 4)).mono (show _ ≤ 120 by decide)
  have E := ((slotLabels 3).compare_rescaled_matrices (d0.up.up.up.mul (((n0.up.up.up.mul R).mul ν.up.up.up).add (finiteness_branch_of_auxiliary_results 1)))).mono
    (show _ ≤ 135 by decide)
  exact (((c 2).mul L).up.up.up.up.mul (((((slotLabels 4).mul E).mul
    ((((finiteness_branch_of_auxiliary_results 2).mul R).add (finiteness_branch_of_auxiliary_results 1)).compare_rescaled_matrices n0.up.up).up).add (slotLabels 1)).add (slotLabels 2))).mono (by decide)

variable {S R : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
  (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → ImportedBelow 0 y 0 t → ImportedBelow 4 y 380 (S n d t))
  (hR : ∀ n d, n ≤ y → d ≤ y → ImportedBelow 4 y 420 (R n 0 d)) (hK : ∀ d, d ≤ y → ImportedBelow 1 y 20 (K d))
include hS hR hK

theorem step_bound_zero_below (hn : n ≤ y) (hd : d ≤ y) (ht : ImportedBelow 1 y 40 t) : ImportedBelow 5 y 450 (exponentialSumThreshold S R K n 0 d t) := by
  have c1 := @tower_bound_of_le_two_pow_twenty 1 y hy
  have widthFactor := @tower_bound_of_le_two_pow_twenty 5 y hy
  have n1 : ImportedBelow 1 y 0 n := below_of_le_base hn
  have d1 : ImportedBelow 1 y 0 d := below_of_le_base hd
  have K1 := hK d hd
  have q : ImportedBelow 1 y 50 (4 * d * (t + 1)) := (((c1 4).mul d1).mul (ht.add (c1 1))).mono (by decide)
  have le : y ≤ 2 ^ (y + 50) := (Nat.le_add_right y 50).trans Nat.lt_two_pow_self.le
  have s : ImportedBelow 5 y (50 + 380) (maxAdjustedSubspaceBound S n d t) := below_sup_range_succ fun m hm =>
    below_raise_height (hS _ m d _ (hy.trans le) ((hm.trans hn).trans le) (hd.trans le) (below_lower_height q))
  have r : ImportedBelow 4 y 420 (maxSubsumBound R n 0 d) := below_sup_range_succ fun m hm => hR m d (hm.trans hn) hd
  have p := ((((c1 6).mul K1).mul (ht.add (c1 1))).mul d1).mul (n1.pow 3)
  have one := (c1 1).add (c1 0)
  have two := (c1 2).mul K1
  have first := (((c1 2).mul (p.mul one)).add ((p.mul (c1 0)).pow 2)).add (c1 1)
  have second := (((widthFactor 2).mul ((K1.up.up.up.up.mul s).add (two.mul one).up.up.up.up)).add
    ((two.mul (c1 0)).pow 2).up.up.up.up).add (widthFactor 1)
  exact (((first.up.up.up.up.add second).add r.up).add (widthFactor 1)).mono (by decide)

theorem step_sum_below (hn : n ≤ y) (hd : d ≤ y) (ha : ImportedBelow 0 y 20 a) (hD : ImportedBelow 0 y 20 D) :
    ImportedBelow 5 y 460 (recursiveLayerBound (exponentialSumThreshold S R K) n d a D) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have c1 := @tower_bound_of_le_two_pow_twenty 1 y hy
  have n0 : ImportedBelow 0 y 0 n := below_of_le_base hn
  have d0 : ImportedBelow 0 y 0 d := below_of_le_base hd
  have G : ImportedBelow 1 y 32 (2 * expHeightBound d a) :=
    ((c1 2).mul ((c1 2).mul ((c1 3).compare_rescaled_matrices (d0.mul (((c 4).mul ha).add (c 1)))))).mono (by decide)
  have t : ImportedBelow 1 y 40 (2 * expHeightBound d a * n * a) := ((G.mul n0.up).mul ha.up).mono (by decide)
  have s := below_sup_range_succ fun m (hm : m ≤ n) => step_bound_zero_below hy hS hR hK (hm.trans hn) hd t
  exact (((s.mul (((c 1).add (((c 2).mul n0).mul ha)).add hD).up.up.up.up.up).add
    (G.mul (n0.add (((c 2).mul d0).mul ha)).up).up.up.up.up).add (tower_bound_of_le_two_pow_twenty hy 1)).mono (by decide)

theorem finite_of_below (hk : k.factorial + 1 ≤ y) (hH : H ≤ y) :
    ImportedBelow 5 y 470 (totalZeroBound (exponentialSumThreshold S R K) cubicDegreeBound k H) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have le : k ≤ y := (Nat.self_le_factorial k).trans (by omega)
  refine below_sup_range_succ fun d hd => ?_
  have d0 : ImportedBelow 0 y 0 d := below_of_le_base (by omega)
  have a := height_param_below (d := d) hy le hH (by omega)
  have D : ImportedBelow 0 y 20 (cubicDegreeBound k d * (1 + k * H)) :=
    (((c 2).mul (d0.pow 3)).mul ((c 1).add ((below_of_le_base le).mul (below_of_le_base hH)))).mono (by decide)
  have s := below_sup_range_succ fun n (hn : n ≤ k) => (step_sum_below (d := d) hy hS hR hK (hn.trans le) (by omega) a D).add
    (exponent_bound_below (d := d) hy (hn.trans le) (by omega) a).up
  exact ((torsion_bound_below (d := d) hy (by omega)).up.up.up.up.up.mul (s.add (tower_bound_of_le_two_pow_twenty hy 1))).mono (by decide)

omit hy hS hR hK in
theorem threshold_of_le_finite_of (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) :
    zeroIndexBound A C k H ≤ totalZeroBound A C k H :=
  Finset.sup_mono_fun fun _ _ => Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Finset.sup_mono_fun fun _ _ => Nat.le_add_right _ _))

omit hS hR hK in
theorem dim_bound_below (hd : d ≤ y) : ImportedBelow 1 y 20 (heightGapDenominator d) := by
  have c := @tower_bound_of_le_two_pow_twenty 0 y hy
  have c1 := @tower_bound_of_le_two_pow_twenty 1 y hy
  have d0 : ImportedBelow 0 y 0 d := below_of_le_base hd
  exact (((c1 2).mul d0.up).mul ((d0.up.mul ((((c 2).mul (pow_below_of_le_base (by omega) (by omega) hd :
    ImportedBelow 0 y 0 (6 ^ d))).add (c 1)).up.compare_rescaled_matrices (d0.add (c 1)))).add (c1 1))).mono (by decide)

end

theorem iterate_two_pow_eq_tower2 (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = expTower h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, expTower]

theorem finite_of_le_explicit_positivity {S R : ℕ → ℕ → ℕ → ℕ}
    (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → ImportedBelow 0 y 0 t → ImportedBelow 4 y 380 (S n d t))
    (hR : ∀ y n d, 20 ≤ y → n ≤ y → d ≤ y → ImportedBelow 4 y 420 (R n 0 d)) (k H : ℕ) :
    totalZeroBound (exponentialSumThreshold S R heightGapDenominator) cubicDegreeBound k H ≤ sevenfoldSignBound k H := by
  have hy : 20 ≤ k.factorial + H + 20 := by omega
  have key := finite_of_below (k := k) (H := H) hy hS (fun n d => hR _ n d hy) (fun _ => dim_bound_below hy)
    (by omega) (by omega)
  rw [sevenfoldSignBound, iterate_two_pow_eq_tower2, expTower, expTower, show k.factorial + H + 490 = k.factorial + H + 20 + 470 by omega]
  exact key

end ExplicitConstantsForm2

theorem sevenfold_bound_for_both_sign_tests : EventualNonnegativityCutoff sevenfoldSignBound ∧ FiniteNonnegativityTest sevenfoldSignBound := by
  obtain ⟨threshold, finite⟩ := positivity_bounds_of_inputs _ _ (step_bound_of_place_bound default_kappa39_valid
    default_rec_bound_valid height_gap_of_not_root_of_unity unit_sum_local_height_bound expPolySum_large_index_nonvanishing
    exponential_term_height_estimates exponent_height_threshold_ineq) cube_bound_valid
  have le := ExplicitConstantsForm2.finite_of_le_explicit_positivity
    (S := importedKappa39 defaultKappa30 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant)
    (R := exponentialZeroBoundConstant (kappa40_2 (importedKappa39 defaultKappa30 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant)
      integralPointScalingConstant)) heightGapDenominator) (fun _ _ _ _ => ExplicitConstantsForm2.default_kappa39_below)
    fun _ _ _ hy hn hd => ExplicitConstantsForm2.default_rec_bound_below hy hn (Nat.zero_le _) hd
  exact ⟨fun k H a u simple eventually m hm => threshold k H a u simple eventually m
      (((ExplicitConstantsForm2.threshold_of_le_finite_of _ _ k H).trans (le k H)).trans hm),
    fun k H a u simple initial => finite k H a u simple fun m hm => initial m (hm.trans (le k H))⟩

end ArithmeticCore.Roth2.Subspace2
