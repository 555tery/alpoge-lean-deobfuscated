/- Reading edition
Builds an ℓ²-product of rescaled zero-height local cones over prime factors with
logarithmic weights, defines the action, base point, projection and pairing, and verifies
the cone-data axioms.
-/

module

public import P.Auxiliary.U.UltralimitOfTargetData
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ProductConeConstruction
open FinitePlace2 (supportFunction)

def logRatio (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem logWeight_nonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ logRatio m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem factorization_pos {m : ℕ} (ℓ : supportFunction m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)

theorem logWeight_pos {m : ℕ} (ℓ : supportFunction m) : 0 < logRatio m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))

theorem sum_logWeight_mul_factorization {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : supportFunction m, logRatio m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (supportFunction m) fun ℓ => logRatio m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

def scale_transfer_props {m : ℕ} (ℓ : supportFunction m) : {c : ℝ // 0 < c} :=
  ⟨√(logRatio m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (logWeight_pos ℓ) (factorization_pos ℓ))⟩

variable (A : ArithmeticModel)
abbrev ZeroLevelBasis (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).volume3 n = 0}
instance (ℓ : Nat.Primes) : CompleteCATZeroSpace (ZeroLevelBasis A ℓ) := (A.pl ℓ).zeroHeight_closed_convex.filtration_box_structure
def WeightedProductSpace (m : ℕ) : Type := PiLp 2 fun ℓ : supportFunction m => RescaledSpace (scale_transfer_props ℓ)
    (ZeroLevelBasis A ℓ.1)
instance (m : ℕ) : MetricSpace (WeightedProductSpace A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : supportFunction m => RescaledSpace (scale_transfer_props ℓ) (ZeroLevelBasis A ℓ.1)))
instance (m : ℕ) : CompleteCATZeroSpace (WeightedProductSpace A m) :=
  inferInstanceAs (CompleteCATZeroSpace (PiLp 2 fun ℓ : supportFunction m => RescaledSpace (scale_transfer_props ℓ)
      (ZeroLevelBasis A ℓ.1)))

namespace WeightedProductSpace
variable {A} {m : ℕ}
def coord2 (p : WeightedProductSpace A m) (ℓ : supportFunction m) : A.X ℓ.1 := (show ZeroLevelBasis A ℓ.1 from WithLp.ofLp p ℓ).1
theorem height_coord (p : WeightedProductSpace A m) (ℓ : supportFunction m) : (A.pl ℓ.1).volume3 (p.coord2 ℓ) = 0 :=
  (show ZeroLevelBasis A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem mem_zeroHeight {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).volume3 n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).volume3 n = 0} := ⟨A.shiftEq ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : supportFunction m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).volume3 (n ℓ) = 0) : WeightedProductSpace A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, mem_zeroHeight (h ℓ)⟩ : ZeroLevelBasis A ℓ.1)
@[simp] theorem coord_mk (n : ∀ ℓ : supportFunction m, A.X ℓ.1) (h) (ℓ : supportFunction m) : (mk n h).coord2 ℓ = n ℓ := rfl
theorem ext {p q : WeightedProductSpace A m} (h : ∀ ℓ, p.coord2 ℓ = q.coord2 ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)

theorem dist_sq_eq_integral_shiftOverlap (p q : WeightedProductSpace A m) :
    dist p q ^ 2 = ∑ ℓ : supportFunction m, logRatio m ℓ.1 / m.factorization ℓ.1 * dist (p.coord2 ℓ) (q.coord2 ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le, ← mul_pow]
  rfl

theorem coord_geodesic (p q : WeightedProductSpace A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : supportFunction m) :
    (CompleteCATZeroSpace.interp p q t).coord2 ℓ = CompleteCATZeroSpace.interp (p.coord2 ℓ) (q.coord2 ℓ) t :=
  (congrArg Subtype.val ((CompleteCATZeroSpace.geodesic_piLp_apply p q ht ℓ).trans
    (CompleteCATZeroSpace.geodesic_rescaled (scale_transfer_props ℓ) (X := ZeroLevelBasis A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).zeroHeight_closed_convex.coe_geodesic _ _ ht)

theorem weighted_dist_sum_le (hm : 2 ≤ m) (p q : WeightedProductSpace A m) :
    ∑ ℓ : supportFunction m, logRatio m ℓ.1 * dist (p.coord2 ℓ) (q.coord2 ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq_integral_shiftOverlap, ← one_mul (∑ ℓ : supportFunction m, logRatio m ℓ.1 / m.factorization ℓ.1 * _),
      ← sum_logWeight_mul_factorization hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(factorization_pos ℓ).ne']

def modularAction (g : finiteRenamingGroup) (p : WeightedProductSpace A m) : WeightedProductSpace A m :=
  mk (fun ℓ => g • p.coord2 ℓ) fun ℓ => (A.height_smul_origin_fixed ℓ.1 g _).1.trans (p.height_coord ℓ)
theorem actOn_one (p : WeightedProductSpace A m) : modularAction 1 p = p := ext fun ℓ => one_smul _ (p.coord2 ℓ)
theorem actOn_mul (g h : finiteRenamingGroup) (p : WeightedProductSpace A m) : modularAction (g * h) p =
    modularAction g (modularAction h p) := ext fun ℓ => mul_smul g h (p.coord2 ℓ)
instance : MulAction finiteRenamingGroup (WeightedProductSpace A m) where
  smul := modularAction
  one_smul := actOn_one
  mul_smul := actOn_mul
@[simp] theorem coord_smul (g : finiteRenamingGroup) (p : WeightedProductSpace A m) (ℓ : supportFunction m) :
    (g • p).coord2 ℓ = g • p.coord2 ℓ := rfl
theorem isometry_smul3 (g : finiteRenamingGroup) : Isometry fun p : WeightedProductSpace A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_integral_shiftOverlap, dist_sq_eq_integral_shiftOverlap]
  simp only [coord_smul, dist_smul]
instance : IsIsometricSMul finiteRenamingGroup (WeightedProductSpace A m) := ⟨isometry_smul3⟩
def base_proof : WeightedProductSpace A m := mk (fun _ => ImportedChain.o) fun ℓ => (A.pl ℓ.1).height_origin
theorem smul_base (g : finiteRenamingGroup) : g • (base_proof : WeightedProductSpace A m) = base_proof :=
    ext fun ℓ => (A.height_smul_origin_fixed ℓ.1 g ImportedChain.o).2
def nu2 (y : A.M.F) : WeightedProductSpace A m :=
  mk (fun ℓ => (A.pl ℓ.1).nu2 ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).center_properties _ 0).2.1
def b (y : A.M.F) (p : WeightedProductSpace A m) : ℝ := ∑ ℓ : supportFunction m, logRatio m ℓ.1 * (A.pl ℓ.1).b y (p.coord2 ℓ)

variable (hm : 2 ≤ m)

private theorem localPairing_smul (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).busemann_smul_shift t 0, Filtration2.translate_zero]

include hm in
private theorem sum_weighted_sq (a : ℝ) :
    ∑ ℓ : supportFunction m, logRatio m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_logWeight_mul_factorization hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(factorization_pos ℓ).ne']

include hm in
private theorem dist_nu_le (y y' : A.M.F) : dist (nu2 y : WeightedProductSpace A m) (nu2 y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq_integral_shiftOverlap, ← sum_weighted_sq hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le
  exact (((A.pl ℓ.1).center_properties _ _).1.trans (Filtration2.dist_truncation_le (A.pl ℓ.1).mass_eq_one _ _)).trans_eq
      (MetricCone.dist_smul_smul _ y y')

include hm in
private theorem dist_proj_base (y : A.M.F) : dist (nu2 y : WeightedProductSpace A m) base_proof = MetricCone.norm2 y.center2 := by
  rw [← sq_eq_sq₀ dist_nonneg (MetricCone.normOf_nonneg _), dist_sq_eq_integral_shiftOverlap, ← sum_weighted_sq hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [nu2, base_proof, coord_mk, IndexSet.dist_center_origin, Filtration2.truncation_smul,
      MetricCone.normOf_smul, NNReal.coe_natCast]

include hm in
private theorem abs_pairing_sub_le_of_volume_zero (y y' : A.M.F) (p q : WeightedProductSpace A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_dist_sum_le hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (logWeight_nonneg _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).center_properties y y').2.2.2.2 _ _ (p.height_coord ℓ) (q.height_coord ℓ))).trans
    (mul_le_mul_of_nonneg_right (Filtration2.dist_truncation_le (A.pl ℓ.1).mass_eq_one _ _) dist_nonneg)

include hm in
private theorem gramLe (y z : A.M.F) : MetricCone.pairing2 y.center2 z.center2 ≤ b y (nu2 z : WeightedProductSpace A m) := by
  rw [← one_mul (MetricCone.pairing2 _ _), ← sum_logWeight_mul_factorization hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hInnerLe2 := ((A.pl ℓ.1).inner_le_busemann y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [Filtration2.truncation_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at hInnerLe2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hInnerLe2 (logWeight_nonneg _ _)

include hm in
private theorem dist_proj_sq_le2 (y : A.M.F) (p : WeightedProductSpace A m) :
    dist p (nu2 y) ^ 2 ≤ dist p base_proof ^ 2 + MetricCone.norm2 y ^ 2 - 2 * b y p := by
  rw [dist_sq_eq_integral_shiftOverlap, dist_sq_eq_integral_shiftOverlap, ← sum_weighted_sq hm (MetricCone.norm2 y),
      b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hInnerLe2 := ((A.pl ℓ.1).inner_le_busemann ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.height_coord ℓ)
  have center2 := pow_le_pow_left₀ (MetricCone.normOf_nonneg _)
    (Filtration2.norm_truncation_le (A.pl ℓ.1).mass_eq_one ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [localPairing_smul, NNReal.coe_natCast] at hInnerLe2
  rw [MetricCone.normOf_smul, NNReal.coe_natCast] at center2
  refine (mul_le_mul_of_nonneg_left (hInnerLe2.trans (sub_le_sub_right (add_le_add_right center2 _) _))
    (div_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le).trans_eq ?_
  simp only [base_proof, coord_mk]
  field_simp [(factorization_pos ℓ).ne']

private theorem placeData_actOn (g : finiteRenamingGroup) (y : A.M.F) : (nu2 (g • y) : WeightedProductSpace A m) =
    g • nu2 y := ext fun ℓ => by
  refine Eq.trans ?_ (A.placeData_actOn ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 ImportedChain.o).1
  rw [EquivariantModel.actOn_smul]
  rfl

private theorem busemann_regular (y : A.M.F) : CompleteCATZeroSpace.isGeodesicConcave (b y : WeightedProductSpace A m →
    ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coord_geodesic _ _ ht, mul_left_comm _ (logRatio m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).busemann_regular y _ _ t ht) (logWeight_nonneg _ _)

private theorem slopeAtBase (y : A.M.F) : b y (base_proof : WeightedProductSpace A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).busemann_origin y)

private theorem busemann_smul_shift (t : ℝ≥0) (y : A.M.F) (p : WeightedProductSpace A m) : b (t • y) p = t * b y p := by
  simp only [b, localPairing_smul, Finset.mul_sum, mul_left_comm]

private theorem pairing_smul_smul (g : finiteRenamingGroup) (y : A.M.F) (p : WeightedProductSpace A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeData_actOn ℓ.1 g 0 y _).2
end WeightedProductSpace

def scaledGermValuation (m : ℕ) : admissibleDefect A :=
  { P := WeightedProductSpace A m, o := .base_proof, fixesBase := WeightedProductSpace.smul_base, ν :=
      WeightedProductSpace.nu2, b := WeightedProductSpace.b }

theorem productData_valid {m : ℕ} (hm : 2 ≤ m) : (scaledGermValuation A m).BoxEstimates where
  actOn := WeightedProductSpace.placeData_actOn
  dist_le3 := WeightedProductSpace.dist_nu_le hm
  busemann := WeightedProductSpace.dist_proj_base hm
  busemann_regular := WeightedProductSpace.busemann_regular
  slopeAtBase := WeightedProductSpace.slopeAtBase (A := A) (m := m)
  busemann_smul_shift := WeightedProductSpace.busemann_smul_shift
  pairing3 := WeightedProductSpace.pairing_smul_smul
  abs_pairing_sub_le_of_volume_zero := WeightedProductSpace.abs_pairing_sub_le_of_volume_zero hm
  gramLe := WeightedProductSpace.gramLe hm
  dist_sq_le := WeightedProductSpace.dist_proj_sq_le2 hm

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ProductConeConstruction
