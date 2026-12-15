/- Reading edition
Derives torus and Weyl element relations from the action on opposite graded flags and
constructs an SL2 representation with prescribed unipotent and diagonal images.
-/

module

public import P.PrimeCoordinates.S.SignedGradedDividedPowers

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def GradedFlag (M : FiniteRankModel.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toSubmoduleModel.endomorphismAlgebraˣ (GradedFlag M) where
  smul g w i := (w i).mapEnd g.1
  one_smul w := funext fun i => Sub.mapEnd_one (w i)
  mul_smul g g' w := funext fun i => Sub.mapEnd_mul g.1 g'.1 (w i)

theorem GradedFlag.smul_apply3 (g : M.toSubmoduleModel.endomorphismAlgebraˣ) (w : GradedFlag M) (i : ℤ) : (g • w) i =
    (w i).mapEnd g.1 := rfl

theorem GradedFlag.smul_eq_self {g : M.toSubmoduleModel.endomorphismAlgebraˣ} {w : GradedFlag M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => (h i).endo_map_eq_of_unit

namespace IntegerGrading
variable (G : IntegerGrading M)

def w₀ : GradedFlag M := G.upperTail
def oppositeFlag : GradedFlag M := fun i => G.lowerTail (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toSubmoduleModel.endomorphismAlgebraˣ where
  val := G.subst_computed_inputs fun i => (t : K) ^ c i
  inv := G.subst_computed_inputs fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.diagonal_mul2, ← G.diagonal_one2]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.diagonal_mul2, ← G.diagonal_one2]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem tor_val (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.subst_computed_inputs fun i => (t : K) ^ c i := rfl

theorem tor_mul (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_val, tor_val, tor_val, ← G.diagonal_mul2]
  congr 1
  funext i
  simp [mul_zpow]

theorem tor_add_weights (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_val, tor_val, tor_val, ← G.diagonal_mul2]
  congr 1
  funext i
  simp [zpow_add₀]

theorem tor_smul_upper_flag (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ := GradedFlag.smul_eq_self fun _ =>
    G.diagonal_stab_graded_span _ _

theorem tor_smul_opposite_flag (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.oppositeFlag = G.oppositeFlag :=
    GradedFlag.smul_eq_self fun _ => G.diagonal_stab_graded_span _ _

variable {G} {n : M.toSubmoduleModel.endomorphismAlgebraˣ}

theorem swap_flags_mul_proj (h₀ : n • G.w₀ = G.oppositeFlag) (h₁ : n • G.oppositeFlag = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.mul_proj_eq_of_block_support (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.map_graded_span_le_iff (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.map_graded_span_le_iff (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem swap_flags_mul_tor (h₀ : n • G.w₀ = G.oppositeFlag) (h₁ : n • G.oppositeFlag = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.ext_mul_proj fun b => ?_)
  simp only [Units.val_mul, tor_val, mul_assoc, G.diagonal_mul_proj, mul_smul_comm, swap_flags_mul_proj h₀ h₁]
  rw [← mul_assoc, G.diagonal_mul_proj, smul_mul_assoc]
  simp
end IntegerGrading

namespace GradedSL2Data
variable (S : GradedSL2Data M)

def upperUnit (α : K) : M.toSubmoduleModel.endomorphismAlgebraˣ := S.upper_signed_family.scaleParameter α
def lowerUnit (β : K) : M.toSubmoduleModel.endomorphismAlgebraˣ := S.lower_signed_family.scaleParameter β

theorem upper_unit_add (α β : K) : S.upperUnit (α + β) = S.upperUnit α * S.upperUnit β := S.upper_signed_family.scale_parameter_add α β
theorem lower_unit_add (α β : K) : S.lowerUnit (α + β) = S.lowerUnit α * S.lowerUnit β := S.lower_signed_family.scale_parameter_add α β

theorem upper_unit_mul_torus_param (α : K) (t : Kˣ) : S.upperUnit (α * t) = (S.toIntegerGrading.tor id t)⁻¹ *
    S.upperUnit α * S.toIntegerGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.upper_signed_family.diagonal_mul_scaled_eval (fun i l => by simp [zpow_add₀]) α)

theorem lower_unit_mul_inv_torus_param (β : K) (t : Kˣ) : S.lowerUnit (β * (t : K)⁻¹) =
    (S.toIntegerGrading.tor id t)⁻¹ * S.lowerUnit β * S.toIntegerGrading.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.lower_signed_family.diagonal_mul_scaled_eval (fun i l => by simp [zpow_add₀]) β)

theorem lower_unit_is_unitriangular (β : K) : S.toIntegerGrading.IsLowerUnitriangular (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.lower_signed_family.diagonal2, S.idem]
  · rw [S.proj_v_proj_zero_of_lt β a b hlt, S.trace_zero_on_real_span a b hlt.ne]

theorem upper_unit_smul_opposite_flag (α : K) : S.upperUnit α • S.toIntegerGrading.oppositeFlag = S.toIntegerGrading.oppositeFlag :=
  GradedFlag.smul_eq_self fun _ => S.toIntegerGrading.map_lower_tail_le_iff.2 fun a ha b hb =>
      S.proj_u_proj_zero_of_gt α a b (hb.trans_le ha)

theorem lower_unit_smul_upper_flag (β : K) : S.lowerUnit β • S.toIntegerGrading.w₀ = S.toIntegerGrading.w₀ :=
    GradedFlag.smul_eq_self (S.lower_unit_is_unitriangular β).diagonal_equalizer_stable

theorem upper_smul_eq_inv_lower_smul {s : K} (hs : s ≠ 0) : S.upperUnit s • S.toIntegerGrading.w₀ =
    S.lowerUnit s⁻¹ • S.toIntegerGrading.oppositeFlag := by
  have join : S.upperUnit 1 • S.toIntegerGrading.w₀ = S.lowerUnit 1 • S.toIntegerGrading.oppositeFlag := funext S.join
  have hu := S.upper_unit_mul_torus_param 1 (Units.mk0 s hs)
  have hWitness := S.lower_unit_mul_inv_torus_param 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu hWitness
  rw [hu, hWitness, mul_smul, mul_smul, mul_smul, mul_smul, IntegerGrading.tor_smul_upper_flag,
      IntegerGrading.tor_smul_opposite_flag, join]

theorem lower_smul_eq_inv_upper_smul {s : K} (hs : s ≠ 0) : S.lowerUnit s • S.toIntegerGrading.oppositeFlag =
    S.upperUnit s⁻¹ • S.toIntegerGrading.w₀ := by
  rw [S.upper_smul_eq_inv_lower_smul (inv_ne_zero hs), inv_inv]

theorem upper_unit_smul_smul (α β : K) (w : GradedFlag M) : S.upperUnit α • S.upperUnit β • w =
    S.upperUnit (α + β) • w := by rw [upper_unit_add, mul_smul]

theorem lower_unit_smul_smul (α β : K) (w : GradedFlag M) : S.lowerUnit α • S.lowerUnit β • w =
    S.lowerUnit (α + β) • w := by rw [lower_unit_add, mul_smul]

theorem upper_unit_zero_smul (w : GradedFlag M) : S.upperUnit 0 • w = w := by rw [upperUnit,
    S.upper_signed_family.scale_parameter_zero, one_smul]

theorem lower_unit_zero_smul (w : GradedFlag M) : S.lowerUnit 0 • w = w := by rw [lowerUnit,
    S.lower_signed_family.scale_parameter_zero, one_smul]

theorem weyl_smul_eq (t : K) (w : GradedFlag M) : weylElement S.upperUnit S.lowerUnit t • w =
    S.upperUnit t • S.lowerUnit (-t⁻¹) • S.upperUnit t • w := by
  rw [weylElement, mul_smul, mul_smul]

theorem weyl_smul_upper_flag {t : K} (ht : t ≠ 0) : weylElement S.upperUnit S.lowerUnit t • S.toIntegerGrading.w₀ =
    S.toIntegerGrading.oppositeFlag := by
  rw [weyl_smul_eq, S.upper_smul_eq_inv_lower_smul ht, lower_unit_smul_smul, neg_add_cancel, lower_unit_zero_smul,
      upper_unit_smul_opposite_flag]

theorem weyl_smul_opposite_flag {t : K} (ht : t ≠ 0) : weylElement S.upperUnit S.lowerUnit t •
    S.toIntegerGrading.oppositeFlag = S.toIntegerGrading.w₀ := by
  rw [weyl_smul_eq, upper_unit_smul_opposite_flag, S.lower_smul_eq_inv_upper_smul (neg_ne_zero.2 (inv_ne_zero ht)),
      upper_unit_smul_smul, inv_neg, inv_inv,
    add_neg_cancel, upper_unit_zero_smul]

theorem weyl_smul_upper_orbit {t : K} (ht : t ≠ 0) (a : K) :
    weylElement S.upperUnit S.lowerUnit t • S.upperUnit a • S.toIntegerGrading.w₀ = S.lowerUnit (-a / t ^ 2) •
        S.toIntegerGrading.oppositeFlag := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [upper_unit_zero_smul, S.weyl_smul_upper_flag ht, neg_zero, zero_div, lower_unit_zero_smul]
  rw [weyl_smul_eq, upper_unit_smul_smul]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, upper_unit_zero_smul, lower_unit_smul_upper_flag, S.upper_smul_eq_inv_lower_smul ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.upper_smul_eq_inv_lower_smul h₀, lower_unit_smul_smul, e, S.lower_smul_eq_inv_upper_smul
        (by           simp [*]), upper_unit_smul_smul, S.lower_smul_eq_inv_upper_smul (by simp [*])]
    congr 2
    field_simp
    ring

theorem weyl_mul_inv_weyl_one (t : Kˣ) :
    weylElement S.upperUnit S.lowerUnit t * (weylElement S.upperUnit S.lowerUnit 1)⁻¹ = S.toIntegerGrading.tor (fun i =>
        -2 * i - 1) t := by
  have conj : weylElement S.upperUnit S.lowerUnit t = (S.toIntegerGrading.tor id t)⁻¹ *
      weylElement S.upperUnit S.lowerUnit 1 * S.toIntegerGrading.tor id t := by
    have hu := S.upper_unit_mul_torus_param 1 t
    have hWitness := S.lower_unit_mul_inv_torus_param (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at hWitness
    rw [weylElement, weylElement, hu, hWitness, inv_one]
    group
  rw [conj, mul_assoc _ (weylElement _ _ _), IntegerGrading.swap_flags_mul_tor (S.weyl_smul_upper_flag one_ne_zero)
      (S.weyl_smul_opposite_flag one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← IntegerGrading.tor_add_weights]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem conj_upper_unit_is_unitriangular {n : M.toSubmoduleModel.endomorphismAlgebraˣ} (h₀ : n • S.toIntegerGrading.w₀ =
    S.toIntegerGrading.oppositeFlag) (h₁ : n • S.toIntegerGrading.oppositeFlag = S.toIntegerGrading.w₀)
    (a : K) : S.toIntegerGrading.IsLowerUnitriangular (n * S.upperUnit a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [IntegerGrading.swap_flags_mul_proj h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have hPiMulEq : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.upper_signed_family.diagonal2, S.idem]
    · rw [S.proj_u_proj_zero_of_gt a _ _ (by omega), S.trace_zero_on_real_span _ _ (by omega)]
  calc S.π i * (n * S.upperUnit a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [hPiMulEq, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem weyl_mul_upper_unit {t : K} (ht : t ≠ 0) (a : K) :
    weylElement S.upperUnit S.lowerUnit t * S.upperUnit a = S.lowerUnit (-a / t ^ 2) * weylElement S.upperUnit S.lowerUnit t := by
  set n := weylElement S.upperUnit S.lowerUnit t
  have h₀ : n • S.toIntegerGrading.w₀ = S.toIntegerGrading.oppositeFlag := S.weyl_smul_upper_flag ht
  have fix : ((S.lowerUnit (-a / t ^ 2))⁻¹ * (n * S.upperUnit a * n⁻¹)) • S.toIntegerGrading.oppositeFlag =
      S.toIntegerGrading.oppositeFlag := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.weyl_smul_upper_orbit ht, inv_smul_smul]
  have one : (S.lowerUnit (-a / t ^ 2))⁻¹ * (n * S.upperUnit a * n⁻¹) = 1 := by
    refine Units.ext (IntegerGrading.IsLowerUnitriangular.eq_one_of_stabilizes_grading
        ((S.lower_unit_is_unitriangular _).mul (S.conj_upper_unit_is_unitriangular h₀
        (S.weyl_smul_opposite_flag ht) a)) fun i => ?_)
    simpa only [Stab, GradedFlag.smul_apply3, IntegerGrading.oppositeFlag, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem weyl_mul_lower_unit {t : K} (ht : t ≠ 0) (b : K) :
    weylElement S.upperUnit S.lowerUnit t * S.lowerUnit b = S.upperUnit (-(t ^ 2 * b)) * weylElement S.upperUnit S.lowerUnit t := by
  have inv : weylElement S.upperUnit S.lowerUnit (-t) = (weylElement S.upperUnit S.lowerUnit t)⁻¹ := by
    simp only [weylElement, upperUnit, lowerUnit, inv_neg, SignedGradedFamily.scale_parameter_neg]
    group
  have h := S.weyl_mul_upper_unit (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem exists_measurable_rep : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ,
    (∀ α, ρ (lowerUnipotent α) = S.upperUnit α) ∧
    (∀ β, ρ (upperUnipotent β) = S.lowerUnit β) ∧ ∀ t : Kˣ, ρ (diagonalTorus t) = S.toIntegerGrading.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, hWitness⟩ := exists_hom_of_unipotent_relations S.upperUnit S.lowerUnit S.upper_unit_add S.lower_unit_add
      (fun _ => S.weyl_mul_upper_unit) (fun _ => S.weyl_mul_lower_unit)
    fun s hs t ht => by
      have h := S.toIntegerGrading.tor_mul (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.weyl_mul_inv_weyl_one, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, hWitness, fun t => ?_⟩
  rw [← S.weyl_mul_inv_weyl_one, ← PrimeCoordinates.weyl_mul_inv_weyl_one]
  simp only [weylElement, map_mul, map_inv, hu, hWitness]
end GradedSL2Data
end AuxiliaryTheory.PrimeCoordinates
