/- Reading edition
Constructs the unique leading coefficient scaling automorphism sending X to a prescribed
uniformizer by recursively correcting coefficients to establish bijectivity.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

variable {R : Type} [CommRing R]

private def ScalesLeadingCoefficients (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) : Prop :=
  ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
    (∀ m < n, (f y).coeff m = 0) ∧ (f y).coeff n = (μ ^ n : Rˣ) * y.coeff n

private theorem eq_single_mul_of_power_series_of_coeff_zero2 {n : ℤ} {y : R⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    y = single n 1 * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => y.coeff (n + k)) := by
  ext m
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · exact hy m (by omega)
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (by omega)]
    congr 1
    omega

private def preimageApprox (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) (k : ℤ) : ℕ → R⸨X⸩
  | 0 => 0
  | i + 1 => preimageApprox μ f z k i + single (k + i)
      ((((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (preimageApprox μ f z k i)).coeff (k + i))

private theorem preimage_approx_zero_below_start (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    (hm : m < k) (i : ℕ) : (preimageApprox μ f z k i).coeff m = 0 := by
  induction i with
  | zero => simp [preimageApprox]
  | succ i ih =>
    rw [preimageApprox, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem preimage_approx_coeff_stable (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    {i j : ℕ} (hij : i ≤ j) (hm : m < k + i) :
    (preimageApprox μ f z k j).coeff m = (preimageApprox μ f z k i).coeff m := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [preimageApprox, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem preimage_approx_error_vanishes {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : ScalesLeadingCoefficients μ f)
    {z : R⸨X⸩} {k : ℤ} (hz : ∀ m < k, z.coeff m = 0) (i : ℕ) :
    ∀ m < k + i, (z - f (preimageApprox μ f z k i)).coeff m = 0 := by
  induction i with
  | zero =>
    intro m hm
    simpa [preimageApprox] using hz m (by simpa using hm)
  | succ i ih =>
    intro m hm
    set c : R := (((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (preimageApprox μ f z k i)).coeff (k + i)
    have hs := hf (k + i) (single (k + i) c) fun m hm => by
      exact HahnSeries.coeff_single_of_ne (by omega)
    have hsplit : z - f (preimageApprox μ f z k (i + 1)) =
        (z - f (preimageApprox μ f z k i)) - f (single (k + i) c) := by
      rw [preimageApprox, map_add]
      abel
    rw [hsplit, HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le (show m ≤ k + i by push_cast at hm; omega) with h | h
    · rw [ih m h, hs.1 m h, sub_zero]
    · subst h
      rw [hs.2, HahnSeries.coeff_single_same, ← mul_assoc, Units.mul_inv, one_mul, sub_self]

private theorem bijective_of_scales_leading_coeffs {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : ScalesLeadingCoefficients μ f) :
    Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).2 fun y hy => ?_, fun z => ?_⟩
  · by_contra hNonzero
    have h := (hf y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hy, HahnSeries.coeff_zero] at h
    exact hNonzero (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  · set k := z.order
    have hz : ∀ m < k, z.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    set y : R⸨X⸩ := single k 1 * HahnSeries.ofPowerSeries ℤ R
      (PowerSeries.mk fun i => (preimageApprox μ f z k (i + 1)).coeff (k + i))
    have hy : ∀ (i : ℕ), ∀ m < k + i, (y - preimageApprox μ f z k i).coeff m = 0 := by
      intro i m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
      split_ifs with h
      · rw [preimage_approx_zero_below_start μ f z (by omega), sub_zero]
      · rw [PowerSeries.coeff_mk]
        have ht' : ((m - k).natAbs : ℤ) = m - k := Int.natAbs_of_nonneg (by omega)
        have ht : k + ((m - k).natAbs : ℤ) = m := by omega
        rw [ht]
        rcases le_total ((m - k).natAbs + 1) i with h' | h'
        · rw [preimage_approx_coeff_stable μ f z h' (by rw [Nat.cast_add, ht']; omega), sub_self]
        · rw [preimage_approx_coeff_stable μ f z h' hm, sub_self]
    refine ⟨y, ?_⟩
    ext m
    have hmi : m < k + (((m - k).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
    have e1 := preimage_approx_error_vanishes f hf hz _ m hmi
    have e2 := (hf _ _ (hy _)).1 m hmi
    rw [map_sub, HahnSeries.coeff_sub] at e2
    rw [HahnSeries.coeff_sub] at e1
    linear_combination e2 - e1

private theorem map_single_eq_of_map_X_eq {Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩}
    (h : Φ (single 1 1) = Ψ (single 1 1)) (n : ℤ) (c : R) : Φ (single n c) = Ψ (single n c) := by
  have e : single (-1 : ℤ) (1 : R) * single 1 1 = 1 := by simp [HahnSeries.single_mul_single]
  have a : Φ (single (-1) 1) * Φ (single 1 1) = 1 := by rw [← map_mul, e, map_one Φ]
  have b : Ψ (single (-1) 1) * Ψ (single 1 1) = 1 := by rw [← map_mul, e, map_one Ψ]
  have hinv : Φ (single (-1) 1) = Ψ (single (-1) 1) :=
    calc Φ (single (-1) 1) = Φ (single (-1) 1) * (Ψ (single (-1) 1) * Ψ (single 1 1)) := by
          rw [b, mul_one]
      _ = (Φ (single (-1) 1) * Φ (single 1 1)) * Ψ (single (-1) 1) := by
          rw [h, mul_comm (Ψ (single (-1) 1)), mul_assoc]
      _ = Ψ (single (-1) 1) := by rw [a, one_mul]
  have hBase4 : ∀ n : ℤ, Φ (single n 1) = Ψ (single n 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hk : single ((k : ℤ) + 1) (1 : R) = single (k : ℤ) 1 * single 1 1 := by
        simp [HahnSeries.single_mul_single]
      rw [hk, map_mul, map_mul, ih, h]
    | pred k ih =>
      have hk : single (-(k : ℤ) - 1) (1 : R) = single (-(k : ℤ)) 1 * single (-1) 1 := by
        rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]
      rw [hk, map_mul, map_mul, ih, hinv]
  have hc : single n c = algebraMap R R⸨X⸩ c * single n 1 := by
    rw [algebraMap_eq_single_zero, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hc, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, hBase4]

private theorem alg_hom_eq_of_map_X_eq {μ : Rˣ} (Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hΦ : ScalesLeadingCoefficients μ Φ) (hΨ : ScalesLeadingCoefficients μ Ψ) (h : Φ (single 1 1) = Ψ (single 1 1)) :
    Φ = Ψ := by
  refine AlgHom.ext fun y => ?_
  ext m
  set p : R⸨X⸩ := ∑ j ∈ Finset.Ico y.order (m + 1), single j (y.coeff j) with hpDef
  have hp : Φ p = Ψ p := by
    simp only [hpDef, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_single_eq_of_map_X_eq h j _
  have hr : ∀ i < m + 1, (y - p).coeff i = 0 := by
    intro i hi
    rw [HahnSeries.coeff_sub, hpDef, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases hki : y.order ≤ i
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.2 ⟨hki, hi⟩)
        (fun j _ hj => by simp [Ne.symm hj])]
      simp
    · rw [Finset.sum_eq_zero (fun j hj => by
        have := (Finset.mem_Ico.1 hj).1
        simp [show i ≠ j by omega]), sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hsplit : y = p + (y - p) := by abel
  rw [hsplit, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, hp,
    (hΦ _ _ hr).1 m (by omega), (hΨ _ _ hr).1 m (by omega)]

private def laurentXUnit : (R⸨X⸩)ˣ :=
  ⟨single 1 1, single (-1) 1, by simp [HahnSeries.single_mul_single],
    by simp [HahnSeries.single_mul_single]⟩

private theorem laurent_X_unit_zpow (n : ℤ) : ((laurentXUnit ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) = single n 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [laurentXUnit, HahnSeries.single_mul_single]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    simp [laurentXUnit, HahnSeries.single_mul_single, sub_eq_add_neg]

private theorem coeff_single_mul_of_power_series (n m : ℤ) (w : PowerSeries R) :
    (single n 1 * HahnSeries.ofPowerSeries ℤ R w).coeff m =
      if m < n then 0 else PowerSeries.coeff (m - n).natAbs w := by
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  simp only [sub_neg]

private theorem exists_scaling_hom_of_uniformizer (μ : Rˣ) (u : R⸨X⸩) (h1 : u.coeff 1 = μ)
    (h0 : ∀ n < 1, u.coeff n = 0) :
    ∃ Φ : R⸨X⸩ →ₐ[R] R⸨X⸩, ScalesLeadingCoefficients μ Φ ∧ Φ (single 1 1) = u := by
  set v : PowerSeries R := PowerSeries.mk fun k => u.coeff (1 + k) with hWitness
  have hu : u = single 1 1 * HahnSeries.ofPowerSeries ℤ R v := eq_single_mul_of_power_series_of_coeff_zero2 h0
  have hNz2 : PowerSeries.constantCoeff v = μ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hWitness, PowerSeries.coeff_mk]
    simpa using h1
  have hvu : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.2 (hNz2 ▸ μ.isUnit)
  set a : PowerSeries R := PowerSeries.X * v with haDef4
  have ha0 : PowerSeries.constantCoeff a = 0 := by simp [haDef4]
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  let g : PowerSeries R →+* R⸨X⸩ := (HahnSeries.ofPowerSeries ℤ R).comp
    (PowerSeries.substAlgHom (R := R) (S := R) ha : PowerSeries R →ₐ[R] PowerSeries R).toRingHom
  have hg : ∀ f, g f = HahnSeries.ofPowerSeries ℤ R (PowerSeries.subst a f) := fun f => by
    simp [g, PowerSeries.coe_substAlgHom]
  have hXAction : g PowerSeries.X = u := by
    rw [hg, PowerSeries.subst_X ha, haDef4, map_mul, HahnSeries.ofPowerSeries_X, ← hu]
  have hunit : IsUnit u := by
    rw [hu]
    exact laurentXUnit.isUnit.mul (hvu.map _)
  have hgu : ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries R), IsUnit (g y) := by
    rintro ⟨_, k, rfl⟩
    simpa [map_pow, hXAction] using hunit.pow k
  let liftHom3 : R⸨X⸩ →+* R⸨X⸩ := IsLocalization.lift (M := Submonoid.powers PowerSeries.X) hgu
  have hPhiAux7 : ∀ f, liftHom3 (HahnSeries.ofPowerSeries ℤ R f) = g f := fun f =>
    IsLocalization.lift_eq (M := Submonoid.powers PowerSeries.X) (S := R⸨X⸩) hgu f
  let Φ : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
    { liftHom3 with
      commutes' := fun r => by
        have hC : algebraMap R R⸨X⸩ r = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C r) := by
          rw [algebraMap_eq_single_zero, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
        change liftHom3 (algebraMap R R⸨X⸩ r) = algebraMap R R⸨X⸩ r
        rw [hC, hPhiAux7, hg, PowerSeries.subst_C]
        rfl }
  have hΦ : ∀ f, Φ (HahnSeries.ofPowerSeries ℤ R f) = g f := hPhiAux7
  have hPhiX2 : Φ (single 1 1) = u := by rw [← HahnSeries.ofPowerSeries_X, hΦ, hXAction]
  set V : (PowerSeries R)ˣ := hvu.unit
  have hMapEq39 : Units.map (Φ : R⸨X⸩ →* R⸨X⸩) laurentXUnit =
      laurentXUnit * Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* R⸨X⸩) V := by
    ext
    simp [laurentXUnit, V, hPhiX2, ← hu]
  have hPhiSpec18 : ∀ n : ℤ, Φ (single n 1) =
      single n 1 * HahnSeries.ofPowerSeries ℤ R ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) := by
    intro n
    have := congrArg Units.val (congrArg (· ^ n) hMapEq39)
    simp only [← map_zpow, mul_zpow, Units.val_mul, Units.coe_map, laurent_X_unit_zpow] at this
    simpa using this
  have hV : ∀ n : ℤ, PowerSeries.constantCoeff ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) =
      ((μ ^ n : Rˣ) : R) := by
    intro n
    have hMapEq12 : Units.map ((PowerSeries.constantCoeff (R := R) : PowerSeries R →+* R) : PowerSeries R →* R) V = μ := by
      ext
      simp [V, hNz2]
    have := congrArg Units.val (congrArg (· ^ n) hMapEq12)
    simpa [← map_zpow] using this
  refine ⟨Φ, fun n y hy => ?_, hPhiX2⟩
  set f : PowerSeries R := PowerSeries.mk fun k => y.coeff (n + k)
  have hy' : y = single n 1 * HahnSeries.ofPowerSeries ℤ R f := eq_single_mul_of_power_series_of_coeff_zero2 hy
  have hImageY : Φ y = single n 1 * HahnSeries.ofPowerSeries ℤ R
      (((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.subst a f) := by
    rw [hy', map_mul, hPhiSpec18, hΦ, hg, map_mul, mul_assoc]
  have hc : PowerSeries.constantCoeff (PowerSeries.subst a f) = y.coeff n := by
    have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha0 f
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [show PowerSeries.constantCoeff (PowerSeries.subst a f) =
      MvPowerSeries.constantCoeff (PowerSeries.subst a f) from rfl, this,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hImageY, coeff_single_mul_of_power_series]
    simp [hm]
  · rw [hImageY, coeff_single_mul_of_power_series]
    simp only [lt_self_iff_false, ↓reduceIte, sub_self, Int.natAbs_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hV, hc]

theorem unique_auto_from_uniformizer : UniqueAutoFromUniformizer := by
  intro R _ μ u h1 h0
  obtain ⟨Φ, hΦ, hX⟩ := exists_scaling_hom_of_uniformizer μ u h1 h0
  have hb := bijective_of_scales_leading_coeffs Φ.toRingHom.toAddMonoidHom hΦ
  refine ⟨AlgEquiv.ofBijective Φ hb, ⟨hΦ, hX⟩, ?_⟩
  rintro Ψ ⟨hΨ, hPsiVar⟩
  have := alg_hom_eq_of_map_X_eq (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) Φ hΨ hΦ (by simpa [hX] using hPsiVar)
  refine AlgEquiv.ext fun y => ?_
  simpa using congrArg (fun F : R⸨X⸩ →ₐ[R] R⸨X⸩ => F y) this

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
