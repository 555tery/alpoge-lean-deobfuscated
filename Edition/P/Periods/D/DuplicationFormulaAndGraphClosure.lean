/- Reading edition
Expresses translated thetas through half-argument cube products to obtain polynomial
duplication formulas. Shows sixteen-fold lattice periodicity of torsion-characteristic
thetas and builds packed graph closures from compatible symplectic decompositions.
-/

import P.Periods.T.TangentHeightAndTorsionFieldBounds
import P.Periods.A.AbelianVarietyRealizationOfCertificates

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : GaloisThetaSystem2 g q C ⊥} {ψ : Fin m →
    RealCoordinatePair (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def halfCubeProduct (F G : RealCoordinatePair (Fin g) → ℂ) (x : RealCoordinatePair (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem translate_halfCubeProduct2 (F G : RealCoordinatePair (Fin g) → ℂ) (w : RealCoordinatePair (Fin g)) :
    twisted_translate 1 ((2 : ℝ) • w) (halfCubeProduct F G) = halfCubeProduct (twisted_translate 1 w F)
      (twisted_translate 1 w G) := by
  funext x
  have e : expPiI ((1 : ℝ) * symplecticPairing3 ((2 : ℝ) • w) x) = expPiI ((1 : ℝ) * symplecticPairing3 w
    ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [expPiI, expPiI, ← Complex.exp_nat_mul, symplectic_smul_left, symplectic_smul_right]
    congr 1
    push_cast
    ring
  simp only [twisted_translate, halfCubeProduct, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem halfCubeProduct_smul (a b : ℂ) (F G : RealCoordinatePair (Fin g) → ℂ) :
    halfCubeProduct (a • F) (b • G) = (a * b ^ 3) • halfCubeProduct F G := by
  funext x
  simp only [halfCubeProduct, Pi.smul_apply, smul_eq_mul]
  ring

private theorem isThetaForm_comp_half_smul {F : RealCoordinatePair (Fin g) → ℂ} (hF : IsThetaForm Ω 1 F) :
    IsThetaForm Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, complexify_vector_smul, period_map_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem isThetaForm_mul {k k' : ℝ} {F G : RealCoordinatePair (Fin g) → ℂ} (hF : IsThetaForm Ω k F)
    (hG : IsThetaForm Ω k' G) :
    IsThetaForm Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, exp_pi_i_add]
  ring

private theorem halfCubeProduct_isThetaForm_and_ne_zero (h : IsPeriodMatrix Ω) (p u : RealCoordinatePair (Fin g)) :
    IsThetaForm Ω 1 (halfCubeProduct (twisted_translate 1 p (theta7 Ω))
    (twisted_translate 1 u (theta7 Ω))) ∧
    halfCubeProduct (twisted_translate 1 p (theta7 Ω)) (twisted_translate 1 u (theta7 Ω)) ≠ 0 := by
  have hTranslate6 (t) := isThetaForm_comp_half_smul (h.theta_is_theta_form.twisted_translate h t)
  have ne (t) : (fun x => twisted_translate 1 t (theta7 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 :=
    fun z => h.theta_ne_zero (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, twisted_translate, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (exp_pi_i_ne_zero _))
  have h₂ := isThetaForm_mul (hTranslate6 u) (hTranslate6 u)
  have h₃ := isThetaForm_mul h₂ (hTranslate6 u)
  have e : halfCubeProduct (twisted_translate 1 p (theta7 Ω)) (twisted_translate 1 u (theta7 Ω)) = _ *
    (_ * _ * _) := funext fun x =>
    congrArg (twisted_translate 1 p (theta7 Ω) ((2 : ℝ)⁻¹ • x) * ·)
      (pow_three' (twisted_translate 1 u (theta7 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by
    simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num]
      using isThetaForm_mul (hTranslate6 p) h₃,
    (hTranslate6 p).mul_ne_zero3 h h₃ (ne p) (h₂.mul_ne_zero3 h (hTranslate6 u) ((hTranslate6 u).mul_ne_zero3 h (hTranslate6 u) (ne u)
      (ne u)) (ne u))⟩

private theorem translate_lattice_theta_eq_smul2 (h : IsPeriodMatrix Ω) (l)
    (p : RealCoordinatePair (Fin g)) :
    twisted_translate 1 (integerToRealPair l) (twisted_translate 1 p (theta7 Ω)) =
    (expPiI (2 * symplecticPairing3 p (integerToRealPair l)) * expPiI (l.1 ⬝ᵥ l.2 : ℤ)) • twisted_translate 1 p
      (theta7 Ω) := by
  have e := twisted_translate_comp 1 p (integerToRealPair l) (theta7 Ω)
  rw [h.theta_lattice_translation, twisted_translate_smul,
    ← exp_pi_i_int] at e
  rw [mul_smul, e, twisted_translate_comp, add_comm p, smul_smul, ← exp_pi_i_add,
    symplectic_skew (integerToRealPair l)]
  congr 2
  push_cast
  ring

private theorem theta_mem_span_halfCubeProducts2 (h : IsPeriodMatrix Ω) (t : RealCoordinatePair (Fin g)) :
    twisted_translate 1 t (theta7 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    halfCubeProduct (twisted_translate 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • integerToRealPair l) (theta7 Ω))
      (twisted_translate 1 ((4 : ℝ)⁻¹ • integerToRealPair l) (theta7 Ω))) := by
  obtain ⟨hTranslate6, ne⟩ := halfCubeProduct_isThetaForm_and_ne_zero h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using torsion_fourier_sum_eq_smul_theta (m := 2) h even_two hTranslate6 fun l => by
    rw [Nat.cast_ofNat, translate_halfCubeProduct2, translate_lattice_theta_eq_smul2 h,
      translate_lattice_theta_eq_smul2 h, halfCubeProduct_smul, pow_three',
      symplectic_smul_left,
      symplectic_smul_left]
    simp only [← exp_pi_i_add]
    rw [exp_pi_i_eq_of_add_two_int (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), exp_pi_i_zero, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_torsion_fourier_sum (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (twisted_translate 1 (t - boundedToRealPair b)) (hc b)
  rw [twisted_translate_smul, twisted_translate_comp, sub_add_cancel, smul_smul,
    ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (exp_pi_i_ne_zero _)), torsionFourierSum, twisted_translate_sum] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - boundedToRealPair b + integerToRealPair (integerRepresentatives d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t +
    (4 : ℝ)⁻¹ • integerToRealPair ((2 : ℤ) • integerRepresentatives d + (-1 : ℤ) • integerRepresentatives b)) := by
    rw [lattice_cast_add, lattice_cast_zsmul, lattice_cast_zsmul,
      torsion_point_eq_inv_smul_lattice]
    push_cast
    module
  rw [signedLatticeTranslate, twisted_translate_smul, twisted_translate_smul,
    twisted_translate_comp, w, translate_halfCubeProduct2, twisted_translate_comp,
    twisted_translate_comp, halfCubeProduct_smul]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • integerRepresentatives d + (-1 : ℤ) • integerRepresentatives b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem aeval_apply_eq_eval5 (Q : MvPolynomial (Fin m) ℂ) (x : RealCoordinatePair (Fin g)) :
    aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem GaloisThetaSystem2.IsAdapted6.scaledTranslate_mem_polyImage (s : X.IsAdapted6 ψ) (j : ℕ)
    {t : RealCoordinatePair (Fin g)}
    (ht : IsInDualLattice X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) :
      (fun x => twisted_translate 1 t (theta7 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.exists_linear_combination_of_translate ht
    have : (fun x => twisted_translate 1 t (theta7 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i,
      isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x =>
      (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_
        (theta_mem_span_halfCubeProducts2 X.isPeriodMatrix t)
    rintro _ ⟨l, rfl⟩
    have dual : IsInDualLattice X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • integerToRealPair l) :=
      fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [symplectic_smul_left, symplectic_smul_left, symplectic_smul_left,
        symplectic_lattice_pair]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • integerToRealPair l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [halfCubeProduct, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem GaloisThetaSystem2.IsAdapted6.exists_homogeneous_polynomial_of_periodic (s : X.IsAdapted6 ψ) (j : ℕ) {F : RealCoordinatePair (Fin g) →
    ℂ} (hTranslate6 : IsThetaForm X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → twisted_translate 1 ((16 * 2 ^ j) • l) F = F) :
      ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : RealCoordinatePair (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, hPeriod12, -, hY⟩ := X.exists_scaled_cover (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := lattice_theta_spanning _ _ _ _ Y F ⟨hPeriod12 ▸ hTranslate6, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ :=
    (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold GaloisThetaSystem2.translatedTheta
      split_ifs with d
      · rw [hPeriod12]
        refine s.scaledTranslate_mem_polyImage j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, symplectic_smul_left, symplectic_smul_right]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← aeval_apply_eq_eval5]; exact (congrFun e x).symm⟩

theorem GaloisThetaSystem2.IsAdapted6.exists_doubling_polynomials (s : X.IsAdapted6 ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.exists_homogeneous_polynomial_of_periodic 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end Reduction24

end

section

open ArithBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : GaloisThetaCover g q m C Γ} {Y' : GaloisThetaCover g q m' C' Γ}

private theorem torsionTheta_sixteen_periodic {Ω : Matrix (Fin g) (Fin g) ℂ} (hPeriod12 : IsPeriodMatrix Ω)
    (β : BoundedCoordinatePair (Fin g) 2) (l) :
    twisted_translate 1 (16 • integerToRealPair l) (twisted_translate 1 (boundedToRealPair β)
      (theta7 Ω)) = twisted_translate 1 (boundedToRealPair β) (theta7 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := smul_torsion_point_is_lattice β
  have e : 16 • integerToRealPair l = integerToRealPair ((16 : ℤ) • l) := by
    rw [lattice_cast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [twisted_translate, e, translated_theta_add_lattice hPeriod12, ← exp_pi_i_int,
    ← exp_pi_i_add, ← exp_pi_i_add, ← mul_assoc, ← exp_pi_i_add, ← symplectic_smul_left,
    show (2 : ℝ) • boundedToRealPair β = integerToRealPair w from hw,
      symplectic_lattice_pair]
  refine (congrArg (· * _)
    ((exp_pi_i_eq_of_add_two_int (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans
    exp_pi_i_zero)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem GaloisThetaCover.IsCompatibleMap.exists_packed_graph_closure {U W : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)}
    (h : Y.IsCompatibleMap Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (hPeriod12 : IsPeriodMatrix Ω) (linear : ∀ a,
      periodMap Ω (W a) = T *ᵥ periodMap Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = integerToRealPair l) {j : ℕ}
    (form : ∀ a b, symplecticPairing3 (U a) (U b) + symplecticPairing3 (W a) (W b) = 4 ^ j * symplecticPairing3
      a b) :
    ∃ G, Y.IsHomogeneousRelationMap Y' (4 ^ j) (Y.correspondenceGraph2 Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (thetaCoordinates_ne_zero hPeriod12 even_two two_ne_zero 0)
  rw [theta_coord_eq_translate hPeriod12] at hβ
  replace hβ : twisted_translate 1 (boundedToRealPair β) (theta7 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have weight_sum2 (a b) :
    symplecticPairing3 (r • U a) (r • U b) + symplecticPairing3 (r • W a)
    (r • W b) = symplecticPairing3 a b := by
    simp only [symplectic_smul_left, symplectic_smul_right, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : RealCoordinatePair (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * twisted_translate 1 (boundedToRealPair β) (theta7 Ω)
        (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.isCover.exists_homogeneous_polynomial_of_periodic j (F := fun x =>
      Y'.ψ i (r • U x) * twisted_translate 1 (boundedToRealPair β) (theta7 Ω)
        (r • W x)) ?_ fun l hl => ?_
    · have hTranslate6 := IsThetaForm.abelianProd (k := 1) Y.cover.isPeriodMatrix (W := ![Y'.cover.Ω,
        Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, twisted_translate 1 (boundedToRealPair β) (theta7 Ω)])
          (Fin.forall_fin_two.2 ⟨Y'.cover.isPeriodMatrix, hPeriod12⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.isCover.isTheta i).1,
          hPeriod12.theta_is_theta_form.twisted_translate hPeriod12 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [period_map_smul, linear', smul_mulVec],
          fun a => by simp [period_map_smul, linear, smul_mulVec]⟩)
        fun a b => by simpa using weight_sum2 a b
      simpa using hTranslate6
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.isCover.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (torsionTheta_sixteen_periodic hPeriod12 β l') (r • W x)
      rw [← p, ← p', twisted_translate, CoordinateBoundParameters.twisted_translate.eq_1 1 (16 • U l),
        CoordinateBoundParameters.twisted_translate.eq_1 1 (16 • integerToRealPair l'), ← weight_sum2, map_add, map_add,
        smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, exp_pi_i_add]
      ring
  choose Q hQ value using key
  have value' (a i) :
    eval (Y.coord11 a) (Q i) = twisted_translate 1 (boundedToRealPair β) (theta7 Ω)
    (W (16 • a)) * Y'.coord11 (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U,
      mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.coord_ne_zero6 (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := map_eq_iff_proportional.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := map_eq_iff_proportional.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (twisted_translate 1 (boundedToRealPair β) (theta7 Ω) (W (16 • b)) * c'),
      fun i => ?_⟩
    rw [show Y.coord11 a = fun i => c * Y.coord11 b i from funext hc,
      eval_smul_of_isHomogeneous13 (hQ i),
      value', hc']
    ring

end Reduction24

end
