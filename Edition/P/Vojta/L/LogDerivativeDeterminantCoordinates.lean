/- Reading edition
Expresses logarithmic derivatives through determinant ratios, proves injectivity of the
chosen coordinates, and transports transcendence bases through algebraic field extensions.
-/

module
public import P.Vojta.S.SharpDiscriminantHeightCompatibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Compatibility.ExpansionOfTensorValuationBound
open NumberField Module Matrix

theorem rat_cast_mul_den_eq_num {F : Type} [Field F] [CharZero F] (q : ℚ) : (q : F) * q.den = q.num := by
  rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_mul, Rat.mul_den_eq_num]

section Points
variable {K F : Type} [Field K] [Field F]

theorem val_coe (z : RationalPoint2 K F) (y : z.A) : z.val y = z.φ y := by
  rw [RationalPoint2.val, dite_eq_left_of_eq_true (eq_true y.2)]

theorem val_sum_mul_of_mem (z : RationalPoint2 K F) {ι : Type} [Fintype ι] (a b : ι → K) (ha : ∀ i, a i ∈ z.A)
    (hb : ∀ i, b i ∈ z.A) : z.val (∑ i, a i * b i) = ∑ i, z.val (a i) * z.val (b i) := by
  have key : ∑ i, a i * b i = ((∑ i, (⟨a i, ha i⟩ : z.A) * ⟨b i, hb i⟩ : z.A) : K) := by
    simp
  rw [key, val_coe, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  exact congrArg₂ (· * ·) (val_coe z ⟨a i, ha i⟩).symm (val_coe z ⟨b i, hb i⟩).symm

theorem val_rat_cast_of_mem2 [CharZero K] [CharZero F] (z : RationalPoint2 K F) (q : ℚ) (h : (q : K) ∈ z.A) : z.val (q : K) = q := by
  have hmul : (⟨q, h⟩ : z.A) * (q.den : z.A) = (q.num : z.A) := by
    apply Subtype.ext
    simpa using rat_cast_mul_den_eq_num (F := K) q
  have hφ := congrArg z.φ hmul
  rw [map_mul, map_natCast, map_intCast] at hφ
  have hq : (q : F) = q.num / q.den := Rat.cast_def q
  rw [RationalPoint2.val, dite_eq_left_of_eq_true (eq_true h), hq, eq_div_iff (Nat.cast_ne_zero.mpr q.pos.ne'), hφ]

end Points

theorem abs_rat_mul_le_one_of_den_dvd {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (q : ℚ) (m : ℕ) (hm : q.den ∣ m) : w ((q : F) * m) ≤ 1 := by
  obtain ⟨k, rfl⟩ := hm
  have key : (q : F) * ((q.den * k : ℕ) : F) = ((q.num * k : ℤ) : F) := by
    have h : (q : F) * q.den = q.num := rat_cast_mul_den_eq_num q
    push_cast
    rw [← mul_assoc, h]
  rw [key]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

section BoundedLinearSystemSolution
variable {K₁ : Type} [Field K₁] [CharZero K₁] {s : ℕ} (D : Fin s → Derivation ℚ K₁ K₁) (τ : Fin s → K₁)

theorem log_deriv_eq_sum_det_ratios (x : K₁) (h : logJacobianDet D τ ≠ 0) (a : Fin s) :
    D a x / x = ∑ b, logJacobianDet D (Function.update τ b x) / logJacobianDet D τ * (D a (τ b) / τ b) := by
  let M : Matrix (Fin s) (Fin s) K₁ := Matrix.of fun a i => D a (τ i) / τ i
  let v : Fin s → K₁ := fun a => D a x / x
  have hcol : ∀ b, logJacobianDet D (Function.update τ b x) = (M.updateCol b v).det := by
    intro b
    unfold logJacobianDet
    congr 1
    ext a' i
    by_cases hi : i = b
    · subst hi
      simp [M, v]
    · simp [M, v, hi]
  have hDetAux4 : logJacobianDet D τ = M.det := rfl
  have key := congrFun (Matrix.mulVec_cramer M v) a
  simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at key
  rw [hDetAux4] at h
  simp_rw [hcol, hDetAux4]
  have hsum : ∑ b, (M.updateCol b v).det / M.det * (D a (τ b) / τ b) =
      (∑ b, M a b * (M.updateCol b v).det) / M.det := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  rw [hsum, key, mul_div_cancel_left₀ _ h]

theorem injective_of_log_deriv_det_ne_zero (h : logJacobianDet D τ ≠ 0) : Function.Injective τ := by
  intro i j hij
  by_contra hNonzero
  unfold logJacobianDet at h
  exact h (Matrix.det_zero_of_column_eq hNonzero fun k => by simp [hij])

theorem ne_zero_of_log_jacobian_det_ne_zero2 (h : logJacobianDet D τ ≠ 0) (i : Fin s) : τ i ≠ 0 := by
  intro h0
  unfold logJacobianDet at h
  exact h (Matrix.det_eq_zero_of_column_eq_zero i fun k => by simp [h0])

end BoundedLinearSystemSolution

theorem transcendence_basis_algebraic_map {K K₁ : Type} [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
    [Algebra.IsAlgebraic K K₁] (κ : IntermediateField ℚ K) {s : ℕ} (T : Fin s → K)
    (hT : IsTranscendenceBasis κ T) :
    IsTranscendenceBasis (κ.map (IsScalarTower.toAlgHom ℚ K K₁)) (algebraMap K K₁ ∘ T) := by
  have h₁ : IsTranscendenceBasis κ (algebraMap K K₁ ∘ T) := hT.algebraMap_comp
  let e := κ.equivMap (IsScalarTower.toAlgHom ℚ K K₁)
  let _ : Algebra κ (κ.map (IsScalarTower.toAlgHom ℚ K K₁)) := e.toRingHom.toAlgebra
  have : IsScalarTower κ (κ.map (IsScalarTower.toAlgHom ℚ K K₁)) K₁ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic κ (κ.map (IsScalarTower.toAlgHom ℚ K K₁)) := ⟨fun y => by
    obtain ⟨c, rfl⟩ := e.surjective y
    exact isAlgebraic_algebraMap c⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff κ (κ.map (IsScalarTower.toAlgHom ℚ K K₁))).mp h₁

end ArithmeticCore.V.AbcCriteria.Compatibility.ExpansionOfTensorValuationBound

namespace ArithmeticCore.V.AbcCriteria.Compatibility
open NumberField Module ExpansionOfTensorValuationBound

theorem tower_estimate_of_det_coordinates : ExpansionOfTensorValuationBound := by
  classical
  intro hAAux6 K K₁ _ _ _ _ _ s 𝒯 u
  have := 𝒯.logDeriv6
  obtain ⟨𝒮, G₀, n, hτ, S₀, hSZero, hMainBound⟩ := hAAux6 K₁ (𝒯.κ.map (IsScalarTower.toAlgHom ℚ K K₁)) s
    (algebraMap K K₁ ∘ 𝒯.T) 𝒯.D (transcendence_basis_algebraic_map 𝒯.κ 𝒯.T 𝒯.basis)
    ⟨fun a y hy => by
      obtain ⟨c, hc, rfl⟩ := (IntermediateField.mem_map _).mp hy
      exact 𝒯.vertical a c hc, fun a b => 𝒯.dual a b⟩ u
  have hrange : ∀ τ ∈ 𝒮, ∀ a, ∃ y : K, algebraMap K K₁ y = τ a := by
    intro τ hTau3 a
    have hle : TensorValuationExtension.adjoinParameters (𝒯.κ.map (IsScalarTower.toAlgHom ℚ K K₁)) (algebraMap K K₁ ∘ 𝒯.T) ≤
        (IsScalarTower.toAlgHom ℚ K K₁).fieldRange := by
      refine sup_le ?_ ?_
      · intro y hy
        obtain ⟨c, -, rfl⟩ := (IntermediateField.mem_map _).mp hy
        exact AlgHom.mem_fieldRange.mpr ⟨c, rfl⟩
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨b, rfl⟩
        exact AlgHom.mem_fieldRange.mpr ⟨𝒯.T b, rfl⟩
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.mp (hle ((hτ τ hTau3).2 a))
    exact ⟨y, hy⟩
  let pre : K₁ → K := Function.invFun (algebraMap K K₁)
  have hpre : ∀ τ ∈ 𝒮, ∀ a, algebraMap K K₁ (pre (τ a)) = τ a := fun τ hTau3 a =>
    Function.invFun_eq (hrange τ hTau3 a)
  let Φ : Finset K := 𝒮.biUnion fun τ => Finset.univ.image fun a => pre (τ a)
  have hΦ : ∀ τ ∈ 𝒮, ∀ a, pre (τ a) ∈ Φ := fun τ hTau3 a =>
    Finset.mem_biUnion.mpr ⟨τ, hTau3, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  let extendModuli : K₁ → ℚ := fun c => if h : ∃ q : ℚ, algebraMap ℚ K₁ q = c then h.choose else 0
  have hq : ∀ c ∈ S₀, ((extendModuli c : ℚ) : K₁) = c := by
    intro c hc
    have h : ∃ q : ℚ, algebraMap ℚ K₁ q = c := IntermediateField.mem_bot.mp (hSZero c hc)
    simp only [extendModuli, h, ↓reduceDIte]
    rw [← eq_ratCast (algebraMap ℚ K₁)]
    exact h.choose_spec
  let den : ℕ := ∏ c ∈ S₀, (extendModuli c).den
  let B : ℕ := 2 + ∑ c ∈ S₀, ⌈|extendModuli c|⌉₊
  let N : ℕ := (B * den) ^ (n + 1)
  have hden : 0 < den := Finset.prod_pos fun c _ => (extendModuli c).pos
  have hB : 2 ≤ B := Nat.le_add_right 2 _
  have hBN : B ^ n ≤ N :=
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hden) _)
  let G : Finset K₁ := G₀ ∪ S₀ ∪ 𝒮.biUnion fun τ => u.biUnion fun x => Finset.univ.biUnion fun a =>
    Finset.univ.biUnion fun b => {𝒯.D a x / x, logJacobianDet 𝒯.D (Function.update τ b x) / logJacobianDet 𝒯.D τ,
      𝒯.D a (τ b) / τ b}
  refine ⟨Φ, G, N, pow_pos (Nat.mul_pos (by omega) hden) _, ?_, ?_⟩
  · intro φ hφ h0
    obtain ⟨τ, hTau3, hφ'⟩ := Finset.mem_biUnion.mp hφ
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hφ'
    apply ne_zero_of_log_jacobian_det_ne_zero2 𝒯.D τ (hτ τ hTau3).1 a
    rw [← hpre τ hTau3 a, h0, map_zero]
  intro F _ _ z hG x hx
  have hG₀ : ∀ g ∈ G₀, g ∈ z.A := fun g hg =>
    hG g (Finset.mem_union_left _ (Finset.mem_union_left _ hg))
  have hS : ∀ c ∈ S₀, c ∈ z.A := fun c hc =>
    hG c (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
  have hPointwise : ∀ τ ∈ 𝒮, ∀ a b, 𝒯.D a x / x ∈ z.A ∧
      logJacobianDet 𝒯.D (Function.update τ b x) / logJacobianDet 𝒯.D τ ∈ z.A ∧ 𝒯.D a (τ b) / τ b ∈ z.A := by
    intro τ hTau3 a b
    have hmem : ∀ y ∈ ({𝒯.D a x / x, logJacobianDet 𝒯.D (Function.update τ b x) / logJacobianDet 𝒯.D τ,
        𝒯.D a (τ b) / τ b} : Finset K₁), y ∈ z.A := fun y hy =>
      hG y (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨τ, hTau3, Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨b, Finset.mem_univ _, hy⟩⟩⟩⟩))
    exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  have hVal2 : ∀ c ∈ S₀, z.val c = ((extendModuli c : ℚ) : F) := by
    intro c hc
    have h := val_rat_cast_of_mem2 z (extendModuli c) (by rw [hq c hc]; exact hS c hc)
    rwa [hq c hc] at h
  have hComposite : ∀ τ ∈ 𝒮, ∃ γ : Φ → F, (∀ a, z.val (𝒯.D a x / x) = ∑ φ : Φ, γ φ *
      z.val (𝒯.D a (algebraMap K K₁ φ) / algebraMap K K₁ φ)) ∧
      ∀ φ : Φ, γ φ = 0 ∨ ∃ b, γ φ = z.val (logJacobianDet 𝒯.D (Function.update τ b x) / logJacobianDet 𝒯.D τ) ∧
        algebraMap K K₁ φ = τ b := by
    intro τ hTau3
    have hinj := injective_of_log_deriv_det_ne_zero 𝒯.D τ (hτ τ hTau3).1
    let ψ : Fin s → Φ := fun b => ⟨pre (τ b), hΦ τ hTau3 b⟩
    have hψ : Function.Injective ψ := by
      intro b b' h
      apply hinj
      rw [← hpre τ hTau3 b, ← hpre τ hTau3 b']
      exact congrArg (fun φ : Φ => algebraMap K K₁ φ.1) h
    let c : Fin s → F := fun b => z.val (logJacobianDet 𝒯.D (Function.update τ b x) / logJacobianDet 𝒯.D τ)
    refine ⟨fun φ => ∑ b, if φ = ψ b then c b else 0, fun a => ?_, fun φ => ?_⟩
    · rw [log_deriv_eq_sum_det_ratios 𝒯.D τ x (hτ τ hTau3).1 a, val_sum_mul_of_mem z _ _ (fun b => (hPointwise τ hTau3 a b).2.1)
        (fun b => (hPointwise τ hTau3 a b).2.2)]
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, ψ, c, hpre τ hTau3 b]
    · by_cases h : ∃ b, φ = ψ b
      · obtain ⟨b, rfl⟩ := h
        right
        refine ⟨b, ?_, hpre τ hTau3 b⟩
        beta_reduce
        rw [Finset.sum_eq_single b]
        · simp [c]
        · intro b' _ hb'
          rw [ite_eq_right_iff]
          intro h'
          exact absurd (hψ h').symm hb'
        · simp
      · left
        beta_reduce
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]
        intro h'
        exact absurd ⟨b, h'⟩ h
  refine ⟨fun v => ?_, fun w => ?_⟩
  ·
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
    let σ : TensorValuationExtension.ScaledPoint K₁ :=
      { F := F, z := z, w := v.1, μ := B, one_le := by linarith
        add_le := fun a b => by
          calc v.1 (a + b) ≤ v.1 a + v.1 b := v.1.add_le a b
            _ ≤ 2 * max (v.1 a) (v.1 b) := by
              linarith [le_max_left (v.1 a) (v.1 b), le_max_right (v.1 a) (v.1 b)]
            _ ≤ B * max (v.1 a) (v.1 b) :=
              mul_le_mul_of_nonneg_right hB' (le_max_of_le_left (v.1.nonneg a)) }
    have hAdmissible3 : σ.AdmissibleScale G₀ S₀ := by
      refine ⟨hG₀, fun c hc => ?_⟩
      show v (z.val c) ≤ (B : ℝ)
      rw [hVal2 c hc, ← v.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
      have h1 : (|extendModuli c| : ℚ) ≤ ⌈|extendModuli c|⌉₊ := Nat.le_ceil _
      have h2 : ⌈|extendModuli c|⌉₊ ≤ B := (Finset.single_le_sum (f := fun c => ⌈|extendModuli c|⌉₊)
        (fun _ _ => Nat.zero_le _) hc).trans (Nat.le_add_left _ 2)
      have h3 : (|extendModuli c| : ℚ) ≤ B := h1.trans (by exact_mod_cast h2)
      exact_mod_cast h3
    obtain ⟨τ, hTau3, hBounded3⟩ := hMainBound σ hAdmissible3
    obtain ⟨γ, hγ, hγ'⟩ := hComposite τ hTau3
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨b, hb, -⟩
    · rw [h0, map_zero]
      positivity
    · rw [hb]
      calc v (z.val (logJacobianDet 𝒯.D (Function.update τ b x) / logJacobianDet 𝒯.D τ)) ≤ (B : ℝ) ^ n := (hBounded3 x hx b).1
        _ ≤ (N : ℝ) := by exact_mod_cast hBN
  ·
    have hw : IsNonarchimedean w.1 := fun a b => w.add_le a b
    have hdNonneg : (den : F) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    have hdPos : 0 < w (den : F) := w.pos_iff.mpr hdNonneg
    have hdBound2 : w (den : F) ≤ 1 := hw.apply_natCast_le_one (by simp) (by simp)
    have hBUpper : w (B : F) ≤ 1 := hw.apply_natCast_le_one (by simp) (by simp)
    have hμ : 1 ≤ (w (den : F))⁻¹ := (one_le_inv₀ hdPos).mpr hdBound2
    let σ : TensorValuationExtension.ScaledPoint K₁ :=
      { F := F, z := z, w := w.1, μ := (w (den : F))⁻¹, one_le := hμ
        add_le := fun a b => (hw a b).trans (le_mul_of_one_le_left (le_max_of_le_left (w.1.nonneg a)) hμ) }
    have hAdmissible3 : σ.AdmissibleScale G₀ S₀ := by
      refine ⟨hG₀, fun c hc => ?_⟩
      show w (z.val c) ≤ (w (den : F))⁻¹
      have h := abs_rat_mul_le_one_of_den_dvd w.1 hw (extendModuli c) den (Finset.dvd_prod_of_mem _ hc)
      rw [map_mul] at h
      rw [hVal2 c hc, ← one_div, le_div_iff₀ hdPos]
      exact h
    obtain ⟨τ, hTau3, hBounded3⟩ := hMainBound σ hAdmissible3
    obtain ⟨γ, hγ, hγ'⟩ := hComposite τ hTau3
    have hNSetAux : w (N : F) = (w (B : F) * w (den : F)) ^ (n + 1) := by
      simp only [N]
      push_cast
      rw [map_pow, map_mul]
    have hA : w (N : F) ≤ w (den : F) ^ (n + 1) := by
      rw [hNSetAux]
      exact pow_le_pow_left₀ (mul_nonneg (w.1.nonneg _) (w.1.nonneg _))
        (mul_le_of_le_one_left (w.1.nonneg _) hBUpper) _
    have hNLeMul : w (N : F) ≤ w (den : F) ^ n :=
      hA.trans (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hdPos.le n) hdBound2)
    have hNBound2 : w (N : F) ≤ w (den : F) := hA.trans (pow_le_of_le_one hdPos.le hdBound2 (Nat.succ_ne_zero n))
    have hCoeffBound : ∀ y : F, w y ≤ (w (den : F))⁻¹ ^ n → w ((N : F) * y) ≤ 1 := by
      intro y hy
      rw [map_mul]
      calc w (N : F) * w y ≤ w (den : F) ^ n * (w (den : F))⁻¹ ^ n :=
            mul_le_mul hNLeMul hy (w.1.nonneg _) (pow_nonneg hdPos.le n)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hdPos.ne', one_pow]
    refine ⟨γ, hγ, fun φ => ⟨?_, fun hN1 hx1 => ?_⟩⟩
    · rcases hγ' φ with h0 | ⟨b, hb, -⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_le_one
      · rw [hb]
        exact hCoeffBound _ (hBounded3 x hx b).1
    · have hBasicBound : w (den : F) = 1 := le_antisymm hdBound2 (hN1.symm.le.trans hNBound2)
      have hμ1 : σ.μ = 1 := by
        show (w (den : F))⁻¹ = 1
        rw [hBasicBound, inv_one]
      rcases hγ' φ with h0 | ⟨b, hb, hPhiBasis⟩
      · right
        rw [h0, map_zero]
        exact zero_lt_one
      · by_cases hfb : w (z.val (algebraMap K K₁ φ)) = 1
        · exact Or.inl hfb
        · right
          rw [hb]
          exact (hBounded3 x hx b).2 hμ1 hx1 (by rw [← hPhiBasis]; exact hfb)

end ArithmeticCore.V.AbcCriteria.Compatibility
