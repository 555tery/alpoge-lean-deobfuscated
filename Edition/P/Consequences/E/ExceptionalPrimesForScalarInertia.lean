/- Reading edition
For distinct embeddings and a small compatible determinant, constructs a positive integer
M ≤ p² excluding scalar inertia comparisons away from 6pM where j is integral.
-/

module
public import P.Consequences.P.PrimitiveIsogenyMatrices
public import P.Consequences.F.FramePeriodLatticeHomothety
public import P.Consequences.F.FrameDeterminantIndependence
public import P.Consequences.I.InertiaFrameDeterminantOne
public import P.Consequences.S.SmallModularRationalRepresentatives
public import P.Consequences.I.InertiaCongruenceForFrameValues
public import P.Consequences.L.LatticeRigidityFromTorsionCongruences
public import P.Consequences.H.HomotheticLatticesDetermineEmbeddings

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem nat_cast_order_nonneg (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ projectiveVanishingOrder w (n : L) := by
  unfold projectiveVanishingOrder
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

private theorem nat_mul_order_eq_zero_iff (w : HeightOneSpectrum (𝓞 L)) {x y : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) : projectiveVanishingOrder w ((x * y : ℕ) : L) = 0 ↔ projectiveVanishingOrder w (x : L) = 0 ∧
        projectiveVanishingOrder w (y : L) = 0 := by
  have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
  have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
  have hmul : projectiveVanishingOrder w ((x * y : ℕ) : L) = projectiveVanishingOrder w (x : L) + projectiveVanishingOrder w (y : L) := by
    unfold projectiveVanishingOrder
    rw [Nat.cast_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
      ((Valuation.ne_zero_iff _).2 hy'), neg_add]
  have := nat_cast_order_nonneg w x
  have := nat_cast_order_nonneg w y
  omega

omit [Fact p.Prime] in
private theorem orders_eq_zero_of_six_p_mul (w : HeightOneSpectrum (𝓞 L)) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0)
    (h : projectiveVanishingOrder w ((6 * p * m : ℕ) : L) = 0) :
    projectiveVanishingOrder w (6 * p : L) = 0 ∧ projectiveVanishingOrder w (p : L) = 0 ∧ projectiveVanishingOrder w (m : L) = 0 := by
  obtain ⟨h₁, h₂⟩ := (nat_mul_order_eq_zero_iff w (by positivity) hm).1 h
  have h₃ := ((nat_mul_order_eq_zero_iff w (by norm_num) hp).1 h₁).2
  refine ⟨?_, h₃, h₂⟩
  simpa using h₁

private theorem coprime_prime_of_pos_of_lt {x : ℕ} (h₀ : 0 < x) (hx : x < p) : Nat.Coprime p x :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (Nat.not_dvd_of_pos_of_lt h₀ hx)

private theorem affine_compatible_one (τ : ℍ) : IsMobiusTransform 1 τ τ :=
  ⟨by simp, by simp⟩

private theorem embeddings_eq_of_small_scalar_relation (f : Frame W p L) (hAdjoinJTop : IntermediateField.adjoin ℚ {jInv2 W} = ⊤)
    (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (hXZero2 : IsMobiusTransform X₀ (f.τ a) (f.τ b))
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (hwAux14 : projectiveVanishingOrder w (6 * p : L) = 0)
    (hValAux3 : 0 ≤ projectiveVanishingOrder w (a (jInv2 W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) {k : ZMod p} (hS : f.S s a = k • X₀.map ((↑) : ℤ → ZMod p))
    {u v : ℤ} (hu : u ≠ 0) (hWitness : (v : ZMod p) ≠ 0) (hRepr3 : (v : ZMod p) * k = u)
    (hw : projectiveVanishingOrder w ((6 * p * (u.natAbs ^ 2 * X₀.det.natAbs) * v.natAbs ^ 2 : ℕ) : L) = 0)
    (hsize : 24 * (u.natAbs ^ 2 * X₀.det.natAbs + v.natAbs ^ 2) < p ^ 2)
    (hcop : Nat.Coprime p (u.natAbs ^ 2 * X₀.det.natAbs * v.natAbs ^ 2)) : a = b := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact hWitness (by simp)
  obtain ⟨Λ₁, s₁, hs₁, hc₁, hm₁, hW₁⟩ := exists_scaled_fricke_superlattice hXZero2 hu p
  obtain ⟨Λ₂, s₂, hs₂, hc₂, hm₂, hW₂⟩ := exists_scaled_fricke_superlattice (affine_compatible_one (f.τ a)) hv₀ p
  have hμ₁ : detAutomorphyQuotient 1 (f.τ a) = 1 := by simp [detAutomorphyQuotient]
  have hMapEq12 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [det_one, Int.natAbs_one, mul_one] at hc₂
  simp only [hμ₁, mul_one] at hm₂
  simp only [hMapEq12, one_mulVec] at hW₂
  have hSApply : ∀ v' : Fin 2 → ZMod p, f.S s a *ᵥ ((v : ZMod p) • v') =
      (u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v') := by
    intro v'
    rw [hS, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, hRepr3]
  have hΛ : Λ₁.lattice = Λ₂.lattice := by
    refine lattice_eq_of_torsion_congruence f.ι w (f.τ a) (a (jInv2 W)) (f.invariant a) hValAux3 hs₁ hs₂
      (by rw [hc₁, hc₂]; exact hw) (by linarith) (by rw [hc₁, hc₂]; exact hcop)
      ![fun k' v' => f.ξ b k' ((u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v')),
        fun k' v' => f.ξ a k' ((v : ZMod p) • v')] ?_ ?_ ?_
    · intro k' v'
      simp only [Matrix.cons_val_zero]
      rw [f.compat12, hW₁]
    · intro k' v'
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f.compat12, hW₂]
    · intro k' v' hv'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h := frame_value_congr_of_inertia f w hwAux14 s a hValAux3 hs k' (smul_ne_zero hWitness hv')
      rwa [hsab, hSApply] at h
  have hμ := det_automorphy_quotient_ne_zero hXZero2
  have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.2 hu
  have hv' : (v : ℂ) ≠ 0 := Int.cast_ne_zero.2 hv₀
  refine embeddings_eq_of_homothetic_lattices f hAdjoinJTop a b
    (div_ne_zero (mul_ne_zero hu' hμ) hv' : (u : ℂ) * detAutomorphyQuotient X₀ (f.τ a) / v ≠ 0) fun z => ?_
  constructor
  · intro hz
    have h₁ : z / (u * detAutomorphyQuotient X₀ (f.τ a)) ∈ Λ₁.lattice := by
      refine (hm₁ _).2 ?_
      convert hz using 1
      field_simp
    rw [hΛ] at h₁
    refine ⟨v * (z / (u * detAutomorphyQuotient X₀ (f.τ a))), (hm₂ _).1 h₁, ?_⟩
    field_simp
  · rintro ⟨ω, hω, rfl⟩
    have h₁ : ω / v ∈ Λ₂.lattice := by
      refine (hm₂ _).2 ?_
      convert hω using 1
      field_simp
    rw [← hΛ] at h₁
    convert (hm₁ _).1 h₁ using 1
    field_simp

theorem exists_exceptional_factor_nonscalar (f : Frame W p L) (hAdjoinJTop : IntermediateField.adjoin ℚ {jInv2 W} = ⊤)
    (hp : 1000 ≤ p)
    (a b : F →+* L) (hab : a ≠ b) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (hXZero2 : IsMobiusTransform X₀ (f.τ a) (f.τ b))
    (hn : 1000 * X₀.det < p) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p ^ 2 ∧ ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L),
      projectiveVanishingOrder w (6 * p * M : L) = 0 → 0 ≤ projectiveVanishingOrder w (a (jInv2 W)) →
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → (s : L →+* L).comp a = b →
          ¬ IsScalarMatrix ((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) := by
  have hp₀ : p ≠ 0 := by omega
  have hn₀ : 0 < X₀.det := hXZero2.1
  set Y := X₀.map ((↑) : ℤ → ZMod p) with hY
  have hDetAux7 : Y.det = (X₀.det : ZMod p) := by
    rw [hY, show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hnp : (X₀.det : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Int.le_of_dvd hn₀ h
    linarith
  have key : ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), projectiveVanishingOrder w (p : L) = 0 →
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → IsScalarMatrix (Y.adjugate * f.S s a) →
      ∃ k : ZMod p, f.S s a = k • Y ∧ k ^ 2 * (X₀.det : ZMod p) = 1 := by
    rintro w s hwp hs ⟨c, hc⟩
    have hDetAux4 := frame_s_det_eq_one_of_inertia f w hwp s a hs
    have h₁ : (X₀.det : ZMod p) • f.S s a = c • Y := by
      have h := congrArg (Y * ·) hc
      simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, hDetAux7, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    have hPowAux5 : f.S s a = (c * (X₀.det : ZMod p)⁻¹) • Y := by
      rw [mul_comm, ← smul_smul, ← h₁, smul_smul, inv_mul_cancel₀ hnp, one_smul]
    refine ⟨_, hPowAux5, ?_⟩
    rw [hPowAux5, Matrix.det_smul, Fintype.card_fin, hDetAux7] at hDetAux4
    exact hDetAux4
  set N := X₀.det.natAbs with hN
  have hNz : (N : ℤ) = X₀.det := Int.natAbs_of_nonneg hn₀.le
  have hN₀ : 0 < N := Int.natAbs_pos.2 hn₀.ne'
  have hpBound : 1000 * N < p := by
    have : ((1000 * N : ℕ) : ℤ) < p := by push_cast; rw [hNz]; exact hn
    exact_mod_cast this
  by_cases hk₀ : ∃ k₀ : ZMod p, k₀ ^ 2 * (X₀.det : ZMod p) = 1
  · obtain ⟨k₀, hk₀⟩ := hk₀
    obtain ⟨u, v, hNz2, hu2, hVSpec3, hRepr3⟩ := exists_small_modular_fraction k₀
    have hvp : (v : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      have h₁ := Int.le_of_dvd hNz2 h
      have hp' : (1000 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hkZeroNe : k₀ ≠ 0 := by
      rintro rfl
      simp at hk₀
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero] at hRepr3
      exact mul_ne_zero hvp hkZeroNe hRepr3
    set U := u.natAbs with hU
    set V := v.natAbs with hV
    have hU₀ : 0 < U := Int.natAbs_pos.2 hu0
    have hVAux3 : 0 < V := Int.natAbs_pos.2 hNz2.ne'
    have hScaledSum4 : U ^ 2 ≤ p := by
      have : ((U ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hU, Int.natAbs_sq]; exact hu2
      exact_mod_cast this
    have hV2 : V ^ 2 ≤ p := by
      have : ((V ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hV, Int.natAbs_sq]; exact hVSpec3
      exact_mod_cast this
    have hUV : U * V ≤ p := by
      by_contra h
      have h' := not_le.1 h
      nlinarith
    refine ⟨N * (U * V), by positivity, by nlinarith, ?_⟩
    intro w s hw hValAux3 hs hsab hFourK
    have hw' : projectiveVanishingOrder w ((6 * p * (N * (U * V)) : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨hwAux14, hwp, hMAux5⟩ := orders_eq_zero_of_six_p_mul w hp₀ (by positivity) hw'
    have hwSpec7 := ((nat_mul_order_eq_zero_iff w hN₀.ne' (by positivity)).1 hMAux5).2
    obtain ⟨k, hPowAux5, hkBound6⟩ := key w s hwp hs hFourK
    have hKLe : k ^ 2 = k₀ ^ 2 := mul_right_cancel₀ hnp (hkBound6.trans hk₀.symm)
    have core : ∀ u' : ℤ, u'.natAbs = U → (v : ZMod p) * k = u' → False := by
      intro u' hu' hValPow5
      refine hab (embeddings_eq_of_small_scalar_relation f hAdjoinJTop a b hXZero2 w s hwAux14 hValAux3 hs hsab hPowAux5
        (u := u') (Int.natAbs_pos.1 (hu' ▸ hU₀)) hvp hValPow5 ?_ ?_ ?_)
      · rw [hu', ← hN, ← hV, show 6 * p * (U ^ 2 * N) * V ^ 2 = 6 * p * (N * (U * V)) * (U * V) by ring]
        exact (nat_mul_order_eq_zero_iff w (by positivity) (by positivity)).2 ⟨hw', hwSpec7⟩
      · rw [hu', ← hN, ← hV]
        have h₁ : U ^ 2 * N ≤ p * N := Nat.mul_le_mul_right _ hScaledSum4
        nlinarith
      · rw [hu', ← hN, ← hV]
        have hUp : U < p := by nlinarith
        have hVProp6 : V < p := by nlinarith
        exact ((Nat.Coprime.pow_right 2 (coprime_prime_of_pos_of_lt hU₀ hUp)).mul_right
          (coprime_prime_of_pos_of_lt hN₀ (by omega))).mul_right
          (Nat.Coprime.pow_right 2 (coprime_prime_of_pos_of_lt hVAux3 hVProp6))
    rcases (Commute.all k k₀).sq_eq_sq_iff_eq_or_eq_neg.1 hKLe with rfl | rfl
    · exact core u rfl hRepr3
    · exact core (-u) (Int.natAbs_neg u) (by rw [mul_neg, hRepr3, Int.cast_neg])
  · refine ⟨N, hN₀, by nlinarith, ?_⟩
    intro w s hw hValAux3 hs hsab hFourK
    have hw' : projectiveVanishingOrder w ((6 * p * N : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨-, hwp, -⟩ := orders_eq_zero_of_six_p_mul w hp₀ hN₀.ne' hw'
    obtain ⟨k, -, hkBound6⟩ := key w s hwp hs hFourK
    exact hk₀ ⟨k, hkBound6⟩

end ArithmeticResults.DegreeTheory
