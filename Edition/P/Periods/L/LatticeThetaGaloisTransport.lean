/- Reading edition
Establishes torsion determination and Galois transport for lattice theta functions, then
constructs a bounded invariant homogeneous system from suitably scaled translates.
-/

import P.Periods.H.HomogeneousSeparationAndOrbitDescent
import P.Periods.P.PeriodHeightsAndThetaModelRealization

section

open ArithBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : GaloisThetaSystem2 g k C Γ}
  {F F' F'' G G' : RealCoordinatePair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → RealCoordinatePair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem symplectic_pairing_nsmul_left (n : ℕ) (a b : RealCoordinatePair (Fin g)) :
    symplecticPairing3 (n • a) b = n * symplecticPairing3 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_left]

theorem symplectic_pairing_nsmul_right (n : ℕ) (a b : RealCoordinatePair (Fin g)) :
    symplecticPairing3 a (n • b) = n * symplecticPairing3 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_right]

theorem nsmul_inv_smul2 {n : ℕ} (h : n ≠ 0) (a : RealCoordinatePair (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace GaloisThetaSystem2

theorem pairing_integral_of_mem_kernel {a b : RealCoordinatePair (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) :
    ∃ z : ℤ, symplecticPairing3 a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, symplectic_lattice_pair l l'⟩

theorem map_nsmul_eq_zero_of_dvd {m n : ℕ} {a : RealCoordinatePair (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) :
    X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem torsion_iff_of_action {a a' : RealCoordinatePair (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem exists_action_preimage (σ : Γ) (a' : RealCoordinatePair (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by
    simp [e, ← Module.End.mul_apply, ← map_mul]

theorem IsThetaForm3.smul (h : X.IsThetaForm3 F) (c : ℂ) : X.IsThetaForm3 (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [twisted_translate_smul, h.2 l hl]⟩

theorem IsThetaForm3.twisted_translate (h : X.IsThetaForm3 F) {b : RealCoordinatePair (Fin g)} (hb : ∀ l, X.map l = 0 →
    ∃ z : ℤ, 16 * symplecticPairing3 b l = z) :
    X.IsThetaForm3 (CoordinateBoundParameters.twisted_translate 1 b F) := by
  refine ⟨h.1.twisted_translate X.isPeriodMatrix b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [twisted_translate_comp, twisted_translate_comp, add_comm,
    symplectic_skew _ b, symplectic_pairing_nsmul_right, Nat.cast_ofNat, hz, exp_pi_i_eq_of_add_two_int z]
  push_cast
  ring

theorem IsThetaForm3.periodic2 (h : X.IsThetaForm3 F) {l y : RealCoordinatePair (Fin g)} (hl : X.map l = 0) {z : ℤ}
    (hz : 8 * symplecticPairing3 l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [CoordinateBoundParameters.twisted_translate, symplectic_pairing_nsmul_left, exp_pi_i_eq_of_add_two_int (t := 0) z (by
    norm_cast; push_cast; linarith), exp_pi_i_zero, one_mul] at e

theorem thetaChar_is_lattice_theta : X.IsThetaForm3 (theta7 X.Ω) := by
  refine ⟨X.isPeriodMatrix.theta_is_theta_form, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← lattice_cast_zsmul,
    X.isPeriodMatrix.theta_lattice_translation, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem IsThetaForm3.toSection2 (h : X.IsThetaForm3 F) : PeriodicThetaForm (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem is_lattice_theta_translate_value (b) : X.IsThetaForm3 (X.translatedTheta b) := by
  unfold translatedTheta
  split_ifs with h
  · exact GaloisThetaSystem2.thetaChar_is_lattice_theta.twisted_translate fun l hl => symplectic_smul_left _ l 16 ▸ h l hl
  · simpa using (GaloisThetaSystem2.thetaChar_is_lattice_theta (X := X)).smul 0

theorem eq_zero_of_vanishes_on_torsion {r : ℕ} (h : PeriodicThetaForm (16 * k) X.Ω r F) (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.exists_nonzero_torsion_eval X.isPeriodMatrix (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (map_nsmul_eq_zero_of_dvd ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, scaledLatticePoint, nsmul_inv_smul2 h₀, X.exponent]

theorem exists_preimage_galois_value2 (σ : Γ) (M₀ : M ≠ 0) {x' : RealCoordinatePair (Fin g)} (h : X.map (M • x') = 0) :
    ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.Intertwines2 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.exists_action_preimage σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by
    rw [← torsion_iff_of_action ha, e, mul_smul, nsmul_inv_smul2 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, nsmul_inv_smul2 h₀]

theorem Intertwines2.eval_eq_of_fixed_torsion (h : X.Intertwines2 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) :
      F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, nsmul_inv_smul2 h₀, hx]
  simpa only [nsmul_inv_smul2 h₀] using (h _ _ _ (by
    omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem Intertwines2.trans (h : X.Intertwines2 σ F F') (h' : X.Intertwines2 τ F' F'') :
    X.Intertwines2 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((torsion_iff_of_action ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem transport_dual_and_theta_translate (hF : X.IsThetaForm3 F) {n : ℕ} (n₀ : n ≠ 0)
    {U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧
      σ.1 (theta7 X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (expPiI (16 * symplecticPairing3 a b)) = expPiI (16 * symplecticPairing3
        (U a) (U b)))
    {β β' : RealCoordinatePair (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * symplecticPairing3 (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * symplecticPairing3 (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n →
      X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (twisted_translate 1 (32 • β) (theta7 X.Ω) ((16 * m) • a)) = d * twisted_translate 1
          (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by
    rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
    ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have hIdentityBlock (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * symplecticPairing3 (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.exists_action_preimage σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← torsion_iff_of_action hy, nsmul_inv_smul2 n₀, hl]
    obtain ⟨ν, originData, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [symplectic_pairing_nsmul_left, exp_pi_i_eq_of_add_two_int (t := 0) z (by norm_cast; push_cast; linarith),
      exp_pi_i_zero, map_one] at h₁
    obtain ⟨z₁, h₂⟩ :=
      is_integer_of_exp_two_pi_i_eq_one (r := 8 * symplecticPairing3 (U (2 • 32 • β)) (U (n • y))) (by
        rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := GaloisThetaSystem2.pairing_integral_of_mem_kernel ((torsion_iff_of_action e n).2 hβ) originData
    obtain ⟨z₃, h₄⟩ := GaloisThetaSystem2.pairing_integral_of_mem_kernel μ₀ hl
    obtain ⟨hmLeZ, h₅⟩ := GaloisThetaSystem2.pairing_integral_of_mem_kernel μ₀ originData
    simp only [map_nsmul, hμ, hν, smul_add, nsmul_inv_smul2 n₀, symplectic_add_left,
      symplectic_add_right, symplectic_pairing_nsmul_left,
      symplectic_pairing_nsmul_right, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * hmLeZ), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨hIdentityBlock, fun m a a' hm ha e' => ?_⟩
  have a₀ := map_nsmul_eq_zero_of_dvd ha hm
  obtain ⟨ν, originData, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := hIdentityBlock μ μ₀
  obtain ⟨w, hw⟩ := GaloisThetaSystem2.pairing_integral_of_mem_kernel originData ((torsion_iff_of_action e' _).2 ha)
  have h₁ : twisted_translate 1 (32 • β') F = twisted_translate 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [twisted_translate_comp, symplectic_skew, symplectic_pairing_nsmul_right,
      symplectic_pairing_nsmul_right, exp_pi_i_eq_of_add_two_int (t := 0) (-z) (by norm_cast; push_cast; linarith),
      exp_pi_i_zero, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.twisted_translate hIdentityBlock).periodic2 (l := m • ν) (z := 128 * w) (by
    rw [map_nsmul, originData, smul_zero])
    (by
      rw [symplectic_pairing_nsmul_right] at hw ⊢
      rw [symplectic_pairing_nsmul_left]
      push_cast at hw ⊢
      linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [twisted_translate, map_mul, mul_smul 16 m, symplectic_pairing_nsmul_right 16,
    Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem exists_galois_theta_translate (σ : Γ) (b) :
    ∃ F', X.IsThetaForm3 F' ∧ X.Intertwines2 σ (X.translatedTheta b) F' := by
  unfold translatedTheta
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (GaloisThetaSystem2.thetaChar_is_lattice_theta
      (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [IsInDualLattice, symplectic_smul_left] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (thetaCoordinates_ne_zero X.isPeriodMatrix even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : BoundedCoordinatePair (Fin g) N) (N₀ : N ≠ 0) :
    X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • boundedToRealPair b) = 0 := by
    rw [mul_smul, nsmul_inv_smul2 (by omega), mul_smul, torsion_point_eq_inv_smul_lattice,
      nsmul_inv_smul2 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * symplecticPairing3 (boundedToRealPair c) l = z := by
    simpa only [symplectic_smul_left] using sixteen_smul_half_point_mem_dual2
      (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • boundedToRealPair b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • boundedToRealPair c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * symplecticPairing3 (32 • β) l = z) ∧
    ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' →
        σ.1 (twisted_translate 1 (boundedToRealPair b) (theta7 X.Ω) ((16 * m) • a)) =
        σ.1 (thetaCoordinate2 2 X.Ω 0 c) / twisted_translate 1 (32 • γ) F 0 * twisted_translate 1 (32 • β) F
          ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := GaloisThetaSystem2.transport_dual_and_theta_translate ⟨h₁, h₂⟩ n₀ hU (map_nsmul_eq_zero_of_dvd (order b (by
      omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [nsmul_inv_smul2 (by omega)])
    have v := (GaloisThetaSystem2.transport_dual_and_theta_translate ⟨h₁, h₂⟩ n₀ hU (map_nsmul_eq_zero_of_dvd (order c two_ne_zero)
      ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [nsmul_inv_smul2 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [nsmul_inv_smul2 (by omega)] at u v
    rw [smul_zero, ← theta_coord_eq_translate X.isPeriodMatrix] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (IsThetaForm3.twisted_translate ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ =>
    (key m m₀).2 a a'⟩

end GaloisThetaSystem2

end Reduction24

end

section

open ArithBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : GaloisThetaSystem2 g k C Γ}
  {F F' F'' G G' : RealCoordinatePair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → RealCoordinatePair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace GaloisThetaSystem2

theorem IsThetaForm3.add (h : X.IsThetaForm3 F) (h' : X.IsThetaForm3 G) : X.IsThetaForm3 (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [CoordinateBoundParameters.twisted_translate, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

theorem Intertwines2.add (h : X.Intertwines2 σ F F') (h' : X.Intertwines2 σ G G') :
    X.Intertwines2 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

theorem Intertwines2.smul (h : X.Intertwines2 σ F F') (c : ℂ) :
    X.Intertwines2 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

theorem Intertwines2.symm (h : X.Intertwines2 σ F F') : X.Intertwines2 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by
      rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

theorem IsThetaForm3.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.IsThetaForm3 F) (h' : X.IsThetaForm3 G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := eq_zero_of_vanishes_on_torsion (h.add (h'.smul (-1))).toSection2 M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

theorem Intertwines2.unique2 (h : X.Intertwines2 σ F F') (h' : X.Intertwines2 σ F F'')
    (t : X.IsThetaForm3 F') (t' : X.IsThetaForm3 F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := exists_preimage_galois_value2 σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def galoisStableThetas2 : Submodule ℂ (RealCoordinatePair (Fin g) → ℂ) where
  carrier := {F | X.IsThetaForm3 F ∧ ∀ σ : Γ, ∃ F', X.IsThetaForm3 F' ∧ X.Intertwines2 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.IsThetaForm3 0 :=
      ⟨by simpa using X.isPeriodMatrix.theta_is_theta_form.smul 0,
        fun l _ => funext fun a => by simp [twisted_translate]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

private theorem exists_conjugate_in_theta_submodule (σ : Γ) (w : X.galoisStableThetas2) :
    ∃ w' : X.galoisStableThetas2, X.Intertwines2 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem exists_galois_rep_on_sections :
    ∃ a : Γ → X.galoisStableThetas2 →+ X.galoisStableThetas2, (∀ σ w, X.Intertwines2 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using exists_conjugate_in_theta_submodule (X := X)
  have u : ∀ σ (w w' : X.galoisStableThetas2), X.Intertwines2 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).unique2 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

theorem HasBoundedTorsionValues.quadratic_packing_normal_form (M₀ : M ≠ 0) (h : X.HasBoundedTorsionValues M B F)
    (e : X.Intertwines2 σ F F') :
    X.HasBoundedTorsionValues M B F' where
  hTorsionAlgebraic n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := exists_preimage_galois_value2 σ n₀ hx
    rw [e' _ _ e]
    exact (h.hTorsionAlgebraic n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := exists_preimage_galois_value2 σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end GaloisThetaSystem2

theorem GaloisThetaSystem2.exists_bounded_invariant_system (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.IsAdmissible16 M B ω) {c : ℂ}
    (c₀ : c ≠ 0)
    (low : ∀ b, X.HasBoundedTorsionValues M B (c • X.translatedTheta b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 →
      σ.1 (c * X.translatedTheta b x) = c * X.translatedTheta b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → RealCoordinatePair (Fin g) → ℂ, X.IsAdapted6 ψ ∧
      ∀ i, X.HasBoundedTorsionValues M (nestedBound3 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := exists_invariant_orbit_sums_spanning h.orbit
  obtain ⟨a, ha, mul, lin⟩ := exists_galois_rep_on_sections (X := X)
  let w : BoundedCoordinatePair (Fin g) (16 * k) → X.galoisStableThetas2 := fun b =>
    c • ⟨X.translatedTheta b, is_lattice_theta_translate_value b, fun σ => exists_galois_theta_translate σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).eval_eq_of_fixed_torsion M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : BoundedCoordinatePair (Fin g) (16 * k) × Fin r → X.galoisStableThetas2 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (BoundedCoordinatePair (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.HasBoundedTorsionValues M B (a (s j) (w b)).1 :=
    fun b j => (low b).quadratic_packing_normal_form M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.galoisStableThetas2.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.translatedTheta b = c⁻¹ • X.galoisStableThetas2.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).isAlgebraic2.pow _).mul ((lw _ j).hTorsionAlgebraic n x n₀ hx)
  · beta_reduce
    rw [val]
    exact HasBoundedHeight2.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end Reduction24

end
