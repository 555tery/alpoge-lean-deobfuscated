/- Reading edition
Combines Hermitian form normalization and lattice divisibility to construct conjugate
theta functions with linear torsion lifts preserving the transformed symplectic phases.
-/

import Mathlib.Data.Rat.Star
import P.ExplicitBounds.T.ThetaCorrespondenceRealization
import P.ExplicitBounds.B.BlockPeriodsAndSymplecticLatticeBases

section
open ArithBounds.ThetaUniformization
namespace ArithBounds.CoordinateBoundParameters.Torsion7

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g))} {ϑ : (Fin g → ℂ) → BoundedCoordinatePair (Fin g) 4 → ℂ}

noncomputable def imaginaryHermitianForm (H : Matrix (Fin g) (Fin g) ℂ) :
    LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (hermitianPairing H a b).im) (fun _ _ _ => by
    simp [hermitianPairing, mulVec_add])
    (fun _ _ _ => by simp [hermitianPairing, mulVec_smul]) (fun _ _ _ => by
      simp [hermitianPairing]) fun _ _ _ => by simp [hermitianPairing]

theorem theta_form_pos_def_and_integral (h : ThetaCorrespondence Ω σ Λ (standardLattice g) G)
    (t : IsThetaFunction Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (thetaCoordinates 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, imaginaryHermitianForm H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (theta_four_addition_law h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.posSemidef_integral_and_invariant h.hLatticeMem4 fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v hWitness => ?_)), a2⟩
  obtain ⟨L, l1, routing_lower_bound⟩ := exists_theta_parametrization h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from hWitness, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : thetaCoordinates 4 Ω a = σ.symm (c * c₀⁻¹) • thetaCoordinates 4 Ω 0 :=
      funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.theta_coords_eq_phase_smul,
      h.sg.theta_coords_eq_phase_smul, smul_smul,
      ← eq_inv_smul_iff₀ (exp_pi_i_ne_zero _), smul_smul] at e
    have := (routing_lower_bound.inj _ _).1 ⟨_, e⟩
    rw [show periodMap Ω 0 = 0 by
      ext; simp [periodMap, complexifyVector, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.hLatticeMem4.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem nsmul_inv_nat_smul {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0)
    (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem lift_maps_lattice_surjective_mod (h : ThetaCorrespondence Ω σ Λ (standardLattice g) G) {n : ℕ}
    (hn : n ≠ 0) {U : RealCoordinatePair (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ standardLattice g → (U a, a) ∈ G) : (∀ l ∈ standardLattice g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ standardLattice g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ standardLattice g := by
    simpa [nsmul_inv_nat_smul hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, nsmul_inv_nat_smul hn, map_nsmul, add_sub_cancel]

theorem standard_symplectic_integral {l l' : RealCoordinatePair (Fin g)} (h : l ∈ standardLattice g)
    (h' : l' ∈ standardLattice g) : ∃ k : ℤ, symplecticPairing3 l l' = k := by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_int_pair_eq.1 h
  obtain ⟨l', rfl⟩ := mem_lattice_iff_int_pair_eq.1 h'
  exact ⟨_, symplectic_lattice_pair _ _⟩

theorem exp_twice_eq_one_iff_integral {t : ℝ} : expPiI (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [expPiI, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem pairing_divisibility_iff_scaled {p : ℕ} (hp : p ≠ 0) {U : RealCoordinatePair (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ standardLattice g → ∀ b, (16 * p) • b ∈ standardLattice g →
      σ (expPiI (16 * symplecticPairing3 a b)) = expPiI (imaginaryHermitianForm H (U a) (U b))) {l l'}
        (h : l ∈ standardLattice g) (h' : l' ∈ standardLattice g) :
    (∃ k : ℤ, symplecticPairing3 l l' = p * k) ↔ ∃ k : ℤ,
      imaginaryHermitianForm H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, nsmul_inv_nat_smul (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, nsmul_inv_nat_smul (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, symplectic_smul_left, symplectic_smul_right,
    smul_eq_mul] at this
  replace this :
    σ (expPiI (2 * (symplecticPairing3 l l' / p : ℝ))) = expPiI
    (2 * (imaginaryHermitianForm H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := exp_twice_eq_one_iff_integral.symm.trans
    (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans exp_twice_eq_one_iff_integral)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem lattice_dvd_of_pairings_dvd {p : ℕ} {l : RealCoordinatePair (Fin g)} (h : l ∈ standardLattice g)
    (k : ∀ l' ∈ standardLattice g, ∃ k : ℤ, symplecticPairing3 l l' = p * k) :
      ∃ l' ∈ standardLattice g, l = p • l' := by
  obtain ⟨x, rfl⟩ := mem_lattice_iff_int_pair_eq.1 h
  choose a ha using fun i => k _ (mem_lattice_iff_int_pair_eq.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (mem_lattice_iff_int_pair_eq.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [symplectic_lattice_pair] at ha hb
  refine ⟨_, mem_lattice_iff_int_pair_eq.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i =>
    ?_)⟩
  · simpa [integerToRealPair] using ha i
  · simpa [integerToRealPair] using hb i

theorem gaussian_pullback_holomorphic (s : IsPeriodMatrix Ω) (h : H.IsHermitian)
    (k : ∀ a b, imaginaryHermitianForm H (N *ᵥ periodMap Ω a) (N *ᵥ periodMap Ω b) = 16 * symplecticPairing3
      a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : IsThetaForm Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      hermitianPairing H (N *ᵥ periodMap Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ periodMap Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ periodMap Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, hermitianPairing (Nᴴ * H * N) z y = hermitianPairing H (N *ᵥ z) (N *ᵥ y) :=
    fun z y => by
    simp only [hermitianPairing, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, hHomogeneous15, hSecondProduct⟩ :=
    exists_holomorphic_quadratic_correction s (isHermitian_conjTranspose_mul_mul N h) fun a b =>
    e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.exists_period_map_equiv
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : periodMap Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • periodMap Ω a := hP ▸ map_smul P _ _
  have e2 : complexifyVector ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • complexifyVector a.1 := by
    ext; simp [complexifyVector]
  simp only [← e1, hSecondProduct, e, expPiI, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem hermitian_gaussian_translation (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * hermitianPairing H (z + l) (z + l)) *
      Complex.exp (Real.pi * (hermitianPairing H z l + hermitianPairing H l l / 2)) =
    expPiI (imaginaryHermitianForm H z l) * Complex.exp (-(Real.pi / 2) * hermitianPairing H z z) := by
  rw [expPiI, ← Complex.exp_add, ← Complex.exp_add, pairing_add_add, pairing_swap_eq_conj h z l]
  congr 1
  have := Complex.sub_conj (hermitianPairing H z l)
  push_cast at this
  change _ = _ * ((hermitianPairing H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def IsThetaTorsionLift (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : RealCoordinatePair (Fin g) → ℂ) (n : ℕ)
    (U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)) : Prop :=
  (∀ l ∈ standardLattice g, U l ∈ standardLattice g) ∧ (∀ x ∈ standardLattice g, ∃ l ∈ standardLattice g,
    ∃ y ∈ standardLattice g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ standardLattice g → σ (theta7 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ standardLattice g →
        σ (expPiI (symplecticPairing3 a b)) = expPiI (symplecticPairing3 (U a) (U b))

theorem exists_theta_lifts_with_graph (s : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : RealCoordinatePair (Fin g) → ℂ)
    (Γ : AddSubgroup (RealCoordinatePair (Fin g) × RealCoordinatePair (Fin g))), IsPeriodMatrix Ω' ∧
      IsThetaForm Ω' 1 F ∧
    (∀ l ∈ standardLattice g, ∀ x, F (x + 4 • l) = expPiI (4 * symplecticPairing3 x l) * F x) ∧
      (∀ x, (x, 0) ∈ Γ → x ∈ standardLattice g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), IsThetaTorsionLift Ω σ (d • F) n U ∧ ∀ a, n • a ∈ standardLattice g →
      (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := exists_theta_correspondence s σ
  obtain ⟨H, ϑ, t, hHomogeneous15, hSecondProduct, hDeltaLe4⟩ := h.exists_theta_function_and_linear_lifts
  obtain ⟨pd, it⟩ := theta_form_pos_def_and_integral h t hSecondProduct
  have sc : ∀ z y, (hermitianPairing ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * imaginaryHermitianForm H z y :=
    fun z y => by
    simp [hermitianPairing, imaginaryHermitianForm, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, hBase75, hNormSub3, first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ := exists_normalized_period_matrix h.hLatticeMem4
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := hDeltaLe4 (16 * 1) (by omega)
      obtain ⟨u1, hLeMul3⟩ := lift_maps_lattice_surjective_mod h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := hLeMul3 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', hMulLeftLe, e⟩ := hLeMul3 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' hMulLeftLe
      obtain ⟨k, hk⟩ :=
        (pairing_divisibility_iff_scaled one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using standard_symplectic_integral a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := first_construction_cost_le_size fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := hDeltaLe4 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, hLeMul3⟩ := lift_maps_lattice_surjective_mod h (by have := hp.pos; omega) fun a ha =>
      (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := hLeMul3 l hl
    obtain ⟨a', a3, rfl⟩ := lattice_dvd_of_pairings_dvd (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (pairing_divisibility_iff_scaled hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j,
        ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.exists_period_map_equiv
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : RealCoordinatePair (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ periodMap Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b,
    imaginaryHermitianForm H (N *ᵥ periodMap Ω' a) (N *ᵥ periodMap Ω' b) = 16 * symplecticPairing3 a b :=
    fun a b => by
    rw [first_index_card_le_two_pow_T, sc]
    ring
  have ho := gaussian_pullback_holomorphic s' t.hermitian2 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 hBase75 hNormSub3
  have four : ∀ x : RealCoordinatePair (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact nsmul_inv_nat_smul four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => hBase75 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, hHomogeneous15 _ (hNormSub3 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      hermitian_gaussian_translation t.hermitian2, c1, symplectic_smul_left, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := hDeltaLe4 (4 * n) (by omega)
  obtain ⟨u1, hLeMul3⟩ := lift_maps_lattice_surjective_mod h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ standardLattice g → (4 * n) • (4⁻¹ : ℝ) • a ∈ standardLattice g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => hBase75 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, one_le_y, e⟩ := hLeMul3 _ (hNormSub3 x hx)
    exact ⟨l, l1, Ψ.symm y, hBase75 _ (by simpa using one_le_y), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [thetaCoordinates, twisted_translate, show boundedToRealPair (0 : BoundedCoordinatePair (Fin g) 4) = 0 by
      ext <;> simp [boundedToRealPair], smul_smul] at this
    simpa [symplecticPairing3, exp_pi_i_zero, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = expPiI (imaginaryHermitianForm H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, symplectic_smul_left, symplectic_smul_right] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end ArithBounds.CoordinateBoundParameters.Torsion7

end

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters.Torsion7

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgebraicIntermediateField}
  {e : RationalAlgebraicClosure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealCoordinatePair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : RealCoordinatePair (Fin g) → ℂ}

theorem exists_nsmul_mem_standard_lattice {a : RealCoordinatePair (Fin g)} (h : isTorsionPair a) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ standardLattice g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, mem_lattice_iff_int_pair_eq.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem exists_common_conjugate_theta (s : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : RealCoordinatePair (Fin g) → ℂ), IsPeriodMatrix Ω' ∧
    IsThetaForm Ω' 1 F ∧ (∀ l ∈ standardLattice g, ∀ x,
      F (x + 4 • l) = expPiI (4 * symplecticPairing3 x l) * F x) ∧
    (∃ x, isTorsionPair x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, IsThetaTorsionLift Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := exists_theta_lifts_with_graph s σ
  obtain ⟨a, a1, a2⟩ :=
    dense_torsion_pairs.exists_mem_open
    (isOpen_ne_fun s.theta_is_theta_form.continuous2
    (continuous_const (y := 0))) (Function.ne_iff.1 s.theta_ne_zero)
  obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_standard_lattice a1
  have normExponent : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ standardLattice g → (k * n) • a ∈ standardLattice g :=
    fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, hLeMul3⟩, hLeU⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (hLeMul3 a (by rw [mul_comm]; exact normExponent _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by
    simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (mem_lattice_iff_int_pair_eq.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, hInitialBound4⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (nsmul_inv_nat_smul (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (hInitialBound4 c (normExponent n hm)) (hLeU c hm))
  have e1 := (v3 ((4 * m) • c) (normExponent n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := standard_symplectic_integral (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), exp_pi_i_eq_of_add_two_int (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_left] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, symplectic_smul_right, hi]
      push_cast
      ring), exp_pi_i_zero, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have hSMulMem : ∀ {a}, n • a ∈ standardLattice g → (n * (m * (4 * m))) • a ∈ standardLattice g := fun e => by
    rw [mul_comm]
    exact normExponent _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (hSMulMem ha)).1, fun b hb =>
    (v3 a (hSMulMem ha)).2 b (hSMulMem hb)⟩⟩
  obtain ⟨l, hBase75, y, hNormSub3, e⟩ := v2 x hx
  exact ⟨l, hBase75, _, nsmul_mem hNormSub3 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem lattice_translate_eq_sign_on_torsion (s : IsPeriodMatrix Ω) (p : ∀ l ∈ standardLattice g,
    ∀ x, F (x + 4 • l) = expPiI (4 * symplecticPairing3 x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : IsThetaTorsionLift Ω σ F n U) {b} (hb : b ∈ standardLattice g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ standardLattice g → twisted_translate 1 b F x = ε * F x := by
  obtain ⟨u1, hLeMul3, hLeU⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := hLeMul3 b hb
  obtain ⟨k, rfl⟩ := mem_lattice_iff_int_pair_eq.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, hMulLeftLe, e⟩ := hLeMul3 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (nsmul_inv_nat_smul hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.theta_lattice_translation k) a)
  rw [twisted_translate, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul,
    (hLeU a a3).1,
    (hLeU _ (nsmul_mem a1 n)).2 a a3, (hLeU _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have rho_inv_mul_rho := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (integerToRealPair k) = β, U a = y, n • l₂ = l₃ at c1 m rho_inv_mul_rho ⊢
  obtain ⟨i, hi⟩ := standard_symplectic_integral m hMulLeftLe
  obtain ⟨j, hj⟩ := standard_symplectic_integral m rho_inv_mul_rho
  obtain ⟨o, ho⟩ := standard_symplectic_integral rho_inv_mul_rho hMulLeftLe
  rw [twisted_translate, add_add_add_comm, ← smul_add, p _ (add_mem hMulLeftLe rho_inv_mul_rho), p _ hMulLeftLe,
    mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← exp_pi_i_add, ← exp_pi_i_add]
  congr 1
  refine exp_pi_i_eq_of_add_two_int (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, symplectic_add_left, symplectic_add_right,
    symplectic_smul_left,
    symplectic_smul_right, hi, hj, ho, symplectic_skew (a := l₃) (b := y)]
  push_cast
  ring

theorem exists_rational_conjugate_theta_lifts (h : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, IsPeriodMatrix Ω' ∧ IsSignedThetaSection Ω' (integerLattice2 _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g), (∀ l ∈ integerLattice2 _,
      U l ∈ integerLattice2 _) ∧ ∀ a, N • a ∈ integerLattice2 _ →
      σ (theta7 Ω (rationalToRealPair a)) = F (rationalToRealPair (U a)) ∧
        ∀ b, N • b ∈ integerLattice2 _ →
          σ (expPiI (rationalSymplecticPairing a b : ℚ)) = expPiI (rationalSymplecticPairing (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩, k⟩ := exists_common_conjugate_theta h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_standard_lattice x1
    refine ⟨twisted_translate 1 (rationalToRealPair b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ :=
        lattice_translate_eq_sign_on_torsion h p m0 hU (rat_pair_mem_lattice_iff.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ scaled_C_zero_add_beta_le_C_zero_aux]
    · refine Continuous.ext_on dense_torsion_pairs (h1.twisted_translate s _).continuous2
        (h1.smul _).continuous2
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := exists_nsmul_mem_standard_lattice hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := lattice_translate_eq_sign_on_torsion h p (by
        positivity) hU (rat_pair_mem_lattice_iff.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ scaled_C_zero_add_beta_le_C_zero_aux]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, hLeMul3⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := exists_rational_lattice_restriction u1
    have e : ∀ a b : RationalCoordinatePair (Fin g),
      ((rationalSymplecticPairing a b : ℚ) : ℂ) = (symplecticPairing3 (rationalToRealPair a) (rationalToRealPair b) : ℝ) :=
      fun a b => by
      simp [symplecticPairing3, rationalSymplecticPairing, rationalToRealPair, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (hLeMul3 _ (nsmul_rat_pair_mem_lattice_iff.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1,
        (hLeMul3 _ (nsmul_rat_pair_mem_lattice_iff.2 ha)).2 _ (nsmul_rat_pair_mem_lattice_iff.2 hb)]⟩⟩

theorem theta_action_of_inertia_fixed {c E θ} {Φ : absoluteFixingGroup M →* AddMonoid.End
    (RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g))} (h : ComplexThetaRealization e Ω c E θ)
    (hc : c ≠ 0) (k : AlgebraicThetaAction E θ Φ)
    (u : ∃ m, ∀ g : absoluteFixingGroup M, IsInertiaAboveBound m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    ArithmeticThetaData E θ Φ := by
  refine ⟨fun r hr => RationalThetaLaws.map_of_injective_and_smul e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.hFourier] using theta_satisfies_addition_law h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable RationalAlgebraicClosure := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ RationalAlgebraicClosure).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_countable_field e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, hCombined3⟩ := exists_rational_conjugate_theta_lifts h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [twisted_translate, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (hCombined3 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.hFourier, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ArithBounds.CoordinateBoundParameters.Torsion7

end
