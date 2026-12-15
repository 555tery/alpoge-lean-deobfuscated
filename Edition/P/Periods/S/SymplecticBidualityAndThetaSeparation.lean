/- Reading edition
Establishes integral symplectic duality and proves that translated theta evaluations
distinguish lattice classes up to a common scalar.
-/

import P.ExplicitBounds.T.ThetaCoordinateSeparationAndImmersion

namespace Reduction24

open Matrix

theorem exists_submatrix_det_ne_zero_of_injective2 {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq β]
    {A : Matrix α β K} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ I : β → α, (A.submatrix I id).det ≠ 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (hn I)

end Reduction24

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def IsInDualLattice (Λ : AddSubgroup (RealCoordinatePair ν)) (b : RealCoordinatePair ν) : Prop :=
  ∀ l ∈ Λ, ∃ n : ℤ, symplecticPairing3 b l = n

theorem exists_int_pair_of_integral_symp2 {x : RealCoordinatePair ν} (h : ∀ l, ∃ n : ℤ,
    symplecticPairing3 (integerToRealPair l) x = n) : ∃ l, x = integerToRealPair l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [symplecticPairing3, integerToRealPair, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn
      (0, Pi.single i 1)
  · simpa [symplecticPairing3, integerToRealPair, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem mem_of_pairing_dual_integral {Λ : AddSubgroup (RealCoordinatePair ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = integerToRealPair l) {x : RealCoordinatePair ν}
    (h : ∀ b, IsInDualLattice Λ b → ∃ n : ℤ, symplecticPairing3 b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ :=
    exists_int_pair_of_integral_symp2 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e =>
    ⟨_, e ▸ symplectic_lattice_pair l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' integerToRealPair lattice_cast_add)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) :
    (∃ n : ℤ, symplecticPairing3 (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (integerToRealPair l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i,
      l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1,
      0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [symplecticPairing3, integerToRealPair, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem sixteen_smul_half_point_mem_dual2 {Λ : AddSubgroup (RealCoordinatePair ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = integerToRealPair l) (b : BoundedCoordinatePair ν 2) :
    IsInDualLattice Λ ((16 : ℝ) • boundedToRealPair b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [torsion_point_eq_inv_smul_lattice, smul_smul, symplectic_smul_left,
    symplectic_lattice_pair]
  generalize (integerRepresentatives b).1 ⬝ᵥ l.2 - (integerRepresentatives b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem IsInDualLattice.add {Λ : AddSubgroup (RealCoordinatePair ν)} {b b' : RealCoordinatePair ν} (h : IsInDualLattice Λ b)
    (h' : IsInDualLattice Λ b') : IsInDualLattice Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [symplectic_add_left, e, e', Int.cast_add]⟩

theorem sub_mem_of_twisted_theta_proportional {Ω : Matrix ν ν ℂ} (h : IsPeriodMatrix Ω) {Λ : AddSubgroup (RealCoordinatePair ν)}
    (hΛ : ∀ y ∈ Λ, ∃ l, y = integerToRealPair l)
    {a a' : RealCoordinatePair ν} {c : ℂ} (k : ∀ t, IsInDualLattice Λ ((16 : ℝ) • t) →
      twisted_translate 1 t (theta7 Ω) ((16 : ℝ) • a) = c * twisted_translate 1 t (theta7 Ω)
        ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : RealCoordinatePair ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.lattice_congruent_of_theta_two_smul (a := (8 : ℝ) • a) (a' :=
    (8 : ℝ) • a') (c := c)
    (funext fun b => by
      simpa only [thetaCoordinates, e, Pi.smul_apply,
        smul_eq_mul] using k _ (sixteen_smul_half_point_mem_dual2 hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + integerToRealPair ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, lattice_cast_zsmul]
    norm_num
  have key (t) (ht : IsInDualLattice Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      expPiI (-(symplecticPairing3 (integerToRealPair ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * expPiI
        ((2 * symplecticPairing3 t (integerToRealPair ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.theta_coordinates_ne_zero even_two two_ne_zero
      ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + boundedToRealPair b) (smul_add (16 : ℝ) t _ ▸ ht.add
      (sixteen_smul_half_point_mem_dual2 hΛ b))
    have h₂ : twisted_translate 1 (t + boundedToRealPair b) (theta7 Ω) ((16 : ℝ) • a') ≠ 0 :=
      mul_ne_zero (exp_pi_i_ne_zero _) fun z => hb (by
      simp [thetaCoordinates, twisted_translate, smul_smul, add_assoc, z])
    rw [e', translated_theta_add_lattice h, mul_left_inj' h₂] at h₁
    rw [← h₁, symplectic_add_left, torsion_point_eq_inv_smul_lattice,
      symplectic_smul_left _ _ (_⁻¹), lattice_cast_zsmul,
      symplectic_smul_right (integerToRealPair _), symplectic_lattice_pair]
    generalize (integerRepresentatives b).1 ⬝ᵥ l.2 - (integerRepresentatives b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (exp_pi_i_eq_of_add_two_int n ?_).symm
    push_cast
    ring
  refine mem_of_pairing_dual_integral hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [symplecticPairing3]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (exp_pi_i_ne_zero _))] at h₁
  obtain ⟨n, hn⟩ := is_integer_of_exp_two_pi_i_eq_one (h₁.trans (by simp [symplecticPairing3, expPiI]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, symplectic_smul_left, symplectic_smul_right,
    inv_mul_cancel_left₀ (by norm_num)]

end Reduction24

end
