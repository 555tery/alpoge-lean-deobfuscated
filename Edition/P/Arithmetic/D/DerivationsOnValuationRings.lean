/- Reading edition
Establishes a finite test for derivations to preserve a valuation ring and constructs an
induced residue field derivation under a hypothesis on valuation values.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline
namespace ValuationRingDerivations
open coordinateData.V IsLocalRing Polynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : ResidualTranscendentalValuation L W) (D : Derivation K L L)

theorem exists_scalar_mul_valuation_unit (hWitness : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {v : L} (v0 : v ≠ 0) :
    ∃ (a : K) (u : L), a ≠ 0 ∧ V.V.valuation u = 1 ∧ v = algebraMap K L a * u := by
  obtain ⟨a, ha⟩ := hWitness v
  have a0 : algebraMap K L a ≠ 0 := fun e => v0 (by simpa [e] using ha)
  exact ⟨a, v / algebraMap K L a, by simpa using a0, by rw [map_div₀, ha, div_self (by simpa using a0)],
    (mul_div_cancel₀ _ a0).symm⟩

theorem derivation_algebra_map_mul (a : K) (u : L) : D (algebraMap K L a * u) = algebraMap K L a * D u := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]

theorem exists_induced_residue_derivation (hWitness : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) (hD : ∀ y ∈ V.V, D y ∈ V.V) :
    ∃ δ : Derivation (ResidueField W) V.residueField4 V.residueField4, ∀ y ∈ V.V, V.reduce2 (D y) = δ (V.reduce2 y) := by
  have z : ∀ y ∈ V.V, V.reduce2 y = 0 → V.reduce2 (D y) = 0 := fun y hy e => by
    rcases eq_or_ne y 0 with rfl | hyPos
    · rw [map_zero, V.residue_zero]
    obtain ⟨a, u, -, hu, rfl⟩ := exists_scalar_mul_valuation_unit V hWitness hyPos
    rw [V.reduce_eq_zero_iff2 hy, map_mul, hu, mul_one] at e
    rw [V.reduce_eq_zero_iff2 (hD _ hy), derivation_algebra_map_mul, map_mul]
    exact mul_lt_one_of_lt_of_le e ((V.V.valuation_le_one_iff _).2 (hD _ ((V.V.valuation_le_one_iff _).1 hu.le)))
  choose l zero_add_shift_eq_mixed_add_zero hl using V.reduce_surjective5
  have key : ∀ y ∈ V.V, V.reduce2 (D (l (V.reduce2 y))) = V.reduce2 (D y) := fun y hy => by
    rw [← sub_eq_zero, ← V.reduce_sub5 (hD _ (zero_add_shift_eq_mixed_add_zero _)) (hD _ hy), ← map_sub]
    exact z _ (sub_mem (zero_add_shift_eq_mixed_add_zero _) hy) (by rw [V.reduce_sub5 (zero_add_shift_eq_mixed_add_zero _) hy, hl, sub_self])
  refine ⟨.mk' { toFun z := V.reduce2 (D (l z)), map_add' a b := ?_, map_smul' c a := ?_ } fun a b => ?_,
    fun y hy => (key y hy).symm⟩
  · rw [← V.residue_add2 (hD _ (zero_add_shift_eq_mixed_add_zero _)) (hD _ (zero_add_shift_eq_mixed_add_zero _)), ← map_add, ← key _ (add_mem (zero_add_shift_eq_mixed_add_zero a) (zero_add_shift_eq_mixed_add_zero b)), V.residue_add2 (zero_add_shift_eq_mixed_add_zero a) (zero_add_shift_eq_mixed_add_zero b),
      hl, hl]
  · obtain ⟨c, rfl⟩ := residue_surjective c
    have m := (V.above c).2 c.2
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← V.reduce_algebraMap3, ← V.residue_mul2 m (hD _ (zero_add_shift_eq_mixed_add_zero _)), ← derivation_algebra_map_mul,
      ← key _ (mul_mem m (zero_add_shift_eq_mixed_add_zero a)), V.residue_mul2 m (zero_add_shift_eq_mixed_add_zero a), hl]
  · have := key _ (mul_mem (zero_add_shift_eq_mixed_add_zero a) (zero_add_shift_eq_mixed_add_zero b))
    rw [V.residue_mul2 (zero_add_shift_eq_mixed_add_zero a) (zero_add_shift_eq_mixed_add_zero b), hl, hl, D.leibniz, smul_eq_mul, smul_eq_mul,
      V.residue_add2 (mul_mem (zero_add_shift_eq_mixed_add_zero a) (hD _ (zero_add_shift_eq_mixed_add_zero b))) (mul_mem (zero_add_shift_eq_mixed_add_zero b) (hD _ (zero_add_shift_eq_mixed_add_zero a))), V.residue_mul2 (zero_add_shift_eq_mixed_add_zero a) (hD _ (zero_add_shift_eq_mixed_add_zero b)),
      V.residue_mul2 (zero_add_shift_eq_mixed_add_zero b) (hD _ (zero_add_shift_eq_mixed_add_zero a)), hl, hl] at this
    exact this

theorem derivation_mem_of_unit_mul_mem {s y : L} (hs : V.V.valuation s = 1) (hy : y ∈ V.V) (h₁ : D s ∈ V.V) (h₂ : D (s * y) ∈ V.V) :
    D y ∈ V.V := by
  have := sub_mem h₂ (mul_mem hy h₁)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← V.V.valuation_le_one_iff, map_mul, hs,
    one_mul] at this
  exact (V.V.valuation_le_one_iff _).1 this

theorem derivation_mem_of_mem_adjoin_simple (hWitness : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {x : L}
    (hp : ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) (hx : D x ∈ V.V) {r : L} (hr : r ∈ K⟮x⟯) (m : r ∈ V.V) :
    D r ∈ V.V := by
  have poly : ∀ p : K[X], aeval x p ∈ V.V → D (aeval x p) ∈ V.V := fun p h => by
    rw [D.map_aeval, smul_eq_mul]
    refine mul_mem ((hp _).2 fun n => ?_) hx
    rw [coeff_derivative]
    exact mul_mem ((hp p).1 h _) (add_mem (natCast_mem W n) (one_mem W))
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K r).1 hr
  rcases eq_or_ne (aeval x q) 0 with q0 | q0
  · simp [q0]
  obtain ⟨a, u, a0, hu, e⟩ := exists_scalar_mul_valuation_unit V hWitness q0
  have hAlgNe : algebraMap K L a ≠ 0 := by simpa using a0
  have mu := (V.V.valuation_le_one_iff _).1 hu.le
  have e₁ : u = aeval x (C a⁻¹ * q) := by rw [map_mul, aeval_C, e, map_inv₀, inv_mul_cancel_left₀ hAlgNe]
  have e₂ : u * (aeval x p / aeval x q) = aeval x (C a⁻¹ * p) := by
    rw [e₁, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ q0]
  exact derivation_mem_of_unit_mul_mem V D hu m (e₁ ▸ poly _ (e₁ ▸ mu)) (e₂ ▸ poly _ (e₂ ▸ mul_mem mu m))

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypScaledPeriods) (hW : ∀ q : ℚ, (q : K) ∈ W) {x : L}
  (hx : HasTranscendentalResidue K V.V x)
include h hW hx

theorem exists_finite_derivation_test_set : ∃ s : Finset L, (∀ y ∈ s, y ∈ V.V) ∧ ∀ D : Derivation K L L, D x ∈ V.V → (∀ y ∈ s, D y ∈ V.V) →
    ∀ y ∈ V.V, D y ∈ V.V := by
  classical
  obtain ⟨-, hWitness, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, hp⟩ := hp x hx
  obtain ⟨-, -, -, -, cl, -, -, den, -⟩ := h.closure K L W hW x t
  obtain ⟨β, -, -, m, -, -, hβ⟩ := (h.frame K L W hW x t).2.2
  have slotCell : ∀ a, β a ∈ V.V := fun a => ((cl _).1 (m a)).2 V hx
  refine ⟨Finset.univ.image β, by simpa using slotCell, fun D hxBound3 hDistBound5 y hy => ?_⟩
  have : ∀ z ∈ hScaleBound10 W.toSubring x, D z ∈ V.V := fun z hz => by
    rw [← β.sum_repr z, map_sum]
    refine sum_mem fun a _ => ?_
    have r := hβ z ((cl z).1 hz).2 a V hx
    rw [IntermediateField.smul_def, smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem r (hDistBound5 _ (by simp))) (mul_mem (slotCell a) (derivation_mem_of_mem_adjoin_simple V D hWitness hp hxBound3 (β.repr z a).2 r))
  obtain ⟨s, ms, hs, e⟩ := den V hx y hy
  exact derivation_mem_of_unit_mul_mem V D hs hy (this _ ms) (this _ e)

theorem derivation_preserves_ring_of_apply_eq_one (hD : D x = 1) : ∀ y ∈ V.V, D y ∈ V.V := by
  obtain ⟨s, m, hs⟩ := exists_finite_derivation_test_set V h hW hx
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, hWitness, mv, -⟩ := hV V
  refine hs D (hD ▸ one_mem _) fun y hy => by_contra fun n => ?_
  obtain ⟨z, hz, top⟩ := s.exists_max_image (fun z => V.V.valuation (D z)) ⟨y, hy⟩
  rw [← V.V.valuation_le_one_iff, not_le] at n
  have hundred_le_lam := n.trans_le (top y hy)
  have pos := zero_lt_one.trans hundred_le_lam
  have z0 : D z ≠ 0 := by simpa using pos.ne'
  have e : ∀ w, ((D z)⁻¹ • D) w = (D z)⁻¹ * D w := fun _ => rfl
  have small : V.V.valuation (((D z)⁻¹ • D) x) < 1 := by rwa [e, hD, mul_one, map_inv₀, inv_lt_one₀ pos]
  have hMax2 := (V.V.valuation_le_one_iff _).1 small.le
  obtain ⟨δ, hδ⟩ := exists_induced_residue_derivation V ((D z)⁻¹ • D) hWitness (hs _ hMax2 fun w hw => by
    rw [← V.V.valuation_le_one_iff, e, map_mul, map_inv₀, inv_mul_le_one₀ pos]; exact top w hw)
  have := finite_dimensional_over_parameter ((mv x).1 hx)
  have d0 := derivation_eq_zero_of_parameter_zero inferInstance δ ((hδ x hx.1).symm.trans ((V.reduce_eq_zero_iff2 hMax2).2 small))
  have := hδ z (m z hz)
  rw [d0, e, inv_mul_cancel₀ z0, V.reduce_one4] at this
  exact one_ne_zero this

end ValuationRingDerivations
open ValuationRingDerivations coordinateData.V

theorem residue_derivation_of_valuation_data (h : HypScaledPeriods) : NormalizedDerivationReduction := by
  intro K L _ _ _ _ _ _ W hW d d0 V x hx
  obtain ⟨-, hWitness, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  have x0 := derivation_ne_zero_of_transcendental3 d0 (hp x hx).1
  have e : ∀ w, ((d x)⁻¹ • d) w = d w / d x := fun _ => (div_eq_inv_mul _ _).symm
  have k := derivation_preserves_ring_of_apply_eq_one V ((d x)⁻¹ • d) h hW hx (by rw [e, div_self x0])
  obtain ⟨δ, hδ⟩ := exists_induced_residue_derivation V _ hWitness k
  simp only [e] at k hδ
  refine ⟨x0, fun v => ?_, δ, by rw [← hδ x hx.1, div_self x0, V.reduce_one4], fun y hy => ⟨k y hy, hδ y hy⟩⟩
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  obtain ⟨a, u, a0, hu, rfl⟩ := exists_scalar_mul_valuation_unit V hWitness v0
  rw [derivation_algebra_map_mul, mul_div_mul_left _ _ (by simpa using a0), div_right_comm, ← V.V.valuation_le_one_iff, map_div₀, hu,
    div_one, V.V.valuation_le_one_iff]
  exact k _ ((V.V.valuation_le_one_iff _).1 hu.le)

end ArithmeticCore.Pipeline
