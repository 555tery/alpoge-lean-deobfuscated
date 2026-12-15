/- Reading edition
Shows untwisted Frobenius derivations vanish on integers, then uses Kähler factorization
to derive a frame relation expressing twisted derivations through partial derivations
scaled by the frame denominator.
-/

module
public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

private theorem IsPDerivation.map_intCast_eq_zero {p : ℕ} {B A : Type} [CommRing B] [CommRing A]
    {ρ : B →+* A} {h : B → A} (hh : IsPDerivation p ρ 0 h) (n : ℤ) : h n = 0 := by
  let G : B →+ A := AddMonoidHom.mk' h fun a b => by simp [hh.map_add]
  have : G.comp (Int.castAddHom B) = 0 := AddMonoidHom.ext_int (by simpa [G] using hh.map_one2)
  simpa [G] using DFunLike.congr_fun this n

theorem frame_twisted_derivation_relation : JacobianDeltaCorrectionReduction := by
  intro hTK p _ B R σ _ _ _ _ _ f W F π δ hδ
  have hp := (Fact.out : p.Prime).ne_zero
  have hSlice : ∀ i, IsPDerivation p π 0 (F.partialFrobenius p π i) := fun i => of_derivation_pow π (F.part i)
  refine ⟨?_, hSlice, fun j => ?_, fun i j => ?_, fun A _ _ x ε δ' hDeltaPos b => ?_⟩
  · convert (hδ.const_mul2 (π W ^ p)).sub2
      (IsPDerivation.sum2 Finset.univ (fun i => δ (f i)) 0 _ fun i _ => hSlice i) using 1
    · simp
    · rfl
  · simp [JacobianCoordinates.correctedDelta, JacobianCoordinates.partialFrobenius, F.formCompDer, apply_ite, zero_pow hp, mul_comm]
  · simp only [JacobianCoordinates.partialFrobenius, F.formCompDer]
    split_ifs <;> simp [zero_pow hp]
  · have hh := hDeltaPos.sub2 ((hδ.map x).const_mul2 ε)
    rw [map_one, mul_one, sub_self] at hh
    obtain ⟨Λ, hΛ, hLambdaPow⟩ := hTK p ℤ B A (x.comp π) _ hh fun n => hh.map_intCast_eq_zero n
    have key := congrArg Λ (F.expand b)
    simp only [map_sum, hΛ, hLambdaPow, RingHom.comp_apply] at key
    have hsum : ∑ i, x (π (F.part i b)) ^ p * (δ' (f i) - ε * x (δ (f i))) =
        ∑ i, δ' (f i) * x (π (F.part i b)) ^ p - ε * ∑ i, x (δ (f i)) * x (π (F.part i b)) ^ p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [JacobianCoordinates.correctedDelta, JacobianCoordinates.partialFrobenius, map_sub, map_mul, map_pow, map_sum]
    linear_combination key + hsum

end ArithmeticCore.AbelianHeights2.SlotRelation
