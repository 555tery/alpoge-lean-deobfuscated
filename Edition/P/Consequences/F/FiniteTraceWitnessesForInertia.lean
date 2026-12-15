/- Reading edition
Combines matrix power and trace conditions to construct at most 6d² + 2 invertible
witnesses covering eligible inertia automorphisms between distinct embeddings.
-/

module
public import P.Consequences.S.SignedIntertwinersAndAdjugateTraces
public import P.Consequences.A.AffineCompatibilityVanishingCriteria

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem exists_finite_inertia_trace_witnesses (hLP : isogenyMatrixPowerScalar) (hStep12 : anticommutingMatrixFamily) {B : ℕ → ℕ}
    (hB : stableCyclicTorsionBound B) {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : Frame W p L) (hW : IsNormalizerCartanSetup W p)
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (hDeg5 : 6 * d < p) (hBMax : 1000 * B (60 * d ^ 2) < p)
    {a b : F →+* L} (hab : a ≠ b) :
    ∃ (Ψ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) (M : ℕ), 0 < M ∧ M ≤ p ^ 2 ∧
      Ψ.card ≤ 6 * d ^ 2 + 2 ∧ (∀ ψ ∈ Ψ, ψ.det ≠ 0 ∧ IsIsogenyAvoiding ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), projectiveVanishingOrder w (6 * p * M : L) = 0 →
        0 ≤ projectiveVanishingOrder w (a (jInv2 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ, ((f.S s a).adjugate * ψ).trace = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hFifth : 5 ≤ p := by omega
  have hDetGood : ∀ (s : L ≃ₐ[ℚ] L) (c : F →+* L), (f.S s c).det ≠ 0 := by
    intro s c h
    have h1 := f.det s c
    rw [h, ZMod.val_zero, pow_zero] at h1
    have h2 : f.ζ = 1 := s.injective (h1.trans (map_one s).symm)
    have h3 := f.root
    rw [h2, IsPrimitiveRoot.one_left_iff] at h3
    exact (Fact.out : p.Prime).one_lt.ne' h3
  have hJAux5 : ∀ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b →
      f.S s a * f.J a = f.J b * f.S s a ∨ f.S s a * f.J a = -(f.J b * f.S s a) := by
    intro s hs
    have h := f.semilinear s a
    rwa [hs] at h
  have hApprox11 : (f.J a).det ≠ 0 := anisotropic_traceless_det_ne_zero (f.height_radical_prime_bounds_hold a)
  obtain ⟨⟨K, hDetNe7, hK⟩, Φ, hCardLe24, hΦ, exists_map_of_det_ne_zero⟩ :=
      hStep12 p (f.J a) d (f.height_radical_prime_bounds_hold a) hFifth hDeg5
  by_cases hl : ∃ X, IsMobiusTransform X (f.τ a) (f.τ b)
  · obtain ⟨X₀, Y, M, hY, hXZero2, hDetAux7, hJComparison, hMBound, hMp, hBounds2⟩ :=
      hLP B hB F W p d L f a b hW hd hp hBMax hab hl
    refine ⟨Φ.image (Y * ·), M, hMBound, hMp, (Finset.card_image_le).trans hCardLe24, ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      refine ⟨?_, ?_⟩
      · rw [det_mul]
        exact mul_ne_zero hDetAux7 (hΦ φ hφ).1
      · rw [hY] at hDetAux7 ⊢
        exact vanishing_of_cyclic_compatible hXZero2 hDetAux7 (hΦ φ hφ).2.1 (hΦ φ hφ).2.2
    · intro w s hw hj hs hsab
      obtain ⟨hnLeScaleN, m, hm1, hMulLe, hFourK⟩ := hBounds2 w s hw hj hs hsab
      have hAdjMulDetNe : (Y.adjugate * f.S s a).det ≠ 0 := by
        rw [det_mul, det_adjugate]
        exact mul_ne_zero (pow_ne_zero _ hDetAux7) (hDetGood s a)
      obtain ⟨φ, hφ, hStepError⟩ := exists_map_of_det_ne_zero (Y.adjugate * f.S s a) m hAdjMulDetNe
        (adjugate_mul_signed_commute hDetAux7 hJComparison (hJAux5 s hsab)) hnLeScaleN hm1 hMulLe hFourK
      exact ⟨Y * φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩, by rw [trace_adjugate_mul_reassociate, hStepError]⟩
  · have hnc : ∀ X, ¬ IsMobiusTransform X (f.τ a) (f.τ b) := fun X hX => hl ⟨X, hX⟩
    have h2 : 2 ≤ 6 * d ^ 2 + 2 := Nat.le_add_left 2 _
    have hM : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    by_cases hs₀ : ∃ s₀ : L ≃ₐ[ℚ] L, (s₀ : L →+* L).comp a = b
    · obtain ⟨s₀, hs₀⟩ := hs₀
      refine ⟨{f.S s₀ a, f.S s₀ a * K}, 1, one_pos, hM, Finset.card_le_two.trans h2, ?_, ?_⟩
      · intro ψ hψ
        refine ⟨?_, vanishing_of_no_compatible ψ hnc⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact hDetGood s₀ a
        · rw [Finset.mem_singleton.mp hψ, det_mul]
          exact mul_ne_zero (hDetGood s₀ a) hDetNe7
      · intro w s _ _ _ hsab
        rcases trace_eq_zero_or_twisted_trace_zero hp2 hApprox11 hK (hDetGood s a) (hJAux5 s hsab) (hJAux5 s₀ hs₀)
          with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    · refine ⟨∅, 1, one_pos, hM, by simp, by simp, ?_⟩
      intro w s _ _ _ hsab
      exact absurd ⟨s, hsab⟩ hs₀

end ArithmeticResults.DegreeTheory
