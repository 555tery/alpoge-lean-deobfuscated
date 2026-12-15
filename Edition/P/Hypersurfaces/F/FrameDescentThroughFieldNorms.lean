/- Reading edition
Uses a field norm construction and simultaneous frame descent to obtain the required
conclusion for a nonzero multiplier and a positive exponent.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
import P.Hypersurfaces.V.ValuationExtensionsAndConjugateProducts
set_option autoImplicit false

namespace SmoothHypersurfaces2

theorem frame_descent_of_norm : FrameGluing → FrameOfAlgebraicClosure := by
  intro desc k K _ _ _ _ p m τ s m0 s0 hTauNeZero
  obtain ⟨M, f, hAtZero3, hσ, e⟩ := ValuationExtensionsAndNorms.norm (K := K) s0
  choose σ hσ using hσ
  refine ⟨m * (M.card + 1), f, hAtZero3, fun O Z h => ?_⟩
  obtain ⟨valSub, e₀⟩ := ValuationExtensionsAndNorms.ext (L := AlgebraicClosure K) O
  have n : ∀ i, s * algebraMap K _ (one2 τ i) ≠ 0 := fun i => mul_ne_zero s0 ((map_ne_zero _).2 (Fin.cases one_ne_zero hTauNeZero i))
  have c : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, (valSub.comap (g : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun g => by
    rw [← e₀]
    ext x
    show g (algebraMap K _ x) ∈ valSub ↔ algebraMap K _ x ∈ valSub
    rw [g.commutes]
  have : Finite {t // t ∈ M} := M.finite_toSet
  obtain ⟨ρ, fr, hρ⟩ := desc k K (AlgebraicClosure K) (Fin (p + 1) ⊕ {t // t ∈ M}) p m O Z τ
    (Sum.elim (fun _ => valSub) fun t => valSub.comap (σ t.1 t.2 : AlgebraicClosure K →+* AlgebraicClosure K))
    (Sum.elim (fun i => s * algebraMap K _ (one2 τ i)) fun _ => s * algebraMap K _ (one2 τ 0)) m0 (by
      rintro (i | t)
      exacts [⟨e₀, n i, h _ e₀ i⟩, ⟨c _, n 0, h _ (c _) 0⟩])
  refine ⟨ρ, fr, fun i => ?_⟩
  have a : s * algebraMap K _ (one2 τ i) * algebraMap K _ ρ ^ m ∈ valSub := hρ (.inl i)
  have b := ValuationExtensionsAndNorms.pm valSub (algebraMap K _ ρ ^ m) M fun t ht => by
    have q : σ t ht (s * algebraMap K _ 1 * algebraMap K _ ρ ^ m) ∈ valSub := hρ (.inr ⟨t, ht⟩)
    rwa [map_one, mul_one, map_mul, map_pow, AlgEquiv.commutes, hσ] at q
  rw [← e₀]
  show algebraMap K (AlgebraicClosure K) _ ∈ valSub
  rw [map_mul, map_mul, map_pow, e, pow_mul, pow_succ]
  convert neg_mem (mul_mem a b) using 1
  ring

end SmoothHypersurfaces2
